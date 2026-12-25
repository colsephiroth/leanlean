import Leanlean.Run
import Lean.ToExpr

/-! # Layer 5: the middle, between Lean and machine code

A small language for what's left of a Lean function once it's taken apart. The command in `Compile.lean` writes it, and each kind of computer
has its own way to turn it into bytes, with a proof. Nothing in this file is about a particular chip.
-/

namespace Leanlean.Compile

/-! Everything here is about the numbers of the argument, called `xs`, and the bytes that were loaded on the way, called `gs`. -/

/-- A number that the code works out. -/
inductive Num where
  /-- One of the numbers that the argument is made of. -/
  | arg (i : Nat)
  /-- One of the bytes that were loaded. The first one has number 0. -/
  | got (k : Nat)
  | lit (n : Nat)
  | add (a b : Num)
  deriving Lean.ToExpr, Inhabited, BEq

/-- The address `base`, or a bit further on. -/
structure Place where
  base   : Num
  offset : Option Nat
  deriving Lean.ToExpr

inductive Step where
  /-- Load the byte at a place. It gets the next free number. -/
  | load (from_ : Place)
  /-- Put the lowest byte of `value` at a place. -/
  | store (to : Place) (value : Num)
  deriving Lean.ToExpr

/-- What's left of a function once it's taken apart: what it does with memory, one step after the other, and the first number of its
answer. The answer can have `more` numbers. Those are the argument's own, from the second one on. -/
structure Program where
  steps  : List Step
  answer : Num
  more   : Nat
  deriving Lean.ToExpr

/-- What fits in one instruction on some kind of computer, and in its registers. -/
structure Limits where
  /-- How many numbers an argument can have. -/
  args   : Nat
  /-- Numbers have to be below this. -/
  number : Nat
  /-- So does the distance from the address in a register to the byte that's meant. -/
  offset : Nat

namespace Num

/-- What it means, if these are the argument's numbers and the loaded bytes. -/
def eval (xs : List Word) (gs : List Byte) : Num → Word
  | arg i => xs[i]?.getD 0
  | got k => (gs[k]?.getD 0).setWidth 64
  | lit n => BitVec.ofNat 64 n
  | add a b => a.eval xs gs + b.eval xs gs

/-- What it means as a byte: the same sum, but with bytes. -/
def low (xs : List Word) (gs : List Byte) : Num → Byte
  | arg i => (xs[i]?.getD 0).setWidth 8
  | got k => gs[k]?.getD 0
  | lit n => BitVec.ofNat 8 n
  | add a b => a.low xs gs + b.low xs gs

/-- Working with bytes gives the lowest byte of working with whole numbers. -/
theorem low_eval (xs : List Word) (gs : List Byte) (e : Num) : (e.eval xs gs).setWidth 8 = e.low xs gs := by
  induction e with
  | add a b iha ihb => rw [eval, low, BitVec.setWidth_add _ _ (by decide), iha, ihb]
  | lit n => simp [eval, low]
  | _ => simp [eval, low]

/-- Can we do this with `room` free registers, for an argument of `n` numbers, once `g` bytes are loaded? -/
def ok (L : Limits) (n g : Nat) : Num → Nat → Bool
  | arg i, _ => i < n
  | got k, _ => k < g
  | lit v, room => v < L.number && 1 ≤ room
  | add a b, room => 1 ≤ room && a.ok L n g room && b.ok L n g (room - 1)

end Num

def Place.eval (xs : List Word) (gs : List Byte) (p : Place) : Word :=
  match p.offset with | none => p.base.eval xs gs | some i => p.base.eval xs gs + BitVec.ofNat 64 i

def Place.ok (L : Limits) (n g : Nat) (p : Place) (room : Nat) : Bool := p.base.ok L n g room && p.offset.getD 0 < L.offset

namespace Step

/-- How many bytes are loaded after this step, if it was `g` before? -/
def after (g : Nat) : Step → Nat
  | load _ => g + 1
  | store .. => g

/-- What it does with memory, if `g` bytes are loaded already. -/
def act (xs : List Word) (gs : List Byte) (g : Nat) : Step → Act
  | load p => .got (p.eval xs gs) (gs[g]?.getD 0)
  | store p v => .put (p.eval xs gs) (v.low xs gs)

/-- There are seven registers to work in, on both kinds of computer. Every loaded byte takes one. -/
def ok (L : Limits) (n g : Nat) : Step → Bool
  | load p => g < 7 && p.ok L n g (7 - g)
  | store p v => v.ok L n g (7 - g) && p.ok L n g (6 - g)

end Step

/-! The same for a whole list of steps, with `g` bytes loaded before the first one. -/

def acts (xs : List Word) (gs : List Byte) : Nat → List Step → List Act
  | _, [] => []
  | g, s :: ss => s.act xs gs g :: acts xs gs (s.after g) ss

def oks (L : Limits) (n : Nat) : Nat → List Step → Bool
  | _, [] => true
  | g, s :: ss => s.ok L n g && oks L n (s.after g) ss

def loaded (g : Nat) (ss : List Step) : Nat := ss.foldl Step.after g

namespace Program

def words (p : Program) (xs : List Word) (gs : List Byte) : List Word := p.answer.eval xs gs :: xs.tail.take p.more
def ok (L : Limits) (p : Program) (n : Nat) : Bool :=
  n ≤ L.args && oks L n 0 p.steps && loaded 0 p.steps ≤ 7 && p.answer.ok L n (loaded 0 p.steps) (7 - loaded 0 p.steps) && p.more ≤ n - 1

end Program

/-- The part of the compiler's proof that's the same everywhere. Take a program of the middle whose numbers are those of `y`, and an account of
permissions that has what the program does with memory, and a line in it for the memory of `y`. Then it's enough to show that the code really does
that with memory and with the numbers. -/
theorem right_if {T : Target} (p : Program) {code : List Byte} {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (gs : List Byte)
    (words : Passed.words y = p.words (Passed.words x) gs) {held : List (Option (Erased Piece))}
    (account : Account (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : Passed.lent y = .empty) (fits : (Passed.words x).length ≤ T.argument.length)
    (run : ∀ place back s, Call T code place back x s → GetsRight s.2 (acts (Passed.words x) gs 0 p.steps) →
      (∀ v ∈ stored (acts (Passed.words x) gs 0 p.steps), (Passed.memory x).Has v.1) →
      (∀ a v, .got a v ∈ acts (Passed.words x) gs 0 p.steps → may (Passed.memory x).Has (Passed.lent x).Has a) →
      (∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧
        (∀ i (h : i < (p.words (Passed.words x) gs).length), T.answer[i]?.map (· t.1) = some (p.words (Passed.words x) gs)[i]) ∧
        t.2 = put s.2 (stored (acts (Passed.words x) gs 0 p.steps)) ∧ T.kept s.1 t.1) ∧
      ∃ own, Safe (T.until back) (Passed.memory x).Has (fun a => row place code.length a ∨ (Passed.lent x).Has a ∨ T.slip s.1 a) nothing
        (T.BackAt back) s own) : Returns T code x y := by
  have r := account.right
  have all {place back s} (call : Call T code place back x s) := run place back s call
    (r.gets (fun a ha => (call.apart a ha).2.1) _ call.argument.memory call.argument.lent) r.inside r.seen
  refine ⟨fun place back s call => ?_, fun place back s call => (all call).2, fun a ha => r.part i last hi a (memory ▸ ha), over, fits⟩
  obtain ⟨⟨t, reach, back, has, mem, kept⟩, -⟩ := all call
  refine ⟨t, reach, back, ⟨by rw [words]; exact has, ?_, by rw [over]; nofun⟩, fun a ha => ?_, kept⟩
  · rw [mem, memory]; exact r.true_ _ call.argument.memory i last hi
  · rw [mem]; exact put_other _ fun v hv e => ha (e ▸ r.inside v hv)

end Leanlean.Compile
