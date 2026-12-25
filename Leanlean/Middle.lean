import Leanlean.Run
import Lean.ToExpr

/-! # Layer 5: the middle, between Lean and machine code

A small language for what's left of a Lean function once it's taken apart. The command in `Compile.lean` writes it, and each kind of computer
has its own way to turn it into bytes, with a proof. Nothing in this file is about a particular chip.
-/

namespace Leanlean.Compile

/-! Everything here is about the numbers of the argument, called `xs`, and what the function got on the way, called `gs`: bytes that it loaded, and
what other functions answered. -/

/-- A number that the function got on the way. A byte is kept as a byte, so that nobody has to prove that it's below 256. -/
inductive Value where
  | byte (b : Byte)
  | word (w : Word)
  deriving Inhabited

/-- **English:** the number, as it's in a register. A byte has zeros in front. -/
def Value.full : Value → Word
  | byte b => b.setWidth 64
  | word w => w

/-- **English:** its lowest byte. -/
def Value.low : Value → Byte
  | byte b => b
  | word w => w.setWidth 8

theorem Value.full_low (v : Value) : v.full.setWidth 8 = v.low := by cases v <;> simp [full, low]

/-- Something that a function got on the way. If another function answered it, then `gave` is the memory that this one got to keep, `lent` is what
it got to look at, and `back` is what it gave back. -/
structure Got where
  value : Value
  gave  : Piece := .empty
  lent  : Piece := .empty
  back  : Piece := .empty

instance : Inhabited Got := ⟨{ value := default }⟩

/-- A number that the code works out. -/
inductive Num where
  /-- One of the numbers that the argument is made of. -/
  | arg (i : Nat)
  /-- Something that the function got on the way. The first one has number 0. -/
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
  /-- Call another function, with these numbers. The first number of its answer gets the next free number. -/
  | call (fn : Nat) (args : List Num)
  deriving Lean.ToExpr

/-- Another function that gets called: its machine code, and how much of the stack it needs. -/
structure Fn where
  code  : List Byte
  stack : Nat
  deriving Lean.ToExpr, Inhabited

/-- What's left of a function once it's taken apart: what it does with memory, one step after the other, and the first number of its
answer. The answer can have `more` numbers. Those are the argument's own, from the second one on. `fns` are the functions that it calls. -/
structure Program where
  fns    : List Fn := []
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
  /-- Can a function call another one? -/
  calls  : Bool := false

namespace Num

/-- What it means, if these are the argument's numbers and what it got. -/
def eval (xs : List Word) (gs : List Got) : Num → Word
  | arg i => xs[i]?.getD 0
  | got k => (gs[k]?.getD default).value.full
  | lit n => BitVec.ofNat 64 n
  | add a b => a.eval xs gs + b.eval xs gs

/-- What it means as a byte: the same sum, but with bytes. -/
def low (xs : List Word) (gs : List Got) : Num → Byte
  | arg i => (xs[i]?.getD 0).setWidth 8
  | got k => (gs[k]?.getD default).value.low
  | lit n => BitVec.ofNat 8 n
  | add a b => a.low xs gs + b.low xs gs

/-- Working with bytes gives the lowest byte of working with whole numbers. -/
theorem low_eval (xs : List Word) (gs : List Got) (e : Num) : (e.eval xs gs).setWidth 8 = e.low xs gs := by
  induction e with
  | add a b iha ihb => rw [eval, low, BitVec.setWidth_add _ _ (by decide), iha, ihb]
  | lit n => simp [eval, low]
  | got k => exact Value.full_low _
  | arg => rfl

/-- Can we do this with `room` free registers, for an argument of `n` numbers, once it got `g` things? -/
def ok (L : Limits) (n g : Nat) : Num → Nat → Bool
  | arg i, _ => i < n
  | got k, _ => k < g
  | lit v, room => v < L.number && 1 ≤ room
  | add a b, room => 1 ≤ room && a.ok L n g room && b.ok L n g (room - 1)

end Num

def Place.eval (xs : List Word) (gs : List Got) (p : Place) : Word :=
  match p.offset with | none => p.base.eval xs gs | some i => p.base.eval xs gs + BitVec.ofNat 64 i

def Place.ok (L : Limits) (n g : Nat) (p : Place) (room : Nat) : Bool := p.base.ok L n g room && p.offset.getD 0 < L.offset

namespace Step

/-- How many things has it got after this step, if it was `g` before? -/
def after (g : Nat) : Step → Nat
  | load _ | call .. => g + 1
  | store .. => g

/-- What it does with memory, if it got `g` things already. -/
def act (xs : List Word) (gs : List Got) (g : Nat) : Step → Act
  | load p => .got (p.eval xs gs) (gs[g]?.getD default).value.low
  | store p v => .put (p.eval xs gs) (v.low xs gs)
  | call .. => .called (gs[g]?.getD default).gave (gs[g]?.getD default).lent (gs[g]?.getD default).back

/-- There are seven registers to work in, on both kinds of computer. Everything that it gets on the way takes one. `f` is how many functions there
are to call. -/
def ok (L : Limits) (f n g : Nat) : Step → Bool
  | load p => g < 7 && p.ok L n g (7 - g)
  | store p v => v.ok L n g (7 - g) && p.ok L n g (6 - g)
  | call i args => L.calls && g < 7 && i < f && args.length ≤ L.args && args.all (·.ok L n g (6 - g))

end Step

/-! The same for a whole list of steps, with `g` things that it got before the first one. -/

def acts (xs : List Word) (gs : List Got) : Nat → List Step → List Act
  | _, [] => []
  | g, s :: ss => s.act xs gs g :: acts xs gs (s.after g) ss

def oks (L : Limits) (f n : Nat) : Nat → List Step → Bool
  | _, [] => true
  | g, s :: ss => s.ok L f n g && oks L f n (s.after g) ss

def loaded (g : Nat) (ss : List Step) : Nat := ss.foldl Step.after g

namespace Program

def words (p : Program) (xs : List Word) (gs : List Got) : List Word := p.answer.eval xs gs :: xs.tail.take p.more
def ok (L : Limits) (p : Program) (n : Nat) : Bool :=
  n ≤ L.args && oks L p.fns.length n 0 p.steps && loaded 0 p.steps ≤ 7 && p.answer.ok L n (loaded 0 p.steps) (7 - loaded 0 p.steps) && p.more ≤ n - 1

end Program

/-! ## What other functions answer -/

/-- **Math:** there are x and y with words(x) = args, memory(x) = gave, lent(x) = lent, words(y)₀ = the number and memory(y) = back, such that the
code comes back from x with y

**English:** this is really what the function answers to these numbers. All that's known about it is its promise, `Returns`. Whether somebody proved
that, or somebody assumes it, makes no difference here. -/
def Answers (T : Target) (f : Fn) (args : List Word) (got : Got) : Prop :=
  ∃ (α β : Type) (_ : Passed α) (_ : Passed β) (x : α) (y : β), Returns T f.code x y f.stack ∧ Passed.words x = args ∧
    (Passed.words y)[0]? = some got.value.full ∧ Passed.memory x = got.gave ∧ Passed.lent x = got.lent ∧ Passed.memory y = got.back

/-- **English:** everything that it gets on the way has the right shape: a byte for each load, and what the function answers for each call. -/
def Gets (T : Target) (fns : List Fn) (xs : List Word) (gs : List Got) : Nat → List Step → Prop
  | _, [] => True
  | g, .load _ :: ss => (∃ b, (gs[g]?.getD default).value = .byte b) ∧ Gets T fns xs gs (g + 1) ss
  | g, .store .. :: ss => Gets T fns xs gs g ss
  | g, .call i args :: ss => Answers T (fns[i]?.getD default) (args.map (·.eval xs gs)) (gs[g]?.getD default) ∧ Gets T fns xs gs (g + 1) ss

/-! Ways to put those together, for the command in `Compile.lean`. -/

theorem Answers.of_returns {T : Target} {f : Fn} {got : Got} {α β : Type} [a : Passed α] [b : Passed β] (x : α) (y : β)
    (r : Returns T f.code x y f.stack) (answer : (Passed.words y)[0]? = some got.value.full) (gave : Passed.memory x = got.gave)
    (lent : Passed.lent x = got.lent) (back : Passed.memory y = got.back) : Answers T f (Passed.words x) got :=
  ⟨α, β, a, b, x, y, r, rfl, answer, gave, lent, back⟩

theorem Gets.load {T : Target} {fns : List Fn} {xs : List Word} {gs : List Got} {g : Nat} {p : Place} {ss : List Step} (b : Byte)
    (is : (gs[g]?.getD default).value = .byte b) (rest : Gets T fns xs gs (g + 1) ss) : Gets T fns xs gs g (.load p :: ss) := ⟨⟨b, is⟩, rest⟩

theorem Gets.call {T : Target} {fns : List Fn} {xs : List Word} {gs : List Got} {g i : Nat} {args : List Num} {ss : List Step}
    (answers : Answers T (fns[i]?.getD default) (args.map (·.eval xs gs)) (gs[g]?.getD default)) (rest : Gets T fns xs gs (g + 1) ss) :
    Gets T fns xs gs g (.call i args :: ss) := ⟨answers, rest⟩

/-- The part of the compiler's proof that's the same everywhere. Take a program of the middle whose numbers are those of `y`, and an account of
permissions that has what the program does with memory, and a line in it for the memory of `y`. Then it's enough to show that the code really does
that with memory and with the numbers. What it leaves behind on the stack doesn't matter. -/
theorem right_if {T : Target} (p : Program) {code : List Byte} {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (gs : List Got) (stack : Nat)
    (words : Passed.words y = p.words (Passed.words x) gs) {held : List (Option (Erased Piece))}
    (account : Account (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : Passed.lent y = .empty) (fits : (Passed.words x).length ≤ T.argument.length) (small : stack < 2 ^ 31)
    (run : ∀ place back s, Call T code place back x s stack → AllTrue s.2 (acts (Passed.words x) gs 0 p.steps) →
      (∀ a ∈ acts (Passed.words x) gs 0 p.steps, a.Within (Passed.memory x) (Passed.lent x)) →
      ∃ t m, Path T (row place code.length) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
          (fun a => row place code.length a ∨ (Passed.lent x).Has a ∨ T.slip s.1 a) s t ∧ T.BackAt back t ∧
        (∀ i (h : i < (p.words (Passed.words x) gs).length), T.answer[i]?.map (· t.1) = some (p.words (Passed.words x) gs)[i]) ∧
        After s.2 (acts (Passed.words x) gs 0 p.steps) m ∧ (∀ a, ¬ T.stack s.1 stack a → t.2 a = m a) ∧ T.kept s.1 t.1) :
    Returns T code x y stack := by
  have r := account.right
  have all {place back s} (call : Call T code place back x s stack) := run place back s call
    (r.gets (fun a ha => (call.apart a ha).2.1) _ call.argument.memory call.argument.lent) r.within
  refine ⟨fun place back s call => ?_, fun place back s call => ?_, fun a ha => r.part i last hi a (memory ▸ ha), over, fits,
    fun place back s call => ?_, small⟩ <;> obtain ⟨t, m, path, home, has, after, off, kept⟩ := all call
  · refine ⟨t, (path.whole home call.outside).1, home, ⟨by rw [words]; exact has, ?_, by rw [over]; nofun⟩, fun a ha free => ?_, kept⟩
    · intro a v hv
      have mine : (Passed.memory x).Has a := r.part i last hi a (by rw [← memory, Piece.Has, hv]; nofun)
      rw [off a fun h => (call.room a h).2.2.2 mine]
      exact r.true_ _ m call.argument.memory after i last hi a v (memory ▸ hv)
    · rw [off a free]; exact after_rest r.within after a ha
  · exact (path.whole home call.outside).2.1
  · exact (path.whole home call.outside).2.2

end Leanlean.Compile
