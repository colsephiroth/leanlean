import LeanLean.Machine.Run
import LeanLean.Compiler.Ledger
import Lean.ToExpr

/-! # Layer 5: the middle, between Lean and machine code

A small language for what's left of a Lean function once it's taken apart. The command in `Compile.lean` writes it, and each kind of computer
has its own way to turn it into bytes, with a proof. Nothing in this file is about a particular chip.
-/

namespace LeanLean.Compile

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

variable {bits : Nat}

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
it got to look at, `back` is what it gave back, and `stack` is how much of the stack it needed. -/
structure Got (bits : Nat) where
  value : Value
  gave  : Piece bits := .empty
  lent  : List (Piece bits) := []
  back  : Piece bits := .empty
  stack : Nat := 0

instance : Inhabited (Got bits) := ⟨{ value := default }⟩

/-- What can be done with two numbers. -/
inductive Op where
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving Lean.ToExpr, Inhabited, BEq, DecidableEq

/-- **Math:** a + b, a - b, a · b mod 2⁶⁴, ⌊a / b⌋ with a / 0 = 0, a mod b with a mod 0 = a, the bits that are in both, in either or in exactly one of them,
a · 2^(b mod 64) mod 2⁶⁴, and ⌊a / 2^(b mod 64)⌋

**English:** what comes out of it. Dividing by zero gives 0 and leaves everything as the rest, because that's what Lean says. For how far the bits move, only the lowest six bits of `b`
count. That's how the chips do it, and Lean does the same with a `UInt64`. -/
def Op.eval (a b : Word) : Op → Word
  | add => a + b
  | sub => a - b
  | mul => a * b
  | div => a / b
  | mod => a % b
  | and => a &&& b
  | or  => a ||| b
  | xor => a ^^^ b
  | shl => a <<< (b % 64)
  | shr => a >>> (b % 64)

/-- **Math:** a · 2ᵏ becomes a · 2^(k mod 64), a / 2ᵏ becomes ⌊a / 2^(k mod 64)⌋, a mod 2ᵏ becomes the bits that are in both a and 2ᵏ - 1, and everything else stays

**English:** another way to do the same with the number `v`, if there's a faster one. Chips take much longer to divide than to move bits. -/
def Op.easier (op : Op) (v : Nat) : Op × Nat :=
  if v = 2 ^ v.log2 then
    match op with
    | mul => (shl, v.log2)
    | div => (shr, v.log2)
    | mod => (and, v - 1)
    | op => (op, v)
  else (op, v)

/-- **Math:** easier(op, v) does with a what op does with a and v, for every v < 2⁶⁴

**English:** swap the instruction for the easier one, and the answer stays the same, whatever number you start from.

**Extra:** it belongs to `Op.easier`. If there's no easier step, nobody has to show that it does the same.

**If:**
- `small`: `v` fits in 64 bits.

**Proof:** a constant below 2⁶⁴, and any number `a` with 64 bits.
- `v = 2 ^ v.log2`: if `v` is a power of two, there's something easier for three of the operations.
  Why: then multiplying, dividing and what's left over are all about where the bits are.
  - `lt`, `six`, `wide`: say how far to move the bits.
    Why: `v` is 2 to the power of some `k`, and since `v` is below 2⁶⁴, `k` is below 64. A chip only looks at the lowest six bits of how far it should move, and `k` fits in those.
    Math: `v = 2 ^ v.log2` is v = 2ᵏ, with k < 64
  - `mul`: multiplying: move the bits up by `k`.
    Why: that's `a` times 2ᵏ, and what goes over 64 bits falls off. The same happens when you multiply.
    Math: `a <<< k = a * v` is a · 2ᵏ mod 2⁶⁴ = a · v mod 2⁶⁴
  - `div`: dividing: move them down by `k`.
    Why: what falls off at the end is what's left over, and dividing throws that away too.
    Math: `a >>> k = a / v` is ⌊a / 2ᵏ⌋ = ⌊a / v⌋
  - `mod`: what's left over: keep the lowest `k` bits.
    Why: `v - 1` has a 1 in exactly those places, so “and” with it keeps those and nothing else.
    Math: `a &&& (v - 1) = a % v` is the lowest k bits of a = a mod 2ᵏ
- `¬v = 2 ^ v.log2`: if it isn't one, there's nothing to show.
  Why: then the compiler leaves everything as it is. It does that for all other operations too.

The easier instruction always gives the same number. Lean's library has the facts about moving bits, and `omega` does the small sums. The rest is written out. -/
theorem Op.easier_right {op : Op} {v : Nat} (small : v < 2 ^ 64) (a : Word) : (op.easier v).1.eval a (BitVec.ofNat 64 (op.easier v).2) = op.eval a (BitVec.ofNat 64 v) := by
  unfold easier; split
  · rename_i h
    have lt : v.log2 < 64 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (h ▸ small)
    have six : (BitVec.ofNat 64 v.log2 % 64#64).toNat = v.log2 := by rw [BitVec.toNat_umod, BitVec.toNat_ofNat]; show v.log2 % 2 ^ 64 % 64 = _; omega
    have wide : (BitVec.ofNat 64 v).toNat = 2 ^ v.log2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; exact h
    cases op with
    | mul =>
      refine BitVec.eq_of_toNat_eq ?_
      show (a <<< (BitVec.ofNat 64 v.log2 % 64#64)).toNat = (a * BitVec.ofNat 64 v).toNat
      rw [BitVec.shiftLeft_eq', six, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, wide]
    | div =>
      refine BitVec.eq_of_toNat_eq ?_
      show (a >>> (BitVec.ofNat 64 v.log2 % 64#64)).toNat = (a / BitVec.ofNat 64 v).toNat
      rw [BitVec.ushiftRight_eq', six, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv, wide]
    | mod =>
      refine BitVec.eq_of_toNat_eq ?_
      show (a &&& BitVec.ofNat 64 (v - 1)).toNat = (a % BitVec.ofNat 64 v).toNat
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_umod, wide, show v - 1 = 2 ^ v.log2 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]
    | _ => rfl
  · rfl

/-- A number that the code works out. -/
inductive Num where
  /-- One of the numbers that the argument is made of. -/
  | arg (i : Nat)
  /-- Something that the function got on the way. The first one has number 0. -/
  | got (k : Nat)
  | lit (n : Nat)
  | two (op : Op) (a b : Num)
  /-- The lowest byte of a number, with zeros in front. -/
  | byte (a : Num)
  /-- The same bits, but each one the other way around. -/
  | not (a : Num)
  deriving Lean.ToExpr, Inhabited, BEq, DecidableEq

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
  /-- Load the eight bytes from a place on, as one number. It gets the next free number. -/
  | loadWord (from_ : Place)
  /-- Put all eight bytes of `value` at a place. -/
  | storeWord (to : Place) (value : Num)
  /-- Call a function, with these numbers. `none` is the function itself. It answers with one number or two, and the first `kept` of them get the next free numbers.
  What there is to know about the call is thing number `info`. That one is never a number that the function has. -/
  | call (fn : Option Nat) (args : List Num) (kept info : Nat)
  /-- Work out a number and keep it. It gets the next free number, so nobody has to work it out again. -/
  | note (value : Num)
  /-- From here on, only these of the things that it got matter. The registers of all the others are free again. -/
  | forget (keep : List Nat)
  /-- Put thing number `k` in place `at_` on the function's own part of the stack too. Then its register can be free again, and the function still has it. -/
  | save (k at_ : Nat)
  deriving Lean.ToExpr

/-- Another function that gets called: its machine code. `far` says that all of it comes after the one that calls it. Somebody proved it by itself, and maybe that proof says nothing about a place to go back to
that's in the middle of it. For a function that calls the first one back, that can't be. It's `false` then, and the proof of that function has to be good for a place like that too. -/
structure Fn where
  code : Entry
  far  : Bool := true
  deriving Inhabited

/-- Something that a function wants to know before it goes on. -/
inductive Cond where
  /-- Are these two numbers equal? -/
  | same (a b : Num)
  /-- Is the first one below the second one? -/
  | below (a b : Num)
  deriving Lean.ToExpr

/-- What's left of a function that chooses. Each step has one way to go on, and each choice has two. -/
inductive Tree where
  | step (s : Step) (rest : Tree)
  | choose (c : Cond) (yes no : Tree)
  /-- It's done, and these are the numbers of the answer. -/
  | done (answer : List Num)
  /-- It starts all over, with these numbers as its argument. That's what's left of a function that calls itself as the very last thing. -/
  | again (args : List Num)
  deriving Lean.ToExpr, Inhabited

/-- What fits in one instruction on some kind of computer, and in its registers. -/
structure Limits where
  /-- How many numbers of an argument come in registers. The others are on the stack. -/
  args   : Nat
  /-- How many of those stay where they are in a function that keeps things on the stack. The other ones of `args` go on the stack too, so that there are more registers to work in. -/
  stay   : Nat
  /-- How many eights there are between a function's own part of the stack and the numbers that came on the stack: one if a call puts the address to go back to there, and none if that's in a register. -/
  above  : Nat
  /-- Numbers have to be below this. -/
  number : Nat
  /-- So does the distance from the address in a register to the byte that's meant. -/
  offset : Nat
  /-- The distances that can go into an instruction for eight bytes at once. -/
  wide   : Nat → Bool
  /-- How many registers there are to work in, for an argument of so many numbers. -/
  room   : Nat → Nat
  /-- How many more registers it takes to do this, apart from those with the two numbers and the answer. The `Bool` says that the second number is surely not 0. -/
  extra  : Op → Bool → Nat
  /-- Can this be done with the second number inside of the instructions? Then that one takes no register. -/
  inside : Op → Nat → Bool
  /-- Can a number be compared with this one inside of an instruction? Then that takes no register either. -/
  compares : Nat → Bool
  deriving Inhabited

namespace Num

/-- What it means, if these are the argument's numbers and what it got. -/
def eval (xs : List Word) (gs : List (Got bits)) : Num → Word
  | arg i => xs[i]?.getD 0
  | got k => (gs[k]?.getD default).value.full
  | lit n => BitVec.ofNat 64 n
  | two op a b => op.eval (a.eval xs gs) (b.eval xs gs)
  | byte a => ((a.eval xs gs).setWidth 8).setWidth 64
  | not a => ~~~ a.eval xs gs

/-- **Math:** eval(e) mod 2⁸

**English:** what it means as a byte: only the lowest eight bits. -/
def low (xs : List Word) (gs : List (Got bits)) (e : Num) : Byte := (e.eval xs gs).setWidth 8

/-- **Math:** sure(e) = 1 if e is a number n with n mod 2⁶⁴ ≠ 0, and 0 for everything else

**English:** is this a number that's written in the code, and not 0? -/
def sure : Num → Bool
  | lit n => n % 2 ^ 64 ≠ 0
  | _ => false

theorem sure_right {xs : List Word} {gs : List (Got bits)} {e : Num} (h : e.sure = true) : e.eval xs gs ≠ 0 := by
  cases e <;> simp only [sure, Bool.false_eq_true, decide_eq_true_eq] at h
  rw [eval]; intro e; exact h ((BitVec.toNat_ofNat ..).symm.trans (congrArg BitVec.toNat e))

/-- **Math:** takes(e) = 0 if e is in a register already, and 1 for everything else

**English:** how many registers it takes to have this number: none if it's in one already. -/
def takes (L : Limits) : Num → Nat
  | arg i => if i < L.args then 0 else 1
  | got _ => 0
  | _ => 1

theorem takes_le (L : Limits) (e : Num) : e.takes L ≤ 1 := by cases e <;> simp only [takes] <;> (try split) <;> decide

/-- Is this a number that's written in the code, and that goes inside of the instructions? -/
def goesInside (L : Limits) (op : Op) : Num → Bool
  | lit v => v < L.number && L.inside op v
  | _ => false

/-- Can we do this with `room` free registers, if the first `n` numbers of the argument are in registers, `w` eights are on the stack, and it got `g` things? Number `L.args + j` is what's in place `j` on the stack. It takes
a register to look at that. -/
def ok (L : Limits) (n w g : Nat) : Num → Nat → Bool
  | arg i, room => i < n || (L.args ≤ i && i < L.args + w && 1 ≤ room)
  | got k, _ => k < g
  | lit v, room => v < L.number && 1 ≤ room
  | two op a b, room => 1 ≤ room && a.ok L n w g room && (b.goesInside L op || b.ok L n w g (room - 1) && 1 + b.takes L + L.extra op b.sure ≤ room)
  | byte a, room => 1 ≤ room && a.ok L n w g room
  | not a, room => 1 ≤ room && a.ok L n w g room

end Num

/-- The place as a number. -/
def Place.number (xs : List Word) (gs : List (Got bits)) (p : Place) : Word :=
  match p.offset with | none => p.base.eval xs gs | some i => p.base.eval xs gs + BitVec.ofNat 64 i

/-- **Math:** number(p) mod 2ⁿ, if addresses have n bits

**English:** the place as an address. The code works that out as a number, and if addresses are shorter than that, only the end of it counts. -/
def Place.eval (xs : List Word) (gs : List (Got bits)) (p : Place) : Address bits := (p.number xs gs).setWidth bits

def Place.ok (L : Limits) (n w g : Nat) (p : Place) (room : Nat) : Bool := p.base.ok L n w g room && p.offset.getD 0 < L.offset

/-- The same for eight bytes at once. -/
def Place.wide (L : Limits) (n w g : Nat) (p : Place) (room : Nat) : Bool := p.base.ok L n w g room && L.wide (p.offset.getD 0)

namespace Step

/-- How many things has it got after this step, if it was `g` before? -/
def after (g : Nat) : Step → Nat
  | load _ | loadWord _ | note _ => g + 1
  | call _ _ kept _ => g + kept
  | store .. | storeWord .. | forget _ | save .. => g

/-- What it does with memory, if it got `g` things already. Noting a number does nothing with it: that's like a call that gets no memory. Forgetting something or putting it away doesn't either, and that's not
even among the acts. -/
def act (xs : List Word) (gs : List (Got bits)) (g : Nat) : Step → Act bits
  | load p => .got (p.eval xs gs) (gs[g]?.getD default).value.low
  | store p v => .put (p.eval xs gs) (v.low xs gs)
  | loadWord p => .gotWord (p.eval xs gs) (gs[g]?.getD default).value.full
  | storeWord p v => .putWord (p.eval xs gs) (v.eval xs gs)
  | call _ _ _ info => .called (gs[info]?.getD default).gave (gs[info]?.getD default).lent (gs[info]?.getD default).back
  | note _ | forget _ | save .. => .called .empty [] .empty

/-- A function can hand over this many numbers. Lean's own functions get 21 at most. -/
abbrev _root_.LeanLean.Compile.mostArgs : Nat := 128

/-- Everything that it gets on the way takes a register. `f` is how many functions there are to call. -/
def ok (L : Limits) (f n w g : Nat) : Step → Bool
  | load p => g < L.room n && p.ok L n w g (L.room n - g)
  | store p v => v.ok L n w g (L.room n - g) && p.ok L n w g (L.room n - g - 1)
  | loadWord p => g < L.room n && p.wide L n w g (L.room n - g)
  | storeWord p v => v.ok L n w g (L.room n - g) && p.wide L n w g (L.room n - g - 1)
  | call fn args kept _ => g < L.room n && kept ≤ 2 && g + kept ≤ L.room n && fn.all (· < f) && args.length ≤ mostArgs &&
      args.all (·.ok L n w g (L.room n - g - 1))
  | note v => g < L.room n && v.ok L n w g (L.room n - g)
  | forget _ => true
  | save k _ => k < g

end Step

/-! ## Where the things are

At first, thing number `k` that a function got is in register number `k` of those to work in. That's a waste once some of them aren't needed any more. So the code can move the ones that are to the front. The list `regs`
says which thing is where: number `regs[i]` is in register `i`.

If that's not enough, or if the argument has more numbers than there are registers for them, the function gets a **frame**, its own part of the stack, for as long as it runs. From the stack pointer on, there's this in it, eight boxes for each:
- the numbers of the argument that came in registers and don't stay there,
- the things that the function put away,
- maybe one that's empty, because the stack pointer has to be at a multiple of 16,
- where to go back to, if that's on the stack,
- and then the numbers of the argument that came on the stack. Those are the caller's boxes, but the function may use them. -/

/-- How many numbers the argument has, and how many places there are to put something away. With `none`, everything stays in registers, and the function takes no stack for itself. -/
structure Frame where
  count : Nat
  slots : Option Nat := none
  deriving Lean.ToExpr, Inhabited, BEq, DecidableEq

namespace Frame
variable (L : Limits) (F : Frame)

/-- How many numbers of the argument stay in their registers. -/
def regs : Nat := match F.slots with | none => F.count | some _ => min F.count L.stay
/-- How many go from their registers to the stack. -/
def homes : Nat := match F.slots with | none => 0 | some _ => min F.count L.args - min F.count L.stay
/-- How many eights the function takes for itself. -/
def size : Nat := match F.slots with | none => 0 | some s => (F.homes L + s + 1) / 2 * 2
/-- How many eights it can look at, from the stack pointer on. -/
def words : Nat := match F.slots with | none => 0 | some _ => F.size L + L.above + (F.count - L.args)
/-- Which of those number `i` of the argument is in, if it's not in a register. -/
def home (i : Nat) : Nat := if i < L.args then i - F.regs L else F.size L + L.above + (i - L.args)

/-- All of it is close enough to the stack pointer. -/
def ok : Bool := match F.slots with | none => F.count ≤ L.args | some _ => F.count ≤ mostArgs && F.words L ≤ 256

end Frame

/-- Which things are where: the ones in registers, in their order, and the ones that were put away. -/
structure Live where
  regs : List Nat
  put  : List (Option Nat) := []
  deriving Lean.ToExpr, Inhabited

/-- At the start, the function has got nothing, and nothing is put away. -/
def Frame.start (F : Frame) : Live := ⟨[], match F.slots with | none => [] | some s => List.replicate s none⟩

/-- Where number `i` of the argument is. There's nothing behind the last one, and that counts as 0. -/
def Frame.argAt (L : Limits) (F : Frame) (i : Nat) : Num := if i < F.regs L then .arg i else if i < F.count then .arg (L.args + F.home L i) else .lit 0
/-- Where thing number `k` is. If it's nowhere, this is a register that has nothing in it, and `ok` says no to that. -/
def Frame.gotAt (L : Limits) (F : Frame) (l : Live) (k : Nat) : Num :=
  match l.put with
  | [] => .got (l.regs.idxOf k)
  | put => if l.regs.idxOf k < l.regs.length then .got (l.regs.idxOf k) else
      if put.idxOf (some k) < put.length then .arg (L.args + (F.homes L + put.idxOf (some k))) else .got l.regs.length

/-- The same number, with each thing by the place where it is. -/
def Num.at_ (L : Limits) (F : Frame) (l : Live) : Num → Num
  | arg i => F.argAt L i
  | got k => F.gotAt L l k
  | lit n => lit n
  | two op a b => two op (a.at_ L F l) (b.at_ L F l)
  | byte a => byte (a.at_ L F l)
  | not a => not (a.at_ L F l)

section
variable (L : Limits) (F : Frame)

def Cond.at_ (l : Live) : Cond → Cond
  | same a b => same (a.at_ L F l) (b.at_ L F l)
  | below a b => below (a.at_ L F l) (b.at_ L F l)

def Place.at_ (l : Live) (p : Place) : Place := ⟨p.base.at_ L F l, p.offset⟩

def Step.at_ (l : Live) : Step → Step
  | load p => load (p.at_ L F l)
  | store p v => store (p.at_ L F l) (v.at_ L F l)
  | loadWord p => loadWord (p.at_ L F l)
  | storeWord p v => storeWord (p.at_ L F l) (v.at_ L F l)
  | call f args kept info => call f (args.map (·.at_ L F l)) kept info
  | note v => note (v.at_ L F l)
  | forget keep => forget (keep.map l.regs.idxOf)
  | save k at_ => save (l.regs.idxOf k) at_

end

/-- Which things are where after a step, if it got `g` things before. -/
def Step.live (l : Live) (g : Nat) : Step → Live
  | load _ | loadWord _ | note _ => { l with regs := l.regs ++ [g] }
  | call _ _ kept _ => { l with regs := l.regs ++ (List.range kept).map (g + ·) }
  | store .. | storeWord .. => l
  | forget keep => { l with regs := keep }
  | save k at_ => { l with put := l.put.set at_ (some k) }

/-! The same for a whole list of steps, with `g` things that it got before the first one. -/

def acts (xs : List Word) (gs : List (Got bits)) : Nat → List Step → List (Act bits)
  | _, [] => []
  | g, .forget _ :: ss | g, .save .. :: ss => acts xs gs g ss
  | g, s :: ss => s.act xs gs g :: acts xs gs (s.after g) ss

def loaded (g : Nat) (ss : List Step) : Nat := ss.foldl Step.after g

/-! ## Choices -/

/-- What the question means. -/
def Cond.holds (xs : List Word) (gs : List (Got bits)) : Cond → Prop
  | same a b => a.eval xs gs = b.eval xs gs
  | below a b => (a.eval xs gs).toNat < (b.eval xs gs).toNat

/-- **English:** from this point of the function, with these numbers, it takes these steps, and then it's at that point. The proof of each claim follows one such way,
and there's one for every choice that the function can make. -/
inductive Takes (xs : List Word) (gs : List (Got bits)) : Nat → Tree → List Step → Nat → Tree → Prop where
  | here {g t} : Takes xs gs g t [] g t
  | step {g s rest ss g' e} (go : Takes xs gs (s.after g) rest ss g' e) : Takes xs gs g (.step s rest) (s :: ss) g' e
  | yes {g c yes no ss g' e} (h : c.holds xs gs) (go : Takes xs gs g yes ss g' e) : Takes xs gs g (.choose c yes no) ss g' e
  | no {g c yes no ss g' e} (h : ¬ c.holds xs gs) (go : Takes xs gs g no ss g' e) : Takes xs gs g (.choose c yes no) ss g' e

/-! ## What other functions answer -/

/-- **Math:** there are x and y with words(x) = args, memory(x) = gave, lent(x) = lent, words(y) = the numbers and memory(y) = back, such that the
code comes back from x with y

**English:** this is really what the function answers to these numbers. All that's known about it is its promise. Whether somebody proved
that, or somebody assumes it, makes no difference here. -/
def Answers (T : Target bits) (code : Entry) (far : Prop) (args : List Word) (got second info : Got bits) (kept : Nat) : Prop :=
  ∃ (α β : Type) (_ : Passed α bits) (_ : Passed β bits) (x : α) (y : β), Works T code x y info.stack far ∧ Passed.words bits x = args ∧
    (1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full) ∧ (2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) ∧
    Passed.memory x = info.gave ∧ Passed.lent x = info.lent ∧ Passed.memory y = info.back

/-- The code of the function that gets called. `whole` is the code of the function itself. -/
def codeOf (whole : Entry) (fns : List Fn) : Option Nat → Entry
  | none => whole
  | some i => (fns[i]?.getD default).code
/-- Does all of it come after the function that calls it? -/
def isFar (fns : List Fn) : Option Nat → Prop
  | none => False
  | some i => (fns[i]?.getD default).far = true

/-- **English:** everything that it gets on the way has the right shape: a byte for each load, the number itself for each one that it notes, and what the function answers for each call. -/
def Gets (T : Target bits) (whole : Entry) (fns : List Fn) (xs : List Word) (gs : List (Got bits)) : Nat → List Step → Prop
  | _, [] => True
  | g, .load _ :: ss => (∃ b, (gs[g]?.getD default).value = .byte b) ∧ Gets T whole fns xs gs (g + 1) ss
  | g, .store .. :: ss => Gets T whole fns xs gs g ss
  | g, .loadWord _ :: ss => (∃ w, (gs[g]?.getD default).value = .word w) ∧ Gets T whole fns xs gs (g + 1) ss
  | g, .storeWord .. :: ss => Gets T whole fns xs gs g ss
  | g, .call f args kept info :: ss => Answers T (codeOf whole fns f) (isFar fns f) (args.map (·.eval xs gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept ∧
      Gets T whole fns xs gs (g + kept) ss
  | g, .note v :: ss => (gs[g]?.getD default).value = .word (v.eval xs gs) ∧ Gets T whole fns xs gs (g + 1) ss
  | g, .forget _ :: ss | g, .save .. :: ss => Gets T whole fns xs gs g ss

/-- The part of the compiler's proof that's the same everywhere. Take an account of permissions that has what the program does with memory, and a line in it for
the memory of `y`. Then it's enough to show that the code really does that with memory and leaves the numbers of `y`. What it leaves behind on the stack doesn't
matter. -/
theorem works_if {T : Target bits} {code : Entry} {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) (stack : Nat) (far : Prop) {ws : List (Act bits)}
    {held : List (Option (Erased (Piece bits)))} (account : Account (Passed.memory x) (Passed.lent x) ws held)
    (i : Nat) {last : Erased (Piece bits)} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out) (over : (Passed.lent y : List (Piece bits)) = [])
    (run : ∀ place back s, Enters T code place back x s stack → (far → ¬ row place code.bytes.length back) → AllTrue s.2 ws →
      (∀ a ∈ ws, a.Within (Passed.memory x) (Passed.lent x)) →
      ∃ t m, Path T (fun a => row place code.bytes.length a ∨ T.Runs a) (fun a => (Passed.memory x).Has a ∨ T.Free x s.1 stack a)
          (fun a => T.Takes place code.bytes.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) s t ∧ T.BackAt back t ∧
        (∀ i (h : i < (Passed.words bits y).length), T.answer[i]?.map (· t.1) = some (Passed.words bits y)[i]) ∧
        After s.2 ws m ∧ (∀ a, ¬ T.Free x s.1 stack a → t.2 a = m a) ∧ T.kept s.1 t.1) :
    Works T code x y stack far := by
  have r := account.right
  refine ⟨fun place back s call out => ?_, fun a ha => r.part i last hi a (memory ▸ ha), over⟩
  have loan : ∀ a, (Passed.memory x).Has a → ¬ Among (Passed.lent x) a := fun a ha => (call.apart a ha).2.1
  obtain ⟨t, m, path, home, has, after, off, kept⟩ := run place back s call out
    (r.gets loan _ call.argument.memory call.argument.lent) (r.within loan)
  refine ⟨t, path, home, ⟨has, ?_, by rw [over]; nofun⟩, fun a ha free => ?_, kept⟩
  · intro a v hv
    have mine : (Passed.memory x).Has a := r.part i last hi a (by rw [← memory, Piece.Has, hv]; nofun)
    rw [off a fun h => (call.room a h).2.2.2 mine]
    exact r.true_ _ m call.argument.memory after i last hi a v (memory ▸ hv)
  · rw [off a free]; exact after_rest (r.within loan) after a ha

end LeanLean.Compile
