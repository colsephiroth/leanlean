import LeanLean.Machine.Arm
import LeanLean.Machine.Call

/-! # Layer 5: calling a function on a 64-bit Arm -/

namespace LeanLean.Arm

/-- A 64-bit Arm core, with Arm's own rules for calls (AAPCS64). Nothing in here needs an operating system, and Linux on Arm follows the same rules.

**English:** the argument is in `x0`, `x1` and so on, and so is the answer. If it has more than eight numbers, the others are on the stack, eight boxes for each: the ninth one is where `sp` points. The function may use
those boxes for itself, and C compilers do that too. That's what Arm's rules say for arguments of one number each. Arguments of two numbers come the same way, but one of those never gets split: if only one register is left for it, all of it goes on the stack.
We don't do that, so for C it has to be written as two numbers. `x30` says where to go back to, so there's no slip in memory. The stack grows down, so the
next `n` boxes of it are the ones right below `sp`, and `sp` is a multiple of 16 at every call. A function
leaves `x18` to `x30` alone, and `sp` too. The code is at a multiple of 4, and the core didn't write it itself just before. -/
abbrev bare : Target 64 where
  chip := chip
  pc c := c.pc
  argument := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  more := some fun c => c.sp
  answer := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ place.toNat % 4 = 0 ∧ s.1.x 30 = back ∧ s.1.sp.toNat % 16 = 0
  slip _ _ := False
  stack c n := row (c.sp - BitVec.ofNat 64 n) n
  kept c c' := c'.sp = c.sp ∧ ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → c'.x r = c.x r

/-! ## The real chip

Our description knows twenty-eight instructions. A C compiler uses many more. For a program that calls C, we can't say everything that the chip does, so
here is how we say what we know about it: it does what our description says wherever that says something, and anything else can be anything. -/

/-- What a real chip has on top of our description. Nobody has to fill this in: a claim about a program that calls C holds for every one of these.

**English:**
- `Rest`: registers that we haven't described, like the ones for numbers with a point.
- `ready`: what Arm's rules say about those when a function is called and when it comes back.
- `step`: what the chip does where our description says nothing.
- `reads` and `writes`: which boxes that takes something from, and which it puts something in.
- `notes`: `wrote` still has every box that the core has written to. -/
structure RealChip where
  Rest   : Type
  ready  : Rest → Prop
  step   : (Core × Rest) × Mem 64 → Option ((Core × Rest) × Mem 64)
  reads  : (Core × Rest) × Mem 64 → Word → Prop
  writes : (Core × Rest) × Mem 64 → Word → Prop
  notes  : ∀ s t a, step s = some t → t.1.1.wrote a = true → s.1.1.wrote a = true ∨ writes s a

/-- **Math:** step((c, r), m) = ((c', r), m') if our chip goes from (c, m) to (c', m'), and real.step((c, r), m) if our chip has no next step

**English:** it does what our description says, and leaves the rest alone. Where our description has no meaning, it does what the real chip does. -/
def RealChip.chip (real : RealChip) : Hardware 64 Empty where
  Core := Core × real.Rest
  step := fun ((c, r), m) => match here c m with
    | some i => some ((((c.exec m i).1, r), (c.exec m i).2), [])
    | none => (real.step ((c, r), m)).map (·, [])
  reads := fun ((c, r), m) a => match here c m with
    | some i => row c.pc 4 a ∨ c.loads i a
    | none => real.reads ((c, r), m) a
  writes := fun ((c, r), m) a => match here c m with
    | some i => c.stores i a
    | none => real.writes ((c, r), m) a
  gives := nofun
  gets := nofun

/-- A real chip. The rules for calls are the same as in `bare`, but for the registers that a function leaves alone. A C compiler counts on `x19` to `x29` and `sp`, and no more: it uses
`x30` for itself, and on Linux `x18` too. The rest of the chip is ready, before and after.

A function that's proved for `bare` keeps its promise here too, on every real chip: see `on_real`. -/
abbrev bareOn (real : RealChip) : Target 64 where
  chip := real.chip
  pc c := c.1.pc
  argument := (List.range 8).map fun i c => c.1.x (BitVec.ofNat 5 i)
  more := some fun c => c.1.sp
  answer := (List.range 8).map fun i c => c.1.x (BitVec.ofNat 5 i)
  called code place back s := ((∀ a, row place code.length a → s.1.1.wrote a = false) ∧ place.toNat % 4 = 0 ∧ s.1.1.x 30 = back ∧ s.1.1.sp.toNat % 16 = 0) ∧ real.ready s.1.2
  slip _ _ := False
  stack c n := row (c.1.sp - BitVec.ofNat 64 n) n
  kept c c' := (c'.1.sp = c.1.sp ∧ ∀ r : Reg, 19 ≤ r.toNat → r.toNat ≤ 29 → c'.1.x r = c.1.x r) ∧ real.ready c'.2

end LeanLean.Arm
