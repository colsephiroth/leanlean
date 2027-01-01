import LeanLean.Machine.X86
import LeanLean.Machine.Call

/-! # Layer 5: calling a function on a PC or server with Linux -/

namespace LeanLean.X86

/-- The registers that a function leaves as they were: `rbx`, `rbp`, and `r12` to `r15`. -/
def theirs : List Reg := [rbx, rbp, 12, 13, 14, 15]

/-- x86_64-unknown-linux-gnu: a 64-bit Intel or AMD chip, with the rules for calls that all programs on Linux follow (the System V ABI).
Every C compiler there follows them, and so does Lean.

**English:** the arguments come in `rdi`, `rsi`, `rdx`, `rcx`, `r8` and `r9`, in that order, and the answer goes back in `rax`, then `rdx`. If there are more than six numbers, the others are on the stack, eight boxes for each,
the seventh one lowest. The function may use those boxes for itself, and C compilers do that too. That's what the rules say for arguments of one number each. Arguments of two numbers come the same way, but one of those never gets split: if only one register
is left for it, all of it goes on the stack. We don't do that, so for C it has to be written as two numbers. A call puts the address to go back to on the stack, right below the numbers that are there,
so `rsp` points at it. Those eight boxes are the slip. The stack grows down, so the next `n` boxes of it are the ones right below `rsp`. When the function is done they're off the stack: `rsp` is 8 higher. A function leaves the
registers in `theirs` alone. The core didn't write the code itself just before. -/
abbrev linux : Target 64 where
  chip := chip
  pc c := c.pc
  argument := [fun c => c.r rdi, fun c => c.r rsi, fun c => c.r rdx, fun c => c.r rcx, fun c => c.r 8, fun c => c.r 9]
  more := some fun c => c.r rsp + 8
  answer := [fun c => c.r rax, fun c => c.r rdx]
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ wordAt s.2 (s.1.r rsp) = back
  slip c := row (c.r rsp) 8
  stack c n := row (c.r rsp - BitVec.ofNat 64 n) n
  kept c c' := c'.r rsp = c.r rsp + 8 ∧ ∀ q ∈ theirs, c'.r q = c.r q

/-! ## The real chip

Our description knows forty-nine instructions. A C compiler uses many more. For a program that calls C, we can't say everything that the chip does, so
here is how we say what we know about it: it does what our description says wherever that says something, and anything else can be anything. -/

/-- What a real chip has on top of our description. Nobody has to fill this in: a claim about a program that calls C holds for every one of these.

**English:**
- `Rest`: what else is in a core and that we haven't described, like what a newer chip has above the first 128 bits of `xmm0`. None of our instructions changes any of that. The one thing that a real chip does there is to note down what happened in a calculation with
  a point, and then what this says about C that looks at those notes is wrong: see `TRUST.md`.
- `ready`: what Linux's rules say about those when a function is called and when it comes back, like that the direction flag is off.
- `usual`: is the chip's setting for numbers with a point the usual one? Only then do the instructions that calculate with those have a meaning in our description: see `Core.Can`.
- `step`: what the chip does where our description says nothing.
- `reads` and `writes`: which boxes that takes something from, and which it puts something in.
- `notes`: `wrote` still has every box that the core has written to. -/
structure RealChip where
  Rest   : Type
  ready  : Rest → Prop
  usual  : Rest → Bool
  step   : (Core × Rest) × Mem 64 → Option ((Core × Rest) × Mem 64)
  reads  : (Core × Rest) × Mem 64 → Word → Prop
  writes : (Core × Rest) × Mem 64 → Word → Prop
  notes  : ∀ s t a, step s = some t → t.1.1.wrote a = true → s.1.1.wrote a = true ∨ writes s a

/-- **Math:** ready(r) ⇒ usual(r) for all r

**English:** whenever the chip is ready for a call, its setting for numbers with a decimal point is the usual one. -/
def RealChip.Points (real : RealChip) : Prop := ∀ r, real.ready r → real.usual r = true

/-- **Math:** step((c, r), m) = ((c', r), m') if our chip goes from (c, m) to (c', m'), and real.step((c, r), m) if our chip has no next step

**English:** it does what our description says, and leaves the rest alone. That goes for the setting too, so if that's the usual one, it stays that way. Where our description has no meaning, it does what the real chip does. -/
def RealChip.chip (real : RealChip) : Hardware 64 Empty where
  Core := Core × real.Rest
  step := fun ((c, r), m) => match hereIn (real.usual r) c m with
    | some i => some ((((c.exec m i).1, r), (c.exec m i).2), [])
    | none => (real.step ((c, r), m)).map (·, [])
  reads := fun ((c, r), m) a => match hereIn (real.usual r) c m with
    | some i => row c.pc i.bytes.length a ∨ c.loads i a
    | none => real.reads ((c, r), m) a
  writes := fun ((c, r), m) a => match hereIn (real.usual r) c m with
    | some i => c.stores i a
    | none => real.writes ((c, r), m) a
  gives := nofun
  gets := nofun

/-- Linux on a real chip. The rules for calls are the same as in `linux`, with two more that a C compiler counts on: `rsp` is 8 more than a
multiple of 16 when a function starts, and the rest of the chip is ready, before and after.

A function that's proved for `linux` keeps its promise here too, on every real chip: see `on_real`. -/
abbrev linuxOn (real : RealChip) : Target 64 where
  chip := real.chip
  pc c := c.1.pc
  argument := [fun c => c.1.r rdi, fun c => c.1.r rsi, fun c => c.1.r rdx, fun c => c.1.r rcx, fun c => c.1.r 8, fun c => c.1.r 9]
  more := some fun c => c.1.r rsp + 8
  answer := [fun c => c.1.r rax, fun c => c.1.r rdx]
  called code place back s := ((∀ a, row place code.length a → s.1.1.wrote a = false) ∧ wordAt s.2 (s.1.1.r rsp) = back) ∧
    (s.1.1.r rsp).toNat % 16 = 8 ∧ real.ready s.1.2
  slip c := row (c.1.r rsp) 8
  stack c n := row (c.1.r rsp - BitVec.ofNat 64 n) n
  kept c c' := (c'.1.r rsp = c.1.r rsp + 8 ∧ ∀ q ∈ theirs, c'.1.r q = c.1.r q) ∧ real.ready c'.2

end LeanLean.X86
