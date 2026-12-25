import Leanlean.X86
import Leanlean.Call

/-! # Layer 5: calling a function on a PC or server with Linux -/

namespace Leanlean.X86

/-- The registers that a function leaves as they were: `rbx`, `rbp`, and `r12` to `r15`. -/
def theirs : List Reg := [rbx, rbp, 12, 13, 14, 15]

/-- x86_64-unknown-linux-gnu: a 64-bit Intel or AMD chip, with the rules for calls that all programs on Linux follow (the System V ABI).
Every C compiler there follows them, and so does Lean.

**English:** the argument comes in `rdi`, then `rsi`, and the answer goes back in `rax`, then `rdx`. Those rules allow up to six numbers in
registers, but only two for a single value, and so far a function has a single argument. A call puts the address to go back to on the stack,
so `rsp` points at it. Those eight boxes are the slip. When the function is done they're off the stack: `rsp` is 8 higher. A function leaves the
registers in `theirs` alone. The core didn't write the code itself just before. -/
abbrev linux : Target where
  chip := chip
  pc c := c.pc
  argument := [fun c => c.r rdi, fun c => c.r rsi]
  answer := [fun c => c.r rax, fun c => c.r rdx]
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ wordAt s.2 (s.1.r rsp) = back
  slip c := row (c.r rsp) 8
  kept c c' := c'.r rsp = c.r rsp + 8 ∧ ∀ q ∈ theirs, c'.r q = c.r q

end Leanlean.X86
