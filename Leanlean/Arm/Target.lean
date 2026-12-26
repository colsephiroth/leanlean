import Leanlean.Arm
import Leanlean.Call

/-! # Layer 5: calling a function on a 64-bit Arm -/

namespace Leanlean.Arm

/-- A 64-bit Arm core, with Arm's own rules for calls (AAPCS64). Nothing in here needs an operating system.

**English:** the argument is in `x0`, `x1` and so on, and so is the answer. For arguments of one or two numbers each,
that's what Arm's rules say, as long as all of them fit in the first eight registers. `x30` says where to go back to, so there's no slip in memory. A function
leaves `x18` to `x30` alone. The code is at a multiple of 4, and the core didn't write it itself just before. The stack isn't described yet, so no function gets
any. -/
abbrev bare : Target 64 where
  chip := chip
  pc c := c.pc
  argument := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  answer := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ place.toNat % 4 = 0 ∧ s.1.x 30 = back
  slip _ _ := False
  stack _ _ _ := False
  kept c c' := ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → c'.x r = c.x r

end Leanlean.Arm
