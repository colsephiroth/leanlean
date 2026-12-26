import Tests.Rules

/-! Functions with rules, all the way from Lean to Arm code. They're the same as in `Tests/X86/Rules.lean`. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

compile_def exactChange for arm
theorem exactChange_compiled (paid price : Nat) (h : price ≤ paid) (paid_fits : paid < 2 ^ 64) (price_fits : price < 2 ^ 64) :
    Returns bare exactChange.arm.code (paid, price) (paid - price) := exactChange.arm.compiled paid price h paid_fits price_fits
example : exactChange.arm.code = assemble [.sub 0 0 1, .ret 30] := by decide +kernel

compile_def twiceSmall for arm
example (x : UInt64) (h : 2 * x.toNat < 2 ^ 64) : Returns bare twiceSmall.arm.code x (twiceSmall x h) := twiceSmall.arm.compiled x h
def twiceIfSmall' (x : UInt64) : UInt64 := if x < 1000 then x + x else x
compile_def twiceIfSmall for arm
compile_def twiceIfSmall' for arm
example (x : UInt64) : Returns bare twiceIfSmall.arm.code x (twiceIfSmall x) := twiceIfSmall.arm.compiled x
example : twiceIfSmall.arm.code = twiceIfSmall'.arm.code := by decide +kernel
compile_def firstItem for arm
example (xs : List UInt64) (h : xs ≠ []) (xs_at : At leanLayout xs) : Returns bare firstItem.arm.code xs_at (xs.head h) := firstItem.arm.compiled xs h xs_at

compile_def discount for arm
theorem discount_compiled (price : Nat) (off : Percent) (h : price < 10000) :
    Returns bare discount.arm.code (price, off) (price * off / 100) := discount.arm.compiled price off h (by omega) (by have := off.2; omega)

compile_def halfOf for arm
compile_def quarterOf for arm
theorem quarterOf_compiled (p : Percent) : Returns bare quarterOf.arm.code p (quarterOf p) 32 := quarterOf.arm.compiled p (by have := p.2; omega)
compile_def percentAtMost for arm
example (n : Nat) (n_fits : n < 2 ^ 64) : Returns bare percentAtMost.arm.code n (percentAtMost n) := percentAtMost.arm.compiled n n_fits
compile_def itemAt for arm
example (b : Buf) (i : {i : Nat // i < b.size}) (i_fits : i.1 < 2 ^ 64) : Returns bare itemAt.arm.code (Lent.mk b, i) (b[i.1]) := itemAt.arm.compiled b i i_fits
compile_def upTo for arm
example (n : Percent) (h : upTo n < 2 ^ 64) : Returns bare upTo.arm.code n (upTo n) (16 * n) := upTo.arm.compiled n (by have := n.2; omega) (by have := n.2; omega) h

compile_def refund for arm

end Tests.Arm
