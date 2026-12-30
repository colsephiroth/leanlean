import Tests.Rules
import LeanLean.Machine.X86.Target

/-! Functions with rules, all the way from Lean to the bytes. A rule is only there for the proofs, so the bytes are what they'd be without it. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

compile_def exactChange
/-- **Math:** for all a, b < 2⁶⁴ with b ≤ a, the code always comes back from (a, b) with a - b

**English:** whoever calls the code has to know that the rule holds, just like in Lean. The code doesn't check it. -/
theorem exactChange_compiled (paid price : Nat) (h : price ≤ paid) (paid_fits : paid < 2 ^ 64) (price_fits : price < 2 ^ 64) :
    Returns linux exactChange.code (paid, price) (paid - price) := exactChange.compiled paid price h paid_fits price_fits
example : exactChange.code = assemble [.mov rax rdi, .sub rax rsi, .ret] := by decide +kernel

compile_def twiceSmall
example (x : UInt64) (h : 2 * x.toNat < 2 ^ 64) : Returns linux twiceSmall.code x (twiceSmall x h) := twiceSmall.compiled x h
/-- The `if` is in the code, and the proof that comes from it isn't. -/
def twiceIfSmall' (x : UInt64) : UInt64 := if x < 1000 then x + x else x
compile_def twiceIfSmall
compile_def twiceIfSmall'
example (x : UInt64) : Returns linux twiceIfSmall.code x (twiceIfSmall x) := twiceIfSmall.compiled x
example : twiceIfSmall.code = twiceIfSmall'.code := by decide +kernel
compile_def firstItem
example (xs : List UInt64) (h : xs ≠ []) (xs_at : At leanLayout xs) : Returns linux firstItem.code xs_at (xs.head h) := firstItem.compiled xs h xs_at

/-! A value with a rule is just the value: `off` is one number in one register. -/

compile_def discount
theorem discount_compiled (price : Nat) (off : Percent) (h : price < 10000) :
    Returns linux discount.code (price, off) (price * off / 100) := discount.compiled price off h (by omega) (by have := off.2; omega)

compile_def halfOf
compile_def quarterOf
theorem quarterOf_compiled (p : Percent) : Returns linux quarterOf.code p (quarterOf p) 32 := quarterOf.compiled p (by have := p.2; omega)
compile_def percentAtMost
example (n : Nat) (n_fits : n < 2 ^ 64) : Returns linux percentAtMost.code n (percentAtMost n) := percentAtMost.compiled n n_fits
compile_def itemAt
example (b : Buf) (i : {i : Nat // i < b.size}) (i_fits : i.1 < 2 ^ 64) : Returns linux itemAt.code (Lent.mk b, i) (b[i.1]) := itemAt.compiled b i i_fits
compile_def upTo
example (n : Percent) (h : upTo n < 2 ^ 64) : Returns linux upTo.code n (upTo n) (32 * n) := upTo.compiled n (by have := n.2; omega) (by have := n.2; omega) h

/-! An answer that's made new, with a rule in the middle. -/

compile_def refund

end Tests.X86
