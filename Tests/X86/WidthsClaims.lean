import Tests.X86.Widths

/-! What a claim looks like for a number whose width is an argument, and what such a number looks like in memory. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** for every width w and all x, y < 2ʷ, the code always comes back from (w, x, y) with (x + y) mod 2ʷ, or with 0 if there's not enough room -/
theorem wideSum_compiled (w : Nat) (x y : BitVec w) (desk a b c : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value a (made w) :: .value b (made x) :: .value c (made y) :: others)) :
    Makes linux wideSum.code leanCounts desk (desk, a, b, c, P) (x + y) others P (wideSum.room w x y) 688 := wideSum.compiled w x y desk a b c others P h

/-- **Math:** made(x) = made(nat(x)) -/
theorem wide_is_nat (w : Nat) (x : BitVec w) : made x = made x.toNat := rfl
/-- **Math:** made(i) = made(nat(i)), for every i < n -/
theorem below_is_nat (n : Nat) (i : Fin n) : made i = made i.val := rfl

end Tests.Making
