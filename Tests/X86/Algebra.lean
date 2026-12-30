import Tests.Algebra
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.Ints
import LeanLean.Programs.Pool.Whole

/-! The algebra behind `grind` from `Tests/Algebra.lean`, as x86-64 machine code. This is Lean's own function, and nothing about it was changed. -/

namespace Tests.Making
compile_def flattened
compile_def raised
compile_def build
end Tests.Making

compile_def Lean.Grind.CommRing.Expr.toPoly

namespace Tests.Algebra
open LeanLean Compile LeanLean.X86 Lean.Grind Lean.Grind.CommRing

/-- **Math:** let s = max(736, spare). For every formula e, the code comes back from e with at most s boxes of stack. Either memory or the stack didn't reach, or there's a polynomial p in memory with
p(x₁, x₂, …) = e(x₁, x₂, …) in every commutative ring, for all x₁, x₂, … there.

**English:** Lean proved long ago that multiplying out doesn't change what a formula means. Together with the claim from `compile_def`, that now holds for the machine code. -/
theorem toPoly_means (e : Expr) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made e) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    ∃ r : Word × Pool, Returns linux Expr.toPoly.code (desk, w, P) r (max 736 spare.toNat) ∧
      (r.1 = 0 → P.bytes.out.left desk < Expr.toPoly.room e spare) ∧
      (r.1 ≠ 0 → ∃ p : Poly, Fine leanCounts desk r.2.bytes.out (.value r.1 (made p) :: still leanCounts (.note spare :: others) (max 736 spare.toNat)) ∧
        ∀ {α : Type} [CommRing α] (x : Context α), p.denote x = e.denote x) := by
  obtain ⟨r, runs, gives, -⟩ := Expr.toPoly.compiled e desk w spare others P h small
  exact ⟨r, runs, fun z => (gives.none z).2, fun z => ⟨_, (gives.found z).1, fun x => Expr.denote_toPoly x e⟩⟩

end Tests.Algebra
