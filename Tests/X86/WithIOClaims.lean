import Tests.X86.WithIO

/-! What a claim about a function in `IO` looks like, and what comes of one. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

/-- **Math:** for all x, y and every world, the code always comes back from (x, y) with bothOf(x, y), or with 0 if there were fewer than room(bothOf, x, y) boxes that nobody had ever used -/
theorem bothOf_compiled (x y : UInt64) (world : Void IO.RealWorld) (desk : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out others) :
    Makes linux bothOf.code leanCounts desk (desk, x, y, P) (bothOf x y world) others P (bothOf.room x y world) 288 := bothOf.compiled x y world desk others P h

/-- **Math:** bothOf(x, y) = error "zero" if x = 0 or y = 0, and else ok [[x], [y]] -/
theorem bothOf_says (x y : UInt64) (world : Void IO.RealWorld) :
    bothOf x y world = if x = 0 ∨ y = 0 then .error (.userError "zero") world else .ok [[x], [y]] world := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [bothOf, notZero, hx, hy] <;> rfl

end Tests.Making
