import Tests.X86.Refs

/-! What a claim about a function with references looks like, and what comes of one. -/

namespace Tests.Refs
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

variable {S S' : Store} {r s : IO.Ref (List Nat)} {xs ys : List Nat} {x : Nat}

/-- **Math:** if push(r, x) leads from S to S', then the code always comes back, and S' is what's in the references then. Or it comes back with 0, and there wasn't enough room. -/
theorem push_compiled (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (MadeOf.made r) :: .value v (MadeOf.made x) :: .store S.made :: others)) (answer : Unit) (does : (push.does r x).on S = some (answer, S')) :
    MakesOn linux push.code leanCounts desk (desk, w, v, P) (ST.Out.mk answer world : ST.Out IO.RealWorld Unit) S' others P 208 := push.compiled r x S world desk w v others P h answer S' does

/-- What `push` does, written down by the compiler. -/
theorem push_does : push.does r x = .read r fun xs => .write r (x :: xs) fun _ => .done () := rfl

/-- **Math:** if S(r) = xs, then push(r, x) leads from S to S[r ↦ x :: xs]

**English:** this only takes the four rules, and nothing about machine code. -/
theorem push_says (is : S.get? r = some xs) : (push.does r x).on S = some ((), S.put r (x :: xs)) := by
  simp only [push_does, Doing.on, is, Option.bind_some]

end Tests.Refs
