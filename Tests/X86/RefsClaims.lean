import Tests.X86.Refs

/-! What a claim about a function with references looks like, and what comes of one. -/

namespace Tests.Refs
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

variable {S S' : Store} {r s : IO.Ref (List Nat)} {xs ys : List Nat} {x : Nat}

/-- **Math:** if push(r, x) leads from S to S', then the code always comes back, and S' is what's in the references then. Or it comes back with 0. That happens only if there were fewer than room(push, r, x, S) boxes that nobody had ever used, and
then what's in the references is what some of the steps of push(r, x) wrote. -/
theorem push_compiled (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (MadeOf.made r) :: .value v (MadeOf.made x) :: .store S.made :: others)) (answer : Unit) (does : (push.does r x).on S = some (answer, S')) :
    MakesOn linux push.code leanCounts desk (desk, w, v, P) (ST.Out.mk answer world : ST.Out IO.RealWorld Unit) S' (push.does r x) S others P (push.room r x S world) 208 :=
  push.compiled r x S world desk w v others P h answer S' does

/-- What `push` does, written down by the compiler. -/
theorem push_does : push.does r x = .read r fun xs => .write r (x :: xs) fun _ => .done () := rfl

/-- **Math:** if S(r) = xs, then push(r, x) leads from S to S[r ↦ x :: xs]

**English:** this only takes the four rules, and nothing about machine code. -/
theorem push_says (is : S.get? r = some xs) : (push.does r x).on S = some ((), S.put r (x :: xs)) := by
  simp only [push_does, Doing.on, is, Option.bind_some]

/-- **Math:** if S(r) = xs, then room(push, r, x, S) = 24

**English:** one new cell is enough, whatever is in the reference. -/
theorem push_room (is : S.get? r = some xs) (world : Void IO.RealWorld) : push.room r x S world = 24 := Store.room_read is _

/-- **Math:** if S(r) = xs, and push(r, x) stops somewhere on the way, then S(r) is xs or x :: xs, and nothing else has changed.

**English:** so whoever gets the 0 still knows what's in the references, and can go on with them. -/
theorem push_stops {T : Store} (is : S.get? r = some xs) (h : (push.does r x).Stops S T) : T = S ∨ T = S.put r (x :: xs) := by
  obtain ⟨n, h⟩ := h
  match n with
  | 0 => cases h; exact .inl rfl
  | 1 => simp only [push_does, Doing.first, Doing.on, is, Option.bind_some] at h; cases h; exact .inl rfl
  | n + 2 => simp only [push_does, Doing.first, Doing.on, is, Option.bind_some] at h; cases n <;> (simp only [Doing.first, Doing.on] at h; cases h; exact .inr rfl)

/-- And for any function: each reference that was there still has something in it, of the type that it should. -/
example {t : Doing IO.RealWorld Unit} {T : Store} (is : S.get? r = some xs) (h : t.Stops S T) : ∃ ys, T.get? r = some ys := h.get? is

end Tests.Refs
