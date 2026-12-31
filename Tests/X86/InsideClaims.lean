import Tests.X86.Inside

/-! What a claim looks like about a function in `CoreM` or `MetaM`, and what comes of one. -/

namespace Tests.Refs
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

variable {S S' : Store} {r : IO.Ref (List Nat)} {xs : List Nat} {x : Nat} {context : Lean.Core.Context} {state : ST.Ref IO.RealWorld Lean.Core.State}

/-- What `ask` does, written down by the compiler: read `r`, and that's the answer. -/
theorem ask_does {r : IO.Ref Nat} : ask.does r context state = .read r fun x => .done (.ok x) := rfl
/-- With Lean's own `get` in there, that's `ask` itself. -/
theorem ask_does_is (r : IO.Ref Nat) : (ask.does r context state).realE = ask r context state := ask.does_is r context state

/-- **Math:** if S(r) = n, then the code always comes back with n, and S is what's in the references then. Or it comes back with 0, if there were fewer than 16 boxes that nobody had ever used. That's true for every map lib.other that says what's in the
settings that nobody here can describe. -/
theorem ask_compiled (lib : Lib linux leanCounts) (r : IO.Ref Nat) (n : Nat) (is : S.get? r = some n) (world : Void IO.RealWorld) (desk u v w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value u (MadeOf.made r) :: .value v (MadeOf.made context) :: .value w (MadeOf.made state) :: .store S.made :: others)) :
    MakesOnAnywhere lib.on ask.code leanCounts desk (desk, u, v, w, P) (EST.Out.ok n world : EST.Out Lean.Exception IO.RealWorld Nat) S (ask.does r context state) S others P 16 208 :=
  ask.compiled lib r context state S world desk u v w others P h (.ok n) S (by simp only [ask_does, Doing.on, is, Option.bind_some])

/-- **Math:** if S(r) = [], then takeOut(r) stops with the error “empty”, and if S(r) = x :: xs, then the answer is x, and S[r ↦ xs] is what's in the references then -/
theorem takeOut_says : (is : S.get? r = some xs) → (takeOut.does r).on S = match xs with | [] => some (.error (.userError "empty"), S) | x :: xs => some (.ok x, S.put r xs) := by
  intro is; cases xs <;> simp only [takeOut.does, Doing.on, is, Option.bind_some]

/-- The message that `CoreM` stops with, at the place that Lean is at. -/
def nothingLeft (context : Lean.Core.Context) : Lean.Exception := .error context.ref (.ofFormatWithInfos ⟨.text "there's nothing left", {}⟩)

/-- **Math:** if S(r) = [], then takeInCore(r) stops with the error nothingLeft, and nothing has changed

**English:** `takeOut` stops with an error of `IO`, and `CoreM` turns that into one of its own. This only takes the four rules. -/
theorem takeInCore_empty (is : S.get? r = some []) : (takeInCore.does r context state).on S = some (.error (nothingLeft context), S) := by
  rw [takeInCore.does, Doing.either, Doing.on_bind, takeOut_says is]; rfl
theorem takeInCore_takes (is : S.get? r = some (x :: xs)) : (takeInCore.does r context state).on S = some (.ok x, S.put r xs) := by
  rw [takeInCore.does, Doing.either, Doing.on_bind, takeOut_says is]; rfl

end Tests.Refs
