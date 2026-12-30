import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! What a claim doesn't say about a function that gets something to do, like an `IO UInt64`: how often it does that, and in which order. It's only about the answer.

The theorems here are true, and that's what's missing: code that does something once has the claim about doing it twice. Once the claims say more, the first two can't be proved any more, and then what `Snippets/Compiler.md` says
about this has to change too. -/

namespace Tests.HowOften
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

/-- Do it once. -/
def once (a : IO UInt64) : IO UInt64 := a
/-- Do it twice, and give the second answer. -/
def twice (a : IO UInt64) : IO UInt64 := do let _ ← a; a

compile_def once
compile_def twice

/-- **Math:** for every a and every world there's a number *room* such that the code of `once` always comes back with twice(a), or with 0 if fewer than *room* boxes in a row were free

**English:** that's the claim about `twice`, and the code of `once` has it too. Whatever twice(a) answers, a answers that in some world, and the claim about `once` holds for every world. -/
theorem once_passes_for_twice (lib : Lib linux leanCounts) (a : IO UInt64) (world : Void IO.RealWorld) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made a) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    ∃ room, MakesAnywhere lib.on once.code leanCounts desk (desk, w, P) (twice a world) (.note spare :: others) P room (max 192 spare.toNat) := by
  have key : ∃ world', twice a world = once a world' := by
    show ∃ world', (EST.bind a fun _ => a) world = a world'
    cases e : a world with
    | ok x s => exact ⟨s, by simp only [EST.bind, e]⟩
    | error x s => exact ⟨world, by simp only [EST.bind, e]⟩
  obtain ⟨world', e⟩ := key
  exact ⟨_, e ▸ once.compiled lib a world' desk w spare others P h small⟩

/-- Something to do that changes the state, twice. The state is in a reference, and this function never looks at it: it only hands it on. -/
def again (a : StateRefT Nat BaseIO Unit) : StateRefT Nat BaseIO Unit := do a; a
/-- Don't do it at all. -/
def skip (_a : StateRefT Nat BaseIO Unit) : StateRefT Nat BaseIO Unit := pure ()

compile_def again
compile_def skip

/-- **Math:** for every a, every reference r and every world there's a number *room* such that the code of `skip` always comes back with again(a, r), or with 0 if fewer than *room* boxes in a row were free

**English:** the answer is always `()`, so code that does nothing has the claim too. -/
theorem skip_passes_for_again (lib : Lib linux leanCounts) (a : StateRefT Nat BaseIO Unit) (r : IO.Ref Nat) (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made a) :: .value v (made r) :: others)) :
    ∃ room, MakesAnywhere lib.on skip.code leanCounts desk (desk, w, v, P) (again a r world) others P room 192 :=
  ⟨_, skip.compiled lib a r world desk w v others P h⟩

/-- **Math:** let w stand for a, let the note say s with 1024 ≤ s < 2³¹, and let S be what's in the references. Then a call of a always comes back, and S is still what's in the references.

**English:** that's why nothing here is false. What a word for something to do promises includes that it leaves everything as it was, the references too. So one that writes to a reference has no such word, and a claim about a function
that gets one says nothing about it. -/
theorem changes_nothing (lib : Lib linux leanCounts) {ε α : Type} [MadeOf ε] [MadeOf α] (a : Void IO.RealWorld → EST.Out ε IO.RealWorld α) (world : Void IO.RealWorld) (S : List Made) (desk w v spare : Word) (enough : Enough spare) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made a) :: .value v (made world) :: .note spare :: .store S :: others)) :
    ∃ r, lib.Reply a desk w v spare P world (.store S :: others) r ∧ (r.1 ≠ 0 → LeanLean.Fine leanCounts desk r.2.bytes.out (.value r.1 (made (a world)) :: .note spare :: still leanCounts (.store S :: others) spare.toNat) ∧
      .store S ∈ still leanCounts (.store S :: others) spare.toNat) :=
  let ⟨r, k⟩ := Lib.reply enough h
  ⟨r, k, fun found => ⟨(k.gives.found found).1, List.mem_filter.2 ⟨.head _, rfl⟩⟩⟩

/-- And nobody can make one here yet. -/
def putFive (r : IO.Ref Nat) : List (IO Unit) := [r.set 5]

/-- error: I can't look into 'ST.Prim.Ref.swap'. -/
#guard_msgs in compile_def putFive

end Tests.HowOften
