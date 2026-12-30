import Tests.X86.Unknown

/-! What a claim looks like about a value that nobody here can describe. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** for every map lib.other that says what a `Thunk Nat` is made of, the code always comes back from (j, n) with add(j, n), or with 0 if there's not enough room -/
theorem job_add_compiled (lib : Lib linux leanCounts) (j : Job) (n : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made j) :: .value v (made n) :: others)) :
    MakesAnywhere lib.on Job.add.code leanCounts desk (desk, w, v, P) (j.add n) others P (Job.add.room j n) 256 := Job.add.compiled lib j n desk w v others P h

/-- **Math:** made(Settings(deep, say, later, extra)) = cell₀(link(made(deep)), link(made(say)), link(lib.other(later)), usize(extra))

**English:** it's clear where each of the four is. Only what `later` looks like is all up to `lib`. -/
theorem settings_made (lib : Lib linux leanCounts) (deep : Nat) (say : String → IO Unit) (later : Thunk Nat) (extra : USize) :
    made (⟨deep, say, later, extra⟩ : Settings) = .cell 0 [.linked (made deep), .linked (made say), .linked (lib.other later), .special .usize extra.toUInt64.toNat] := rfl

end Tests.Making
