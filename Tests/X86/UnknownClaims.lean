import Tests.X86.Unknown

/-! What a claim looks like about a value that nobody here can describe. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** for every map lib.other that says what a `Settings` is made of, the code always comes back from (j, n) with add(j, n), or with 0 if there's not enough room -/
theorem job_add_compiled (lib : Lib linux leanCounts) (j : Job) (n : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made j) :: .value v (made n) :: others)) :
    MakesAnywhere lib.on Job.add.code leanCounts desk (desk, w, v, P) (j.add n) others P (Job.add.room j n) 256 := Job.add.compiled lib j n desk w v others P h

/-- **Math:** made(s) = lib.other(s), for every s in `Settings` -/
theorem settings_other (lib : Lib linux leanCounts) (s : Settings) : made s = lib.other s := rfl

end Tests.Making
