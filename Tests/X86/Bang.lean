import Tests.Bang
import LeanLean.Programs.Rows
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Bang.lean`, as machine code. The strict mode of the lint is on in this package, and it has nothing to say here, because `Tests/Bang.lean` has switched it off for these. -/

namespace Tests.Rows.Bang
open LeanLean Compile LeanLean.X86

compile_def at_
compile_def last
compile_def byte
compile_def byteToo
compile_def sum

end Tests.Rows.Bang

namespace Tests.Making.Bang
open LeanLean LeanLean.X86

compile_def at_
compile_def name
compile_def last
compile_def head
compile_def rest
compile_def nth
compile_def inside
compile_def cell
compile_def set
compile_def never
compile_def says
compile_def more
compile_def function
compile_def entry
compile_def grade
compile_def orFail

/-! ## What such a claim looks like

It's the example in `Snippets/Compiler.md`. The claim is the same kind as for any other function, and what the function gives when something is missing is an ordinary theorem. -/

theorem missing (xs : Array String) (i : Nat) (h : xs.size ≤ i) : name xs i = "Happy " := by simp [name, h]

theorem name_compiled (xs : Array String) (i : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made i) :: others)) :
    Makes linux name.code leanCounts desk (desk, w, v, P) (name xs i) others P (name.room xs i) 368 := name.compiled xs i desk w v others P h

end Tests.Making.Bang
