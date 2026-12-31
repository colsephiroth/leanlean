import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Acting.lean` that make a new one for each round, and the ones with `foldlM`, as x86-64 machine code. -/

namespace Tests.Acting

compile_def nested
compile_def nest
compile_def foldList
compile_def foldArray
compile_def tally

end Tests.Acting
