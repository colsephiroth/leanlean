import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Acting.lean` in Lean's own monads, as x86-64 machine code. -/

namespace Tests.Acting

compile_def onEach
compile_def oneAfterTheOther
compile_def inCore
compile_def inMeta
compile_def ifInClasses
compile_def inClasses

end Tests.Acting
