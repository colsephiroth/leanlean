import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Acting.lean` that make new ones and that work in Lean's own monads, as x86-64 machine code. -/

namespace Tests.Acting

compile_def nested
compile_def nest
compile_def onEach
compile_def oneAfterTheOther

end Tests.Acting
