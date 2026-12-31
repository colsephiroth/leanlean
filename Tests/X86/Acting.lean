import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Acting.lean` as x86-64 machine code. -/

namespace Tests.Acting

compile_def feed
compile_def between
compile_def again
compile_def skip
compile_def forEach
compile_def tryBoth
compile_def oneThenOther
compile_def total
compile_def nested
compile_def nest
compile_def bump
compile_def double
compile_def once
compile_def keep
compile_def onEach
compile_def orElse

end Tests.Acting
