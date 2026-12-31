import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Acting.lean` as x86-64 machine code. The others are in `ActingMore.lean` and `ActingInside.lean`. -/

namespace Tests.Acting

compile_def feed
compile_def between
compile_def again
compile_def forEach
compile_def oneThenOther
compile_def total
compile_def bump
compile_def addTo
compile_def double
compile_def once
compile_def keep
compile_def tryBoth

end Tests.Acting
