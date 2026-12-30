import Tests.Refs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Refs.lean` as x86-64 machine code. -/

namespace Tests.Refs

compile_def push
compile_def fresh
compile_def pushBoth
compile_def exchange
compile_def addAll
compile_def keepLast
compile_def orNothing
compile_def own
compile_def behind
compile_def counted

end Tests.Refs
