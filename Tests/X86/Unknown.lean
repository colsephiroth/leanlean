import Tests.Unknown
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Unknown.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def joinFloats
compile_def pick
compile_def Job.add
compile_def Job.title
compile_def nameOr

end Tests.Making
