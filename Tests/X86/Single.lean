import Tests.Single
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Functions from `Tests/Single.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def further
compile_def atStart
compile_def atEnd
compile_def firstList
compile_def Shelf.put
compile_def turnFront

end Tests.Making
