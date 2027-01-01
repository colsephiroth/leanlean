import Tests.Trees
import Tests.X86.New
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Trees.lean` as x86-64 machine code. -/

namespace Tests.Trees

compile_def has
compile_def hasWord
compile_def hasKey
compile_def howMany
compile_def mixed
compile_def isIn
compile_def sameLists
compile_def mixedList

compile_def look
compile_def put
compile_def drop
compile_def total
compile_def inOrder
compile_def lookDown
compile_def single
compile_def counted

end Tests.Trees
