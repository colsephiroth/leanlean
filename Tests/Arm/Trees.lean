import Tests.Trees
import Tests.Arm.New
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Trees.lean` as Arm machine code. -/

namespace Tests.Trees

compile_def has for arm
compile_def hasWord for arm
compile_def hasKey for arm
compile_def howMany for arm
compile_def mixed for arm
compile_def isIn for arm
compile_def sameLists for arm
compile_def mixedList for arm

compile_def look for arm
compile_def put for arm
compile_def drop for arm
compile_def total for arm
compile_def inOrder for arm
compile_def lookDown for arm
compile_def single for arm
compile_def counted for arm

end Tests.Trees
