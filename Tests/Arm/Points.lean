import Tests.Points
import LeanLean.Programs.Points
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Points.lean` as Arm machine code: the ones that only look at the bits. There's no description yet of how an Arm chip calculates with numbers with a decimal point. -/

namespace Tests.Points

compile_def opposite for arm
compile_def size for arm
compile_def noneOr for arm
compile_def isNone for arm
compile_def isPlain for arm
compile_def isEndless for arm
compile_def isEqual for arm
compile_def bitsOf for arm
compile_def withBits for arm
compile_def whole for arm
compile_def thirtyTwo for arm
compile_def sixteen for arm
compile_def byte for arm
compile_def Making.ifNumber for arm

/-- error: So far I can't calculate with numbers with a decimal point on Arm. -/
#guard_msgs in
compile_def sum for arm
/-- error: So far I can't calculate with numbers with a decimal point on Arm. -/
#guard_msgs in
compile_def ofByte for arm

end Tests.Points
