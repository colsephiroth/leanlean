import Tests.SmallWords
import Tests.Arm.New
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/SmallWords.lean` as Arm machine code. -/

namespace Tests.Values

compile_def Key.sum for arm
compile_def Key.isStop for arm
compile_def Key.which for arm
compile_def Key.less for arm
compile_def Key.high for arm
compile_def Marks.count for arm
compile_def Marks.width for arm
compile_def Small.orElse for arm

end Tests.Values

namespace Tests.Making

compile_def Dot.both for arm
compile_def corner for arm
compile_def Dot.turned for arm
compile_def stroke for arm
compile_def Stroke.again for arm
compile_def Stroke.as for arm
compile_def Stroke.beside for arm
compile_def Stroke.apart for arm
compile_def letters for arm
compile_def noStroke for arm

end Tests.Making
