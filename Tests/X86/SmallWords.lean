import Tests.SmallWords
import Tests.X86.New
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/SmallWords.lean` as x86-64 machine code. -/

namespace Tests.Values

compile_def Key.sum
compile_def Key.isStop
compile_def Key.which
compile_def Key.less
compile_def Key.high
compile_def Marks.count
compile_def Marks.width
compile_def Small.orElse

end Tests.Values

namespace Tests.Making

compile_def Dot.both
compile_def corner
compile_def Dot.turned
compile_def stroke
compile_def Stroke.again
compile_def Stroke.as
compile_def Stroke.beside
compile_def Stroke.apart
compile_def letters
compile_def noStroke

end Tests.Making
