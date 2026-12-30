import Tests.Widths
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Widths.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def wideSum
compile_def wideMinus
compile_def wideTimes
compile_def wideUp
compile_def wideNot
compile_def sideBySide
compile_def cutOut
compile_def turnedBits
compile_def ones
compile_def topBit at any size
compile_def sameBits
compile_def lessBits
compile_def clockTimes
compile_def clockBack
compile_def onClock

end Tests.Making
