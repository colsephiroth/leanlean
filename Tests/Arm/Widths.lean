import Tests.Widths
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Widths.lean` as Arm machine code. -/

namespace Tests.Making

compile_def wideSum for arm
compile_def wideMinus for arm
compile_def wideTimes for arm
compile_def wideUp for arm
compile_def wideNot for arm
compile_def sideBySide for arm
compile_def cutOut for arm
compile_def turnedBits for arm
compile_def ones for arm
compile_def topBit at any size for arm
compile_def sameBits for arm
compile_def lessBits for arm
compile_def clockTimes for arm
compile_def clockBack for arm
compile_def onClock for arm

end Tests.Making
