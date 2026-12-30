import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm
import LeanLean.Programs.Pool.DigitsArm
import Tests.Texts

/-! The functions in `Tests/Texts.lean` as Arm machine code. -/

namespace Tests.Making

compile_def greeting for arm
compile_def nothing for arm
compile_def together for arm
compile_def repeated for arm
compile_def shout for arm
compile_def endLine for arm
compile_def numberText for arm
compile_def wordText for arm
compile_def hello for arm
compile_def answer for arm
compile_def orNobody for arm
compile_def longer for arm
compile_def sameOr for arm
compile_def lines for arm
compile_def joined for arm
compile_def commas for arm
compile_def stars for arm
compile_def withName for arm
compile_def without for arm
compile_def names for arm

end Tests.Making
