import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.Digits
import Tests.Texts

/-! The functions in `Tests/Texts.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def greeting
compile_def nothing
compile_def together
compile_def repeated
compile_def shout
compile_def endLine
compile_def numberText
compile_def wordText
compile_def hello
compile_def answer
compile_def orNobody
compile_def longer
compile_def sameOr
compile_def lines
compile_def joined
compile_def commas
compile_def stars
compile_def withName
compile_def without
compile_def names

end Tests.Making
