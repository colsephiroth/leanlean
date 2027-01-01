import Tests.Making
import Tests.Texts
import Tests.Bytes
import Tests.OtherCounts

/-! Functions that make values, as x86-64 machine code with the made-up layout from `Tests/OtherCounts.lean`. -/

namespace Tests
open LeanLean Compile

run_cmd Lean.Elab.Command.liftTermElabM do Command.compilePool (withOther Command.x86 `other) ``otherCounts

namespace Making
compile_other halve add flips insert toList firstTwice
-- Here two bytes come at the end of a string, so nothing may count on Lean's one 0.
compile_other hello wordText sameOr
-- And here the bytes of a `ByteArray` don't begin where a whole word could.
compile_other Bytes.three Bytes.setThere Bytes.glue Bytes.between Bytes.spelled Bytes.countByte

example (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine otherCounts desk P.bytes.out (.value w (made xs) :: others)) (stack : 48 * xs.length + 240 < 2 ^ 31) :
    Makes X86.linux halve.other.code otherCounts desk (desk, w, P) (halve xs) others P (halve.other.room xs) (48 * xs.length + 240) := halve.other.compiled xs desk w others P h stack

example (name : String) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine otherCounts desk P.bytes.out (.value w (made name) :: others)) :
    ∃ stack, Makes X86.linux hello.other.code otherCounts desk (desk, w, P) (hello name) others P (hello.other.room name) stack := ⟨_, hello.other.compiled name desk w others P h⟩
end Making
end Tests
