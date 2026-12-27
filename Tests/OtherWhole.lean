import Tests.X86.OtherCounts
import Tests.Arm.OtherCounts
import Tests.Whole

/-! `Int`s with the other layout from `OtherCounts.lean`. A word has 20 bits of one there, and in a block the size and the sign have other places, so nothing may count on Lean's 32 bits. -/

namespace Tests
open LeanLean Compile
run_cmd Lean.Elab.Command.liftTermElabM do Command.compileInts (withOther Command.x86 `other) ``otherCounts
run_cmd Lean.Elab.Command.liftTermElabM do Command.compileInts (withOther Command.arm `otherArm) ``otherCounts

namespace Making
compile_other Place.turn signs
compile_other_arm Place.turn signs

/-- An `Int` of any size, with this layout too. -/
example (is : List Int) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine otherCounts desk P.bytes.out (.value w (made is) :: others)) :
    ∃ stack, Makes X86.linux signs.other.code otherCounts desk (desk, w, P) (signs is) others P (signs.other.room is) stack := ⟨_, signs.other.compiled is desk w others P h⟩

end Making
end Tests
