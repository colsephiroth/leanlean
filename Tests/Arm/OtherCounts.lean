import Tests.Making
import Tests.Texts
import Tests.OtherCounts

/-! Functions that make values, as Arm machine code with the made-up layout from `Tests/OtherCounts.lean`. -/

namespace Tests
open LeanLean Compile

run_cmd Lean.Elab.Command.liftTermElabM do Command.compilePool (withOther Command.arm `otherArm) ``otherCounts

namespace Making
compile_other_arm halve add flips insert toList firstTwice
-- Here two bytes come at the end of a string, so nothing may count on Lean's one 0.
compile_other_arm hello wordText sameOr
end Making
end Tests
