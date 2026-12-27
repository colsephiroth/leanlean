import Tests.X86.OtherCounts
import Tests.Arm.OtherCounts
import Tests.Whole

/-! `Int`s with the other layout from `OtherCounts.lean`. A word has 20 bits of one there, so nothing may count on Lean's 32. -/

namespace Tests.Making
compile_other Place.turn signs
compile_other_arm Place.turn signs
end Tests.Making
