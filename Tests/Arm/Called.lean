import Tests.Claims
import Tests.Arm.Lending
import Tests.Arm.Choices
import Tests.Arm.New
import Tests.Arm.Numbers
import Tests.Arm.Values
import Tests.Arm.Rows
import Tests.Arm.Rules
import Tests.Arm.Making
import Tests.Arm.Named
import Tests.Arm.FromLean
import Tests.Arm.MakingMore
import Tests.Arm.MakingMany
import Tests.Arm.MakingSmall
import Tests.Arm.MakingCalls
import Tests.Arm.AnySize
import Tests.Arm.AnySizeMore
import Tests.Arm.Whole
import Tests.Arm.WholeMore
import Tests.Arm.Single
import Tests.Arm.Days
import Tests.Arm.WithIO
import Tests.Arm.WithIOLoops
import Tests.Arm.Iters
import Tests.Arm.Joins
import Tests.Arm.Letters
import Tests.Arm.LettersLook
import Tests.Arm.Matches
import Tests.Arm.Proofs
import Tests.Arm.Decided
import Tests.Arm.Unknown
import Tests.Arm.Along
import Tests.Arm.Settings
import Tests.Arm.SmallWords
import Tests.Arm.Many
import Tests.Arm.Widths
import Tests.Arm.Dividing
import Tests.Arm.Answers
import Tests.Arm.WhichWay
import Tests.Arm.Arrays
import Tests.Arm.ArrayLoops
import Tests.Arm.Sorting
import Tests.Arm.Texts
import Tests.Arm.Catching
import Tests.Arm.Handed
import Tests.Arm.Acting
import Tests.Arm.ActingMore
import Tests.Arm.ActingInside
import Tests.Arm.Refs
import Tests.Arm.Steps
import Tests.Arm.Maps
import Tests.Arm.MapsInsert
import Tests.Arm.Inside
import Tests.Arm.Fresh
import Tests.Arm.FreshMore
import Tests.Arm.FreshIO
import Tests.Arm.Ending
import Tests.Arm.EndingMore
import Tests.Arm.Partly
import Tests.Arm.Mutual
import Tests.Arm.MutualMore
import Tests.Arm.Ways
import Tests.Arm.Places
import Tests.Arm.Points
import Tests.Arm.Circles
import Tests.Arm.Algebra
import Tests.Arm.Exprs
import Tests.Arm.NewExprs
import Tests.Arm.Bang
import Tests.Sizes

/-! The functions that `scripts/chips/CasesArm.lean` calls on a real Arm chip: all the ones from the files above. `Tests/OnChips.lean` says if there's a file missing here. -/

namespace Tests.Arm
open LeanLean LeanLean.Compile

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- Every function that has code for Arm, except for the few that `notCalled` in `Tests/Claims.lean` gives a reason for. -/
def called : List Called := called_on arm

end Tests.Arm
