import Tests.Claims
import Tests.X86.Choices
import Tests.X86.New
import Tests.X86.Numbers
import Tests.X86.Values
import Tests.X86.Rows
import Tests.X86.Rules
import Tests.X86.Making
import Tests.X86.Named
import Tests.X86.FromLean
import Tests.X86.MakingMore
import Tests.X86.MakingMany
import Tests.X86.MakingSmall
import Tests.X86.MakingCalls
import Tests.X86.AnySize
import Tests.X86.AnySizeMore
import Tests.X86.Whole
import Tests.X86.WholeMore
import Tests.X86.Single
import Tests.X86.Days
import Tests.X86.WithIO
import Tests.X86.WithIOLoops
import Tests.X86.Iters
import Tests.X86.Joins
import Tests.X86.Parts
import Tests.X86.Letters
import Tests.X86.LettersLook
import Tests.X86.Matches
import Tests.X86.Proofs
import Tests.X86.Decided
import Tests.X86.Unknown
import Tests.X86.Along
import Tests.X86.Settings
import Tests.X86.SmallWords
import Tests.X86.Many
import Tests.X86.Widths
import Tests.X86.Dividing
import Tests.X86.Answers
import Tests.X86.WhichWay
import Tests.X86.Arrays
import Tests.X86.ArrayLoops
import Tests.X86.Texts
import Tests.X86.Catching
import Tests.X86.Handed
import Tests.X86.Acting
import Tests.X86.ActingMore
import Tests.X86.ActingInside
import Tests.X86.Refs
import Tests.X86.Steps
import Tests.X86.Maps
import Tests.X86.MapsInsert
import Tests.X86.Inside
import Tests.X86.Fresh
import Tests.X86.FreshMore
import Tests.X86.FreshIO
import Tests.X86.Ending
import Tests.X86.EndingMore
import Tests.X86.Partly
import Tests.X86.Mutual
import Tests.X86.MutualMore
import Tests.X86.Ways
import Tests.X86.Places
import Tests.X86.Points
import Tests.X86.PointsCalls
import Tests.X86.Circles
import Tests.X86.Algebra
import Tests.X86.Exprs
import Tests.X86.NewExprs
import Tests.X86.Bang
import Tests.X86.CallsC
import Tests.X86.MakingClaims
import Tests.X86.WaysClaims
import Tests.X86.NewCheats
import Tests.X86.PassedCheats
import Tests.X86.PoolCheats
import Tests.X86.NativeValues
import Tests.X86.RefusedNative
import Tests.Arm.Calls
import Tests.Arm.Choices
import Tests.RefusedValues
import Tests.Sizes

/-! The functions that `scripts/chips/CasesX86.lean` calls on a real x86-64 chip: all the ones from the files above. `Tests/OnChips.lean` says if there's a file missing here. -/

namespace Tests.X86
open LeanLean LeanLean.Compile

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- Every function that has code for x86-64, except for the few that `notCalled` in `Tests/Claims.lean` gives a reason for. -/
def called : List Called := called_on x86

end Tests.X86
