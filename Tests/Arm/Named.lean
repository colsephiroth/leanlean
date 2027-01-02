import Tests.Arm.Compiled
import Tests.Named
import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Named.lean`, all the way to the bytes. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

compile_def Named.plain for arm
compile_def Named.adds for arm
/-- **English:** saying that it wraps costs nothing. It's the same instructions as for a plain `x + y`. -/
example : Named.adds.arm.code = Named.plain.arm.code := rfl

compile_def Named.wraps for arm
compile_def Named.wrapsByte for arm
compile_def Named.addStops for arm
compile_def Named.subStops for arm
compile_def Named.mulStops for arm
compile_def Named.addStopsByte for arm
compile_def Named.mulStopsByte for arm
compile_def Named.addOr for arm
compile_def Named.subOr for arm
compile_def Named.mulOr for arm
compile_def Named.mulOrByte for arm
compile_def Named.divideOr for arm
compile_def Named.plainMoves for arm
compile_def Named.movesAgain for arm
/-- **English:** the same goes for moving bits. -/
example : Named.movesAgain.arm.code = Named.plainMoves.arm.code := rfl
compile_def Named.movesAgainByte for arm
compile_def Named.upOr for arm
compile_def Named.downOr for arm
compile_def Named.downOrByte for arm
compile_def Named.takeAway for arm
compile_def Named.atLeastZero for arm
compile_def Named.wellBelow for arm
compile_def Named.lastByte for arm
compile_def Named.byteOr for arm

/-- **Math:** for all x and y, calling the code with x and y always comes back, with min(x + y, 2⁶⁴ - 1)

**English:** the bytes stop at the biggest number, and that's proved for every `x` and `y`. -/
theorem addStops_right (x y : UInt64) : Returns bare Named.addStops.arm.code (x, y) (Named.addStops x y) ∧ (Named.addStops x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) :=
  ⟨Named.addStops.arm.compiled x y, x.toNat_saturatingAdd y⟩

/-! These give back something new, so they ask for memory. -/

compile_def Making.tryAdd for arm
compile_def Making.firstOnes for arm

end Tests.Arm
