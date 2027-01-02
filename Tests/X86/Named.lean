import Tests.X86.Compiled
import Tests.Named
import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Named.lean`, all the way to the bytes. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

compile_def Named.plain
compile_def Named.adds
/-- **English:** saying that it wraps costs nothing. It's the same bytes as for a plain `x + y`. -/
example : Named.adds.code = Named.plain.code := rfl

compile_def Named.wraps
compile_def Named.wrapsByte
compile_def Named.addStops
compile_def Named.subStops
compile_def Named.mulStops
compile_def Named.addStopsByte
compile_def Named.mulStopsByte
compile_def Named.addOr
compile_def Named.subOr
compile_def Named.mulOr
compile_def Named.mulOrByte
compile_def Named.divideOr
compile_def Named.plainMoves
compile_def Named.movesAgain
/-- **English:** the same goes for moving bits. -/
example : Named.movesAgain.code = Named.plainMoves.code := rfl
compile_def Named.movesAgainByte
compile_def Named.upOr
compile_def Named.downOr
compile_def Named.downOrByte
compile_def Named.takeAway
compile_def Named.atLeastZero
compile_def Named.wellBelow
compile_def Named.lastByte
compile_def Named.byteOr

/-- **Math:** for all x and y, calling the code with x and y always comes back, with min(x + y, 2⁶⁴ - 1)

**English:** the bytes stop at the biggest number, and that's proved for every `x` and `y`. -/
theorem addStops_right (x y : UInt64) : Returns linux Named.addStops.code (x, y) (Named.addStops x y) ∧ (Named.addStops x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) :=
  ⟨Named.addStops.compiled x y, x.toNat_saturatingAdd y⟩

/-! These give back something new, so they ask for memory. -/

compile_def Making.tryAdd
compile_def Making.firstOnes

end Tests.X86
