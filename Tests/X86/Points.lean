import Tests.Points
import LeanLean.Programs.Points
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.PointWhole
import LeanLean.Programs.Pool.Ints

/-! Functions from `Tests/Points.lean` as x86-64 machine code. -/

namespace Tests.Points

compile_def sum
compile_def minus
compile_def times
compile_def over
compile_def root
compile_def isBelow
compile_def isAtMost
compile_def isSame
compile_def isOther
compile_def isEqual
compile_def opposite
compile_def size
compile_def isNone
compile_def isPlain
compile_def isEndless
compile_def bitsOf
compile_def withBits
compile_def toFahrenheit
compile_def shares
compile_def endless
compile_def thirds
compile_def noneOr
compile_def ofWhole
compile_def ofThirtyTwo
compile_def ofSixteen
compile_def ofByte
compile_def ofNat
compile_def mean
compile_def whole
compile_def thirtyTwo
compile_def sixteen
compile_def byte
compile_def smaller
compile_def larger
compile_def smallerNumber
compile_def largerNumber
compile_def percent
compile_def wholeRoot
compile_def bright
compile_def far
compile_def twice
compile_def curve
compile_def largerRoot
compile_def between
compile_def better
compile_def tenths
compile_def nextX
compile_def nextY
compile_def steps
compile_def next

/-! These make a value, or look at one. -/

compile_def Making.ifNumber
compile_def Making.scaled
compile_def Making.meanOf
compile_def Making.tooLarge
compile_def Making.spread
compile_def Making.Place.moved
compile_def Making.weighed

/-! In these, a number can be too large for a register. -/

compile_def Making.asFloats
compile_def Making.belowToo
compile_def Making.average
compile_def Making.readAs
compile_def Making.sizeInBits
compile_def Making.wordLengths
compile_def Making.lowWords

end Tests.Points
