import Tests.Rows
import LeanLean.Programs.Rows

/-! The functions from `Tests/Rows.lean`, as machine code. Each claim is about any array, bytes or string, wherever that is in memory, as long as it is there in Lean's own layout. -/

namespace Tests.Rows
open LeanLean Compile LeanLean.Arm

compile_def first for arm
compile_def last for arm
compile_def get for arm
compile_def maybe for arm
compile_def getD for arm
compile_def lastOr for arm
compile_def size for arm
compile_def none? for arm
compile_def noItems for arm
compile_def firstOr for arm
compile_def sum for arm
compile_def sumByPlace for arm
compile_def sumFrom for arm
compile_def poly for arm
compile_def dot for arm
compile_def has for arm
compile_def allBelow for arm
compile_def anyTrue for arm
compile_def search for arm
compile_def biggest for arm
compile_def sumAll for arm
compile_def cell for arm
compile_def deep for arm
compile_def ages for arm
compile_def Person.letters for arm
compile_def Bush.kid for arm
compile_def Bush.near for arm
compile_def byteAt for arm
compile_def byteOr for arm
compile_def bytes for arm
compile_def hash for arm
compile_def sameBytes for arm
compile_def letters for arm
compile_def length for arm
compile_def isEmpty for arm
compile_def firstByte for arm
compile_def often for arm
compile_def same for arm
compile_def differ for arm
compile_def known for arm
compile_def find for arm

end Tests.Rows
