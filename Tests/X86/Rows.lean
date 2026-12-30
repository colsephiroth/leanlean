import Tests.Rows
import LeanLean.Programs.Rows

/-! The functions from `Tests/Rows.lean`, as machine code. Each claim is about any array, bytes or string, wherever that is in memory, as long as it is there in Lean's own layout. -/

namespace Tests.Rows
open LeanLean Compile LeanLean.X86

compile_def first
compile_def last
compile_def get
compile_def maybe
compile_def getD
compile_def lastOr
compile_def size
compile_def none?
compile_def noItems
compile_def firstOr
compile_def sum
compile_def sumByPlace
compile_def sumFrom
compile_def poly
compile_def dot
compile_def has
compile_def allBelow
compile_def anyTrue
compile_def search
compile_def biggest
compile_def sumAll
compile_def cell
compile_def deep
compile_def ages
compile_def Person.letters
compile_def Bush.kid
compile_def Bush.near
compile_def byteAt
compile_def byteOr
compile_def bytes
compile_def hash
compile_def sameBytes
compile_def letters
compile_def length
compile_def isEmpty
compile_def firstByte
compile_def often
compile_def same
compile_def differ
compile_def known
compile_def find

/-! This is what the claims look like. The arrays and strings can be anywhere, and nothing says how long they are. -/

theorem sum_compiled (xs : Array UInt64) (xs_at : At leanLayout xs) : Returns linux sum.code xs_at (sum xs) 48 := sum.compiled xs xs_at
example (xs : Array UInt64) (h : 0 < xs.size) (xs_at : At leanLayout xs) : Returns linux first.code xs_at xs[0] := first.compiled xs h xs_at
example (s t : String) (s_at : At leanLayout s) (t_at : At leanLayout t) : Returns linux same.code (s_at, t_at) (s == t) 96 := same.compiled s t s_at t_at

end Tests.Rows
