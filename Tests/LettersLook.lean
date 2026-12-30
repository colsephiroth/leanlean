import LeanLean.Lint.Named

/-! Functions that answer with a letter or a number, and only look at a string. `X86/LettersLook.lean` and `Arm/LettersLook.lean` compile them. -/

namespace Tests.FromLean

def capital (c : Char) : Char := c.toUpper
def plainLetter (c : Char) : Bool := c.isAlphanum
def between (c : Char) : Bool := c.isWhitespace
/-- How many bytes a letter takes in a string, one to four. -/
def bytesOf (c : Char) : Nat := c.utf8Size
/-- **Math:** the letter that's k places further in a … z, and after z comes a again -/
def further (c : Char) (k : UInt32) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNatAux ((c.toNat - 97 + (k % 26).toNat) % 26 + 97) (.inl (by omega)) else c
/-- Numbers of four bytes and of two. What doesn't fit falls out at the top. -/
def mix (x y : UInt32) : UInt32 := (x.wrappingAdd (y.wrappingMul 3) ^^^ (x <<< 5)).wrappingSub (y / (x ||| 1))
def turn (x k : UInt32) : UInt32 := x.wrappingShiftLeft k ||| x.wrappingShiftRight (.wrappingSub 32 k)
def small (x y : UInt16) : UInt16 := (x.wrappingMul y).wrappingSub (x &&& y)

end Tests.FromLean

namespace Tests.Rows

/-- The letter at this place, or a question mark behind the end. -/
def letterAt (s : @& String) (p : String.Pos.Raw) : Char := if h : p.atEnd s then '?' else p.get' s h
/-- Where the next letter starts. -/
def nextPlace (s : @& String) (p : String.Pos.Raw) : Nat := if h : p.atEnd s then s.utf8ByteSize else (p.next' s h).byteIdx
def startsWithA (s : @& String) : Bool := s.front? = some 'a'
/-- The number that the digits from here on make up, up to the first letter that isn't one. -/
def readNumber (s : @& String) (p : String.Pos.Raw) (v : UInt32) : UInt32 :=
  if h : p.atEnd s then v else if (p.get' s h).isDigit then readNumber s (p.next' s h) ((v.wrappingMul 10).wrappingAdd ((p.get' s h).val.wrappingSub 48)) else v
termination_by s.utf8ByteSize - p.byteIdx
decreasing_by
  have := (p.get s).utf8Size_pos
  have : p.byteIdx < s.utf8ByteSize := by simpa [String.Pos.Raw.atEnd, String.Pos.Raw.le_iff] using h
  simp only [String.Pos.Raw.next', String.Pos.Raw.byteIdx_add_char]; omega

end Tests.Rows
