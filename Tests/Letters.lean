import LeanLean.Runtime.Core.Letters

/-! Functions that work with the letters of a string. `Tests/X86/Letters.lean` and `Tests/Arm/Letters.lean` compile them. -/

namespace Tests.Making

/-- Behind a letter there's less left, because each one takes at least one byte. -/
theorem less_left (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : s.utf8ByteSize - (p.next' s h).byteIdx < s.utf8ByteSize - p.byteIdx := by
  have := (p.get s).utf8Size_pos
  have : p.byteIdx < s.utf8ByteSize := by simpa [String.Pos.Raw.atEnd, String.Pos.Raw.le_iff] using h
  simp only [String.Pos.Raw.next', String.Pos.Raw.byteIdx_add_char]; omega

/-- **Math:** [c₁, …, cₙ] for the string c₁ … cₙ

**English:** all the letters behind this place, one after the other. Each one takes one byte to four. -/
def lettersFrom (s : String) (p : String.Pos.Raw) : List Char := if h : p.atEnd s then [] else p.get' s h :: lettersFrom s (p.next' s h)
termination_by s.utf8ByteSize - p.byteIdx
decreasing_by exact less_left s p h
/-- The other way around. If nobody else has `s`, the letters go in the same block. -/
def putLetters (cs : List Char) (s : String) : String := match cs with
  | [] => s
  | c :: cs => putLetters cs (s.push c)
/-- All of them as a string. -/
def asText (cs : List Char) : String := String.ofList cs
/-- How many bytes each letter takes in a string: one to four. -/
def widths (cs : List Char) : List Nat := match cs with
  | [] => []
  | c :: cs => c.utf8Size :: widths cs
/-- **Math:** out · upper(c₁) … upper(cₙ) -/
def louder (cs : List Char) (out : String) : String := match cs with
  | [] => out
  | c :: cs => louder cs (out.push c.toUpper)
/-- The numbers of the letters, and the letters for some numbers. For a number without a letter there's a question mark. -/
def codes (cs : List Char) : List Nat := cs.map fun c => c.toNat
def fromCodes (ns : List Nat) : List Char := ns.map fun n => if h : n.isValidChar then Char.ofNatAux n h else '?'
/-- **Math:** [c : c ∈ cs, c is a digit] -/
def digitsIn (cs : List Char) : List Char := cs.filter fun c => c.isDigit
/-- A letter as a string, between two other ones. -/
def quoted (c : Char) : String := "'" ++ c.toString ++ "'"
/-- The first letter of each, for the ones that have one. -/
def firsts (ss : List String) : List Char := match ss with
  | [] => []
  | s :: ss => match s.front? with
    | none => firsts ss
    | some c => c :: firsts ss
/-- The letter at any place, if there is one. In the middle of a letter, or behind the end, there's none. -/
def letterThere (s : String) (n : Nat) : Option Char := String.Pos.Raw.get? s ⟨n⟩
set_option linter.panic false in
/-- The same, but if there's none it's an 'A'. The place can be any number, also one that doesn't fit in a register. -/
def letterOrA (s : String) (n : Nat) : Option Char := some (String.Pos.Raw.get s ⟨n⟩)
/-- Where the next letter starts. Behind the end, and in the middle of a letter, that's one further. -/
def placeAfter (s : String) (n : Nat) : List Nat := [(String.Pos.Raw.next s ⟨n⟩).byteIdx]

/-- One more for each number, and after the largest one with four bytes comes 0. -/
def oneUp (xs : List UInt32) : List UInt32 := xs.map (·.wrappingAdd 1)
def smallOnes (xs : List UInt16) (k : UInt16) : List UInt16 := xs.filter (· < k)

/-- A `match` on letters or strings is one question after the other. -/
def signsIn (cs : List Char) : List UInt8 := cs.map fun c => match c with | '+' => 1 | '-' => 2 | '∀' => 3 | _ => 0
def startsWith (cs : List Char) : Option Nat := match cs with
  | '0' :: 'x' :: _ => some 16
  | '0' :: _ => some 8
  | _ => none
def monthOf (s : String) : Option Nat := match s with
  | "jan" => some 1
  | "feb" => some 2
  | "märz" => some 3
  | _ => none

structure Id where
  number : Nat
  deriving DecidableEq
/-- Two structures with only one thing in them are the same if that's the same. -/
def otherIds (ids : List Id) (i : Id) : List Id := ids.filter fun j => j ≠ i

end Tests.Making
