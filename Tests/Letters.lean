import LeanLean.Letters

/-! Functions that work with the letters of a string. `Tests/X86/Letters.lean` and `Tests/Arm/Letters.lean` compile them. -/

namespace Tests.Making

/-- **Math:** [c₁, …, cₙ] for the string c₁ … cₙ

**English:** all the letters behind this place, one after the other. Each one takes one byte to four. -/
def lettersFrom (s : String) (p : String.Pos.Raw) : List Char := if h : p.atEnd s then [] else p.get' s h :: lettersFrom s (p.next' s h)
termination_by s.utf8ByteSize - p.byteIdx
decreasing_by
  have := (p.get s).utf8Size_pos
  have : p.byteIdx < s.utf8ByteSize := by simpa [String.Pos.Raw.atEnd, String.Pos.Raw.le_iff] using h
  simp only [String.Pos.Raw.next', String.Pos.Raw.byteIdx_add_char]; omega
/-- The other way around. If nobody else has `s`, the letters go in the same block. -/
def putLetters (cs : List Char) (s : String) : String := match cs with
  | [] => s
  | c :: cs => putLetters cs (s.push c)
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

structure Id where
  number : Nat
  deriving DecidableEq
/-- Two structures with only one thing in them are the same if that's the same. -/
def otherIds (ids : List Id) (i : Id) : List Id := ids.filter fun j => j ≠ i

end Tests.Making
