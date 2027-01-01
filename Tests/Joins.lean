import LeanLean

/-! Strings joined from pieces, changed letter by letter and read from the end, and loops up to a number that's worked out from an array's size. `Tests/X86/Joins.lean` and `Tests/Arm/Joins.lean` compile them. -/

namespace Tests.Making

/-- **Math:** "0 1 2 … n" -/
def countedUp (n : Nat) : String := Std.Iter.intercalateString " " ((0...=n).iter.map (String.toSlice ∘ Nat.repr))
/-- What's between spaces and commas, without the empty pieces. -/
def wordsIn (s : String) : Array String := s.split (fun c => c = ',' ∨ c = ' ') |>.filter (!·.isEmpty) |>.toStringArray
/-- Each letter goes through a function. An `é` takes more bytes than an `e`, so the others move. **Math:** f(s₁) · f(s₂) · … -/
def accented (s : String) : String := s.map fun c => if c = 'e' then 'é' else c
/-- **Math:** [w | w ∈ words; start · t = w for some t] -/
def thatStartWith (words : List String) (start : String) : List String := words.filter (·.startsWith start)
/-- **Math:** sₙ · … · s₂ · s₁ -/
def turnedAround (s : String) : String := s.revChars.fold (init := "") String.push
-- `i` is less than half the size, so the place from the other end is never below 0, and nothing gets cut off.
set_option linter.panic false in
/-- Is it the same from both ends? `i` is below half the size, and that's the proof that there's something at both places. **Math:** xsᵢ = xsₙ₋₁₋ᵢ for all i < n / 2, where n is the size -/
def sameBothWays (xs : Array Nat) : Bool := Id.run do
  for h : i in *...(xs.size / 2) do
    if xs[i] ≠ xs[xs.size - 1 - i] then return false
  return true
-- The same here, and it's the same reason.
set_option linter.panic false in
/-- The places where it's the same from both ends, the last one first. **Math:** [i | i < n / 2; xsᵢ = xsₙ₋₁₋ᵢ] -/
def placesAlike (xs : Array Nat) : List Nat := Id.run do
  let mut out := []
  for h : i in *...(xs.size / 2) do
    if xs[i] = xs[xs.size - 1 - i] then out := i :: out
  return out

end Tests.Making
