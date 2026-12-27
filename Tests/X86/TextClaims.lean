import Tests.X86.Texts

/-! What the claims about functions that make strings look like, how much memory they need, and what `compile_def` says no to. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

theorem hello_compiled (name : String) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made name) :: others)) :
    Makes linux hello.code leanCounts desk (desk, w, P) (hello name) others P (hello.room name) 368 := hello.compiled name desk w others P h

/-- `s!"…"` is Lean's own, and this is what it means. -/
theorem hello_is (name : String) : hello name = "Hello, " ++ name ++ "!" := rfl

/-- One block for each literal, and one for each `++`. -/
theorem hello_room (name : String) : hello.room name = 40 + (textNeed 32 1 (7 + name.utf8ByteSize) + (40 + textNeed 32 1 ((String.append "Hello, " name).utf8ByteSize + 1))) := rfl

/-- A number with up to 18 digits always takes the same room. A longer one gets cut into pieces, and then it depends on how many there are. -/
theorem numberText_room (n : Nat) (small : n < 10 ^ 18) : numberText.room n = 64 := by
  have h : n < 1000000000000000000 := small
  simp [numberText.room, LeanLean.bigText.room, h]

/-! ## What it says no to -/

def withLetter (s : String) (c : Char) : String := s.push c
/--
error: So far I can only add a letter that's written in the program:
  s.push c
-/
#guard_msgs in
compile_def withLetter

def upper (s : String) : String := s.toUpper
/--
error: So far I can't call a function when the type of what it gets depends on another value:
  String.mapAux Char.toUpper s v✝
-/
#guard_msgs in
compile_def upper

def oneByte (b : ByteArray) : ByteArray := b.push 1
/--
error: So far I can't do this with a value of this type:
  ByteArray
-/
#guard_msgs in
compile_def oneByte

end Tests.Making
