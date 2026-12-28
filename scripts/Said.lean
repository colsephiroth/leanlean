/-! What a program says, as a value. A program in the corpus gets this in the place of `IO`. It can put text behind the text that it has said so far, and it can stop with an error, and that's all. -/

/-- Like `IO`, for a program that only prints. The state is all the text so far. -/
abbrev Said (α : Type) := EStateM IO.Error String α

namespace Said

@[inline] def print {α : Type} [ToString α] (x : α) : Said Unit := modify (· ++ toString x)
@[inline] def println {α : Type} [ToString α] (x : α) : Said Unit := modify fun s => (s ++ toString x).push '\n'

/-- What the program leaves behind: 0 if everything was fine. -/
class Leaves (α : Type) where
  code : α → UInt32
instance : Leaves Unit := ⟨fun _ => 0⟩
instance : Leaves PUnit := ⟨fun _ => 0⟩
instance : Leaves UInt32 := ⟨id⟩

/-- Everything that the program says, and in the last line what it leaves behind. -/
@[inline] def all {α : Type} [Leaves α] (main : Said α) : String :=
  match main "" with
  | .ok a s => s ++ "= " ++ toString (Leaves.code a).toNat
  | .error _ s => s ++ "= 1"

end Said
