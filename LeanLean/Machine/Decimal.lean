import LeanLean.Machine.Buf

/-! # A number as text

Lean's `toString` makes a new string out of a number, and compiled functions can't do that yet. So here are two ordinary functions that do the same in memory that the program has already:
`lengthFrom` says how long the text is, and `putLine` writes it. The theorems at the end say that what comes out is Lean's own `toString`, byte for byte. -/

namespace LeanLean

/-- The bytes of a text, the way files and terminals have them. That's UTF-8, which is what Lean's strings are made of. -/
def asBytes (s : String) : List Byte := s.toByteArray.data.toList.map UInt8.toBitVec

/-- **Math:** soFar + |digits of n|

**English:** how many digits a number has, on top of what was counted before. The condition is only there so that the count always fits in a register. -/
def lengthFrom (n soFar : Nat) (_h : soFar + n ≤ 2 ^ 64) : Nat := if _ : n < 10 then soFar + 1 else lengthFrom (n / 10) (soFar + 1) (by omega)
termination_by n

/-- Write the last digit of `n` at place `i`, the one before it at `i - 1`, and so on. 48 is what the digit 0 is as text. -/
def putFrom (b : Buf) (n i : Nat) (h : i < b.size) : Buf :=
  let c := b.set i (48 + .ofNat (n % 10))
  if n < 10 then c else if _ : i = 0 then c else putFrom c (n / 10) (i - 1) (by simp only [c, Buf.size_set]; omega)
termination_by n

/-- Fill the block with the number `n` as text, and end the line. 10 is what the end of a line is as text. -/
def putLine (b : Buf) (n : Nat) (h : 1 < b.size) : Buf :=
  let size := b.size
  putFrom (b.set (size - 1) 10) n (size - 2) (by simp only [Buf.size_set, size]; omega)

/-! ## They do what `toString` does -/

/-- The digits of a number, as bytes of text. -/
def digitBytes (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map fun c => c.val.toUInt8Wrapping

private theorem digit_byte : ∀ d < 10, (Nat.digitChar d).val.toUInt8Wrapping = 48 + UInt8.ofNat d := by decide

theorem digits_small {n : Nat} (h : n < 10) : digitBytes n = [48 + .ofNat (n % 10)] := by
  rw [digitBytes, Nat.toDigits_of_lt_base h, List.map_singleton, digit_byte n h, Nat.mod_eq_of_lt h]
theorem digits_big {n : Nat} (h : ¬ n < 10) : digitBytes n = digitBytes (n / 10) ++ [48 + .ofNat (n % 10)] := by
  rw [digitBytes, Nat.toDigits_of_base_le (by decide) (by omega), List.map_append, List.map_singleton, digit_byte _ (Nat.mod_lt _ (by decide))]; rfl

private theorem length_from (n soFar : Nat) (h : soFar + n ≤ 2 ^ 64) : lengthFrom n soFar h = soFar + (digitBytes n).length := by
  fun_induction lengthFrom n soFar h with
  | case1 n soFar _ h => rw [digits_small h]; rfl
  | case2 n soFar _ h ih => rw [ih, digits_big h, List.length_append]; simp only [List.length_singleton]; omega

/-- What `putFrom` leaves behind: the digits in front, and the rest as it was. -/
private theorem put_from (b : Buf) (n i : Nat) (h : i < b.size) (long : i + 1 = (digitBytes n).length) :
    (putFrom b n i h).size = b.size ∧ (putFrom b n i h).address = b.address ∧ (putFrom b n i h).items.out.toList = digitBytes n ++ b.items.out.toList.drop (i + 1) := by
  have wrote (b : Buf) (n i : Nat) (h : i < b.size) : (b.set i (48 + .ofNat (n % 10))).items.out.toList = b.items.out.toList.set i (48 + .ofNat (n % 10)) :=
    (congrArg Vector.toList (Buf.items_set ..)).trans (Vector.toList_set ..)
  fun_induction putFrom b n i h with
  | case1 b n i h c small =>
    rw [digits_small small] at long ⊢
    obtain rfl : i = 0 := by simpa using long
    refine ⟨rfl, rfl, ?_⟩
    show (b.set 0 _ h).items.out.toList = _
    rw [wrote]
    cases e : b.items.out.toList with
    | nil => have := congrArg List.length e; simp at this; omega
    | cons x xs => rfl
  | case2 b n big h c =>
    rw [digits_big big] at long
    have : (digitBytes (n / 10)).length = 0 := by simpa using long.symm
    have := Nat.length_toDigits_pos (b := 10) (n := n / 10)
    simp [digitBytes] at *
  | case3 b n i h c big far ih =>
    rw [digits_big big] at long ⊢
    simp only [List.length_append, List.length_singleton] at long
    obtain ⟨size, address, items⟩ := ih (by omega)
    refine ⟨size, address, items.trans ?_⟩
    show _ ++ (b.set i _ h).items.out.toList.drop _ = _
    rw [wrote, show i - 1 + 1 = i by omega, List.append_assoc]
    congr 1
    have len : i < b.items.out.toList.length := by simpa using h
    rw [List.drop_set, List.drop_eq_getElem_cons len]; simp

/-- **Math:** text(n) = d₁ … dₖ, the decimal digits of n, with one byte for each

**English:** what `toString n` gives is just the digits of `n`.

**Goal:** an error message in Lean says which line it's about. The machine code for that number has to write the very same text as Lean's `toString`.

**Proof:** how Lean says what `toString` does with a number: it's a string with the digits as letters. And how it says what the bytes of a string are: one to four for each letter.
- `each`: in a text that's only digits, there's one byte for each. So go through them, one by one.
  Why: the bytes of the text are the byte of the first digit, and then the bytes of the rest. So it's true for any number of digits.
  - `cons`: a digit takes one byte.
    Why: the digits have the numbers from 48 to 57, and every letter up to number 127 takes one byte.
    Math: `c.val.toNat ≤ 57 → c.utf8Size = 1` is number(c) ≤ 57 ⇒ c has one byte
- `this`: the text of a number is only digits.
  Why: Lean's library has a proof that nothing but digits comes out.
- `part 1`: so those are the bytes of the text.
  Why: `toString` makes the text out of just these digits.
- `part 2`: and the text has as many letters as there are bytes.
  Why: both are the number of digits.

So our code can write a number into a block by dividing by 10 again and again, and putting one byte for each digit. What comes out is the text that Lean gives. -/
theorem bytes_number (n : Nat) : (toString n).toByteArray.data.toList = digitBytes n ∧ (toString n).length = (digitBytes n).length := by
  have each (cs : List Char) (small : ∀ c ∈ cs, c.isDigit) : cs.utf8Encode.data.toList = cs.map fun c => c.val.toUInt8 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have one : c.utf8Size = 1 := by
        have := small c (.head _)
        simp only [Char.isDigit, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at this
        have : c.val.toNat ≤ 57 := this.2
        simp only [Char.utf8Size, UInt32.le_iff_toNat_le]
        exact ite_eq_left (show c.val.toNat ≤ 127 by omega)
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton one, List.map_cons, ← ih fun c h => small c (.tail _ h)]
      rfl
  have := each _ fun c h => Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) h
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList, this]
  exact ⟨rfl, by simp [digitBytes]⟩

private theorem bytes_line (n : Nat) : asBytes (toString n ++ "\n") = (digitBytes n ++ [10]).map UInt8.toBitVec := by
  rw [asBytes, String.toByteArray_append, ByteArray.data_append, Array.toList_append, (bytes_number n).1]; rfl

/-- A number that fits in a register has 20 digits at most. -/
theorem digits_short {n : Nat} (h : n < 2 ^ 64) : (digitBytes n).length ≤ 20 := by
  have := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 20) (by decide) (by decide)).2 (by omega)
  simpa [digitBytes] using this

/-- **English:** count from 1 on, for the end of the line, and you get the length of the whole line. -/
theorem lengthFrom_one (n : Nat) (h : 1 + n ≤ 2 ^ 64) : lengthFrom n 1 h = (asBytes (toString n ++ "\n")).length := by
  rw [length_from, bytes_line]; simp; omega

/-- A number that fits in a register has 20 digits at most. -/
theorem line_short (n : Nat) (h : n < 2 ^ 64) : 1 < (asBytes (toString n ++ "\n")).length ∧ (asBytes (toString n ++ "\n")).length ≤ 21 := by
  have := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 20) (by decide) (by decide)).2 (by omega)
  have := Nat.length_toDigits_pos (b := 10) (n := n)
  rw [bytes_line]; simp [digitBytes]; omega

/-- **Math:** if |b| is the length of that text, then putLine(b, n) has the bytes of n's text and a new line in it, and is where b was.

**English:** the number as Lean's own `toString` writes it, and the end of the line. -/
theorem putLine_right (b : Buf) (n : Nat) (h : 1 < b.size) (long : b.size = (asBytes (toString n ++ "\n")).length) :
    (putLine b n h).size = b.size ∧ (putLine b n h).address = b.address ∧ (putLine b n h).items.out.toList.map UInt8.toBitVec = asBytes (toString n ++ "\n") := by
  rw [bytes_line] at long ⊢
  simp only [List.map_append, List.length_append, List.length_map, List.length_cons, List.length_nil] at long
  obtain ⟨size, address, items⟩ := put_from (b.set (b.size - 1) 10) n (b.size - 2) (by simp only [Buf.size_set]; omega) (by omega)
  refine ⟨size, address, congrArg (List.map UInt8.toBitVec) (items.trans ?_)⟩
  congr 1
  rw [show (b.set (b.size - 1) 10).items.out.toList = b.items.out.toList.set (b.size - 1) 10 from (congrArg Vector.toList (Buf.items_set ..)).trans (Vector.toList_set ..),
    show b.size - 2 + 1 = b.size - 1 by omega]
  have len : b.size - 1 < b.items.out.toList.length := by simp; omega
  rw [List.drop_set, List.drop_eq_getElem_cons len, show b.size - 1 + 1 = b.items.out.toList.length by simp; omega]
  simp

end LeanLean
