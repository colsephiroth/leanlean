import Tests.X86.LifeStep
import Tests.X86.LifePicture

/-! How much new memory a step and a picture can take. The compiler says that for each function: that's `f.room`. Here it's the same for every board with 44 rows, whatever is on it. So a program that shows 840 of
them knows beforehand how much it needs. -/

namespace Life
open LeanLean

/-! ## A step -/

private theorem flipOnto_room (b new : Board) : Board.next.making_flipOnto.room b new = 24 * b.rows.length := by
  induction b generalizing new with
  | edge => rw [Board.next.making_flipOnto.room.does]; rfl
  | row cells below ih => rw [Board.next.making_flipOnto.room.does]; simp only [ih, Board.rows, List.length_cons]; omega

private theorem slide_room (b new : Board) : Board.next.making_slide.room b new ≤ 24 * b.rows.length := by
  induction b generalizing new with
  | edge => rw [Board.next.making_slide.room.does]; exact Nat.zero_le _
  | row x below ih =>
    rw [Board.next.making_slide.room.does]
    cases below with
    | edge => exact Nat.zero_le _
    | row y below => cases below with
      | edge => exact Nat.zero_le _
      | row z below => have := ih (.row (nextRow z y x) new); simp only [Board.rows, List.length_cons] at *; omega

/-- **Math:** room(next(b)) ≤ 72n + 96, for a board b with n rows -/
theorem next_room (b : Board) : Board.next.room b ≤ 72 * b.rows.length + 96 := by
  cases b with
  | edge => exact Nat.zero_le _
  | row x below =>
    have flipped (b new : Board) : (flipOnto b new).rows.length = b.rows.length + new.rows.length := by
      induction b generalizing new with
      | edge => simp [flipOnto, Board.rows]
      | row y b ih => rw [flipOnto, ih]; simp only [Board.rows, List.length_cons]; omega
    have (z : Board) (is : flipOnto (.row x below) .edge = z) :
        Board.next.making_flipOnto.room (.row x below) .edge + Board.casesOn (motive := fun z => flipOnto (.row x below) .edge = z → Nat) z (fun _ => 0) (fun y _ _ =>
          24 + (Board.next.making_flipOnto.room (.row x below) (.row y .edge) + (24 + Board.next.making_slide.room (.row x (flipOnto (.row x below) (.row y .edge))) .edge))) is ≤
        72 * (Board.row x below).rows.length + 96 := by
      cases z with
      | edge => simp only [flipOnto_room]; omega
      | row y _ =>
        have := slide_room (.row x (flipOnto (.row x below) (.row y .edge))) .edge
        simp only [flipOnto_room, Board.rows, List.length_cons, flipped, List.length_nil] at *; omega
    exact this _ rfl

/-! ## A picture -/

/-- A block that's a power of 2, and big enough. -/
private theorem need_le {n : Nat} (k : Nat) (k5 : 5 ≤ k) (h : 33 + n ≤ 2 ^ k) : textNeed 32 1 n ≤ 2 ^ k := by
  have small : (32 + (n + 1)).nextPowerOfTwo ≤ 2 ^ k := (Nat.nextPowerOfTwo_eq_iff.1 rfl).2.2 _ (by omega) ⟨k, rfl⟩
  have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) k5
  rw [textNeed, rowRoom]; omega

private theorem letterOf_room (x : UInt64) : letterOf.room x = 40 := by rw [letterOf.room]; (repeat' split) <;> rfl
private theorem letterOf_size (x : UInt64) : (letterOf x).utf8ByteSize ≤ 3 := by rw [letterOf]; (repeat' split) <;> decide

private theorem letters_size (n : Nat) (x : UInt64) : (letters n x).utf8ByteSize ≤ 3 * n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => have := ih (x >>> 1); have := letterOf_size x; rw [letters, String.utf8ByteSize_append]; omega

private theorem letters_room (n : Nat) (x : UInt64) (h : n ≤ 32) :
    letters.room n x ≤ 4904 ∧ (n ≤ 10 → letters.room n x ≤ 40 + 104 * n) ∧ (10 ≤ n → n ≤ 31 → letters.room n x + 600 ≤ 168 * n) := by
  induction n generalizing x with
  | zero => rw [letters.room.does]; exact ⟨show 40 ≤ 4904 by decide, fun _ => Nat.le_refl 40, fun h => absurd h (by decide)⟩
  | succ n ih =>
    have before := ih (x >>> 1) (by omega)
    have need (k : Nat) (k5 : 5 ≤ k) (h : 36 + 3 * n ≤ 2 ^ k) : textNeed 32 1 ((letterOf x).utf8ByteSize + (letters n (x >>> 1)).utf8ByteSize) ≤ 2 ^ k :=
      need_le k k5 (by have := letters_size n (x >>> 1); have := letterOf_size x; omega)
    have (h : n < 10) := need 6 (by decide) (by omega)
    have (h : n < 31) := need 7 (by decide) (by omega)
    have := need 8 (by decide) (by omega)
    rw [letters.room.does, dite_eq_right (Nat.succ_ne_zero n)]
    simp only [Nat.add_sub_cancel, letterOf_room, show n < 2 ^ 63 by omega, ↓reduceDIte]
    omega

private theorem lineOf_size (top bottom : UInt64) : (lineOf top bottom).utf8ByteSize ≤ 196 := by
  have := letters_size 32 (top <<< 32 >>> 32 ||| bottom <<< 32); have := letters_size 32 (top >>> 32 ||| bottom >>> 32 <<< 32)
  rw [lineOf]; simp only [String.utf8ByteSize_append, show "\x1b[K\n".utf8ByteSize = 4 by decide]; omega

private theorem lineOf_room (top bottom : UInt64) : lineOf.room top bottom ≤ 10360 := by
  have h₁ := letters_size 32 (top <<< 32 >>> 32 ||| bottom <<< 32)
  have h₂ := letters_size 32 (top >>> 32 ||| bottom >>> 32 <<< 32)
  have r₁ := letters_room 32 (top <<< 32 >>> 32 ||| bottom <<< 32) (by decide)
  have r₂ := letters_room 32 (top >>> 32 ||| bottom >>> 32 <<< 32) (by decide)
  have n₁ := need_le (n := (letters 32 (top <<< 32 >>> 32 ||| bottom <<< 32)).utf8ByteSize + (letters 32 (top >>> 32 ||| bottom >>> 32 <<< 32)).utf8ByteSize) 8 (by decide) (by omega)
  have n₂ := need_le (n := ((letters 32 (top <<< 32 >>> 32 ||| bottom <<< 32)).append (letters 32 (top >>> 32 ||| bottom >>> 32 <<< 32))).utf8ByteSize + "\x1b[K\n".utf8ByteSize) 8 (by decide) (by
    have := String.utf8ByteSize_append (s := letters 32 (top <<< 32 >>> 32 ||| bottom <<< 32)) (t := letters 32 (top >>> 32 ||| bottom >>> 32 <<< 32))
    change (String.append _ _).utf8ByteSize = _ at this
    rw [this, show "\x1b[K\n".utf8ByteSize = 4 by decide]; omega)
  rw [lineOf.room]; omega

/-- How big a block is for a text of up to `n` bytes. -/
private def block (n : Nat) : Nat := if n ≤ 223 then 256 else if n ≤ 479 then 512 else if n ≤ 991 then 1024 else if n ≤ 2015 then 2048 else if n ≤ 4063 then 4096 else 8192

private theorem need_block {n m : Nat} (h : n ≤ m) (small : m ≤ 8159) : textNeed 32 1 n ≤ block m := by
  rw [block]
  repeat' split
  · exact need_le 8 (by decide) (by omega)
  · exact need_le 9 (by decide) (by omega)
  · exact need_le 10 (by decide) (by omega)
  · exact need_le 11 (by decide) (by omega)
  · exact need_le 12 (by decide) (by omega)
  · exact need_le 13 (by decide) (by omega)

/-- For `k` lines under each other, if there are `n` bytes already. -/
private def most : (k n : Nat) → Nat
  | 0, _ => 0
  | k + 1, n => 10360 + block (n + 196) + most k (n + 196)

private theorem lines_room (k n : Nat) (b : Board) (s : String) (rows : b.rows.length = 2 * k) (size : s.utf8ByteSize ≤ n) (small : n + 196 * k ≤ 8159) :
    lines.room b s ≤ most k n ∧ (lines b s).utf8ByteSize ≤ n + 196 * k := by
  induction k generalizing n b s with
  | zero => cases b with
    | edge => rw [lines.room.does, lines]; exact ⟨Nat.le_refl _, size⟩
    | row => simp [Board.rows] at rows
  | succ k ih => cases b with
    | edge => simp [Board.rows] at rows
    | row x below => cases below with
      | edge => simp [Board.rows] at rows; omega
      | row y below =>
        have l := lineOf_size x y
        have size' : (s ++ lineOf x y).utf8ByteSize ≤ n + 196 := by rw [String.utf8ByteSize_append]; omega
        have h := ih (n + 196) below (s ++ lineOf x y) (by simp only [Board.rows, List.length_cons] at rows; omega) size' (by omega)
        have r := lineOf_room x y
        have b := need_block (n := s.utf8ByteSize + (lineOf x y).utf8ByteSize) (m := n + 196) (by omega) (by omega)
        rw [lines.room.does, lines, most]
        have h1 := h.1
        change lines.room below (s.append (lineOf x y)) ≤ _ at h1
        refine ⟨?_, by omega⟩
        change lineOf.room x y + (textNeed 32 1 (s.utf8ByteSize + (lineOf x y).utf8ByteSize) + lines.room below (s.append (lineOf x y))) ≤ _
        omega

/-- **Math:** room(show(b)) ≤ 307616, for a board b with 44 rows

**English:** a picture is a string of at most 4318 bytes. But it's put together piece by piece, and here each piece counts as if nobody ever used its memory again. -/
theorem show_room (b : Board) (rows : b.rows.length = 44) : Board.show.room b ≤ 307616 := by
  have h := lines_room 22 3 b "\x1b[H" rows (by decide) (by decide)
  have n := need_block (n := (lines b "\x1b[H").utf8ByteSize + "\x1b[J".utf8ByteSize) (m := 4318) (by rw [show "\x1b[J".utf8ByteSize = 3 by decide]; omega) (by decide)
  rw [Board.show.room]
  rw [show most 22 3 = 299344 by decide] at h
  rw [show block 4318 = 8192 by decide] at n
  omega

/-- And for the smallest board. -/
theorem show_room_small (b : Board) (rows : b.rows.length = 2) : Board.show.room b ≤ 10952 := by
  have h := lines_room 1 3 b "\x1b[H" rows (by decide) (by decide)
  have n := need_block (n := (lines b "\x1b[H").utf8ByteSize + "\x1b[J".utf8ByteSize) (m := 202) (by rw [show "\x1b[J".utf8ByteSize = 3 by decide]; omega) (by decide)
  rw [Board.show.room]
  rw [show most 1 3 = 10616 by decide] at h
  rw [show block 202 = 256 by decide] at n
  omega

private theorem blank_room (n : Nat) (b : Board) (h : n ≤ 1000) : gun.making_blank.room n b = 24 * n := by
  induction n with
  | zero => rw [gun.making_blank.room.does]; rfl
  | succ n ih => rw [gun.making_blank.room.does, dite_eq_right (Nat.succ_ne_zero n)]; simp only [Nat.add_sub_cancel, show n < 2 ^ 63 by omega, ↓reduceDIte, ih (by omega)]; omega

theorem gun_room : gun.room = 1056 := by rw [gun.room, blank_room _ _ (by decide), blank_room _ _ (by decide)]

end Life
