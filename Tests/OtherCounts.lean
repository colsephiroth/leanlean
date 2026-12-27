import Tests.Making
import Tests.Texts
import LeanLean.Making

/-! Another made-up layout, to see that no habit of Lean's own got into the parts that make values and clean up. `Tests/Layouts.lean` does that for looking at them.

Here a word stands for a number if it ends in 101, so n is 8n + 5, and the first word of a cell has everything in another place: which constructor it is comes first, and the count right after that, with only 16 bits. After 200
holders nobody counts any more, and the cell stays for good. -/

namespace Tests
open LeanLean Compile

/-- **Math:** word(n) = 8n + 5, bare(i) = 8i + 5, real = the multiples of 8, tagAt = 0, and everything else is as in leanLayout

**English:** the parts are where Lean has them. Which constructor a cell is for is in its first box, and not in its eighth. -/
def other : Layout where
  size   := leanLayout.size
  tagAt  := 0
  partAt := leanLayout.partAt
  bare i := BitVec.ofNat 64 (8 * i + 5)
  alone s := if s = 8 then none else some { shift := 3, plus := 5 }
  nat    := { shift := 3, plus := 5 }
  intBits := 20
  real w := w.toNat % 8 = 0
  rows   := { sizeAt := 16, linksAt := 32, bytesAt := 33, lettersAt := 8, textAt := 32, ends := [1, 2] }
  tag_inside ks := by have := leanLayout.tag_inside ks; omega
  part_inside := leanLayout.part_inside
  tag_apart ks i k _ := .inl (by simp only [leanLayout, LeanLayout.partAt]; omega)
  parts_apart := leanLayout.parts_apart
  bare_once i j hi hj h := by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  bare_unreal i hi := by simp only [BitVec.toNat_ofNat]; omega
  int_fits := by decide

/-- **Math:** of the 64 bits of a cell's first word, 0 to 7 say the constructor, 8 to 23 the count, 24 to 39 the size and 40 to 47 the number of links, most = 200, and mask = 7

**English:** the same four numbers as in Lean, all in other places. -/
def otherCounts : Counts other where
  headAt := 0
  tag    := { shift := 0, width := 8 }
  count  := { shift := 8, width := 16 }
  size   := { shift := 24, width := 16 }
  links  := { shift := 40, width := 8 }
  most   := 200
  mask   := 7
  linkAt := 8
  tagBox := 0
  most_pos  := by decide
  most_fits := by decide
  links_fit := by decide
  mask_some := by decide
  apart := by simp only [Bits.Apart]; omega
  tag_box := ⟨by decide, rfl, rfl, rfl⟩
  head_inside := leanCounts.head_inside
  head_apart := leanCounts.head_apart
  link_at := leanCounts.link_at
  real_iff w := by
    show w.toNat % 8 = 0 ↔ _
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    show _ ↔ w.toNat &&& (2 ^ 3 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
  real_even _ h := h
  alone_unreal s i n h small := by
    simp only [other] at h ⊢; split at h
    · cases h
    · cases h; simp only [InWord.of] at *; rw [BitVec.toNat_ofNat]; omega
  nat_unreal n small := by simp only [other, InWord.of] at *; rw [BitVec.toNat_ofNat]; omega
  roomAt := 24
  arrayTag := 250
  bytesTag := 251
  textTag := 252
  bytesMark := 0
  row_tags := by decide
  row_apart := by decide
  row_first := by decide
  row_letters := by decide
  row_small := by decide
  bigTag := 253
  bigRoom := { shift := 24, width := 32 }
  bigSize := { shift := 0, width := 24 }
  bigAt := 40
  bigMost := 2 ^ 20
  big_tags := by decide
  big_first := by decide
  big_apart := by simp only [Bits.Apart]; omega
  big_fits := by decide

open Command in
def forOther : List Backend := [{ x86 with names := `other, layout := other, layoutName := ``other }, { arm with names := `otherArm, layout := other, layoutName := ``other }]

fill_in_pool otherCounts
open Command in
run_cmd Lean.Elab.Command.liftTermElabM do for b in forOther do compilePool b ``otherCounts

open Command in
/-- `compile_def` for both kinds of computer, with the other layout. -/
elab "compile_other " fs:ident+ : command => Lean.Elab.Command.liftTermElabM do
  for f in fs do for b in forOther do compileMaking b f ``otherCounts

namespace Making
compile_other halve add flips insert toList firstTwice
-- Here two bytes come at the end of a string, so nothing may count on Lean's one 0.
compile_other hello answer sameOr
-- An `Int` in a word has 20 bits there.
compile_other Place.turn signs

example (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine otherCounts desk P.bytes.out (.value w (made xs) :: others)) (stack : 48 * xs.length + 240 < 2 ^ 31) :
    Makes X86.linux halve.other.code otherCounts desk (desk, w, P) (halve xs) others P (halve.other.room xs) (48 * xs.length + 240) := halve.other.compiled xs desk w others P h stack

example (name : String) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine otherCounts desk P.bytes.out (.value w (made name) :: others)) :
    ∃ stack, Makes X86.linux hello.other.code otherCounts desk (desk, w, P) (hello name) others P (hello.other.room name) stack := ⟨_, hello.other.compiled name desk w others P h⟩
end Making
end Tests
