import LeanLean.Compiler.Making

/-! Another made-up layout, to see that no habit of Lean's own got into the parts that make values and clean up. `Tests/Layouts.lean` does that for looking at them.

Here a word stands for a number if it ends in 101, so n is 8n + 5, and the first word of a cell has everything in another place: which constructor it is comes first, and the count right after that, with only 16 bits. After 200
holders nobody counts any more, and the cell stays for good.

The functions are in `X86/OtherCounts.lean` and `Arm/OtherCounts.lean`. Each chip has a file of its own, because the proofs for a pool take a few gigabytes while they're made. -/

namespace Tests
open LeanLean Compile

/-- **Math:** word(n) = 8n + 5, bare(i) = 8i + 5, real = the multiples of 8, tagAt = 0, size(ks) and partAt(ks, i) are 8 more than in leanLayout, and everything else is as it is there

**English:** which constructor a cell is for is in its first box, and not in its eighth. Every cell has 8 boxes in it that nobody uses, so all parts come later, and no cell is as big as Lean's. -/
def other : Layout where
  size ks := leanLayout.size ks + 8
  tagAt  := 0
  partAt ks i := leanLayout.partAt ks i + 8
  bare i := BitVec.ofNat 64 (8 * i + 5)
  alone s := if s = 8 then none else some { shift := 3, plus := 5 }
  nat    := { shift := 3, plus := 5 }
  intBits := 20
  real w := w.toNat % 8 = 0
  rows   := { sizeAt := 16, linksAt := 32, bytesAt := 33, lettersAt := 8, textAt := 32, ends := [1, 2] }
  tag_inside ks := by have := leanLayout.tag_inside ks; omega
  part_inside ks i k h := by have := leanLayout.part_inside ks i k h; omega
  tag_apart ks i k _ := .inl (by simp only [leanLayout, LeanLayout.partAt]; omega)
  parts_apart ks i j k l a b c := by have := leanLayout.parts_apart ks i j k l a b c; omega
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
  linkAt := 16
  tagBox := 0
  most_pos  := by decide
  most_fits := by decide
  links_fit := by decide
  mask_some := by decide
  apart := by simp only [Bits.Apart]; omega
  tag_box := ⟨by decide, rfl, rfl, rfl⟩
  head_inside ks := by simp only [other, leanLayout, LeanLayout.size]; omega
  head_apart ks i k _ := .inl (by simp only [other, leanLayout, LeanLayout.partAt]; omega)
  link_at ks i s h := by have := leanCounts.link_at ks i s h; simp only [other, leanCounts] at *; omega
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
  int_short := by decide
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
  refTag := 249
  bigRoom := { shift := 24, width := 32 }
  bigSize := { shift := 0, width := 24 }
  bigSign := { shift := 60, width := 1 }
  bigAt := 40
  bigMost := 2 ^ 20
  big_tags := by decide
  ref_tag := by decide
  big_first := by decide
  big_apart := by simp only [Bits.Apart]; omega
  big_sign := ⟨rfl, by simp only [Bits.Apart]; omega, by simp only [Bits.Apart]; omega⟩
  big_fits := by decide

fill_in_pool otherCounts

open Command in
/-- This layout for one of the two kinds of computer. -/
def withOther (b : Backend) (name : Lean.Name) : Backend := { b with names := name, layout := other, layoutName := ``other }

open Command in
/-- `compile_def` for x86-64, with the other layout. -/
elab "compile_other " fs:ident+ : command => Lean.Elab.Command.liftTermElabM do for f in fs do compileMaking (withOther x86 `other) f ``otherCounts

open Command in
/-- `compile_def … for arm`, with the other layout. -/
elab "compile_other_arm " fs:ident+ : command => Lean.Elab.Command.liftTermElabM do for f in fs do compileMaking (withOther arm `otherArm) f ``otherCounts

end Tests
