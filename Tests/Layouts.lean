import Tests.Values
import Tests.Rows
import LeanLean.Compiler.Compile

/-! A tiny made-up layout, to see that no habit of Lean's own got into the parts that should work for any layout.

It's different wherever a layout can be: the box that says which constructor it is comes first, the parts follow right after that in the order in which they were written down, with no gaps, so
an address can be odd. Every number sits in the link itself, and a constructor without parts is just its number. -/

namespace Tests
open LeanLean Compile

/-- **Math:** 1 + the sizes of the parts before part i -/
def tinyAt (ks : List Kind) (i : Nat) : Nat := 1 + ((ks.takeAtMost i).map Kind.size).sum

theorem tinyAt_next (ks : List Kind) {i : Nat} {k : Kind} (h : ks[i]? = some k) : tinyAt ks (i + 1) = tinyAt ks i + k.size := by
  simp only [tinyAt, List.takeAtMost_eq, List.take_add_one, h, Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]; omega

theorem tinyAt_later (ks : List Kind) (i : Nat) : ∀ n, tinyAt ks i ≤ tinyAt ks (i + n)
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (tinyAt_later ks i n) <| by
    cases h : ks[i + n]? with
    | some k => rw [← Nat.add_assoc, tinyAt_next ks h]; omega
    | none =>
      have := List.getElem?_eq_none_iff.1 h
      simp only [tinyAt, List.takeAtMost_eq, List.take_of_length_le this, List.take_of_length_le (show ks.length ≤ i + (n + 1) by omega)]; omega

theorem tinyAt_all (ks : List Kind) {i : Nat} (h : i ≤ ks.length) : tinyAt ks i ≤ tinyAt ks ks.length := by
  have := tinyAt_later ks i (ks.length - i); rwa [Nat.add_sub_cancel' h] at this

/-- **Math:** tagAt = 0, partAt(ks, i) = 1 + the sizes of the parts before part i, size(ks) = 1 + the sizes of all the parts, bare(i) = i, word(n) = n, and real = {w : w ≥ 256}

**English:** `[]` is the word 0. `x :: xs` has 17 boxes: a 1, then eight for `x`, and then eight for `xs`. If `x` is a `UInt64`, those first eight are the number. -/
def tiny : Layout where
  size ks := tinyAt ks ks.length
  tagAt   := 0
  partAt  := tinyAt
  bare i  := BitVec.ofNat 64 i
  alone _ := some { shift := 0, plus := 0 }
  nat     := { shift := 0, plus := 0 }
  intBits := 48
  real w  := 256 ≤ w.toNat
  rows    := { sizeAt := 3, linksAt := 11, bytesAt := 12, lettersAt := 19, textAt := 27, ends := [] }
  tag_inside ks := by simp only [tinyAt]; omega
  part_inside ks i k h := by
    rw [← tinyAt_next ks h]; exact tinyAt_all ks (List.getElem?_eq_some_iff.1 h).1
  tag_apart ks i k _ := .inl (by simp only [tinyAt]; omega)
  parts_apart ks i j k l ne hi hj := by
    rw [← tinyAt_next ks hi, ← tinyAt_next ks hj]
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · have := tinyAt_later ks (i + 1) (j - (i + 1)); rw [Nat.add_sub_cancel' h] at this; exact .inl this
    · have := tinyAt_later ks (j + 1) (i - (j + 1)); rw [Nat.add_sub_cancel' h] at this; exact .inr this
  bare_once i j hi hj h := by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  bare_unreal i hi := by simp only [BitVec.toNat_ofNat]; omega
  int_fits := by decide

/-! ## The same functions, with this layout

Only the layout is another one. The claims say so: they're about `At tiny xs`. -/

open Command in
/-- `compile_def` for both kinds of computer, with the tiny layout. -/
elab "compile_tiny " fs:ident+ : command => Lean.Elab.Command.liftTermElabM do
  for f in fs do
    compile { x86 with names := `tiny, layout := tiny, layoutName := ``tiny } f
    compile { arm with names := `tinyArm, layout := tiny, layoutName := ``tiny } f

namespace Values
compile_tiny total addUp count member nth everyOther longer.sameLength longer bytes allTrue
  biggest second first both withEmpty often times pairs fill orElse
  isThere Color.next Color.isLast Point.sum Point.pick Pixel.sum Pixel.pick Shape.area Shape.isRed Tree.sum Tree.has Term.eval
  Meters.add far Path.length Even.sum Rose.child

example (xs : List UInt64) (xs_at : At tiny xs) (room : 48 * xs.length < 2 ^ 31) : Returns X86.linux total.tiny.code xs_at (total xs) (48 * xs.length) := total.tiny.compiled xs xs_at room
example (t : Tree UInt64) (y : UInt64) (t_at : At tiny t) : Returns Arm.bare Tree.has.tinyArm.code (t_at, y) (t.has y) := Tree.has.tinyArm.compiled t y t_at

end Values

/-! Arrays, bytes and strings. In this layout nothing stands at the end of a string, and all the places are odd. -/

compile_tiny equalTextFrom equalText equalBytesFrom equalBytes

namespace Rows
compile_tiny first last get maybe getD lastOr size none? sum sumByPlace sumFrom poly dot has allBelow anyTrue search biggest sumAll cell deep ages Person.letters Bush.kid Bush.near byteAt byteOr bytes hash sameBytes letters length isEmpty firstByte often same differ known find

example (xs : Array UInt64) (xs_at : At tiny xs) : Returns X86.linux sum.tiny.code xs_at (sum xs) 48 := sum.tiny.compiled xs xs_at
example (s t : String) (s_at : At tiny s) (t_at : At tiny t) : Returns Arm.bare same.tinyArm.code (s_at, t_at) (same s t) 96 := same.tinyArm.compiled s t s_at t_at

end Rows

end Tests
