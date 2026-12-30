import LeanLean.Machine.Layout

/-! # Layer 5: Lean's own layout

This is how Lean itself puts values in memory, as its file `lean.h` says it for the version in `lean-toolchain`, on a computer with 64 bits. With this layout our code and Lean's can hand
each other values without copying them.

A cell starts with eight boxes for Lean's own use. The last of those says which constructor it is. The others hold how many use the cell and how big it is, and another thread may change
them at any time, so `bytes` says nothing about them. After that come the links, in the order in which they were written down. Then comes every `USize`. After that come the other numbers, the big ones first, and those of the same
size in the order in which they were written down. A `Float` is one of those with 8 boxes.

An array starts with the same eight boxes. Then come its size, how many there's room for, and the links. A `ByteArray` has bytes there instead. A string has one number more in front of its bytes,
the number of its letters, and there's a 0 at its end, for functions written in C. `bytes` and `Stands` say nothing about how much room there is, because a function that only looks doesn't need it.

A word that ends in a 1 is a number and not an address: 2n + 1 stands for n.

Nobody can prove that this is what Lean does. The build compares it with what Lean's compiler says about its own types, and `lake exe native` looks at values that Lean's
runtime made. -/

namespace LeanLean.LeanLayout

/-- The bigger this is, the earlier a part comes. Links come first, and then every `USize`. -/
def rank : Kind → Nat
  | .linked => 10
  | .special .usize => 9
  | .special .float => 8
  | .inside s => s

/-- Does part `j` come before part `i`? -/
def before (ks : List Kind) (i j : Nat) : Bool :=
  let r (k : Nat) := (ks[k]?.map rank).getD 0
  r i < r j || (r i == r j && j < i)

/-- **Math:** Σ size(ksⱼ) over all j < |ks| with p(j)

**English:** how many boxes these parts take together. -/
def boxes (ks : List Kind) (p : Nat → Bool) : Nat := ((List.range ks.length).map fun j => if p j then (ks[j]?.map Kind.size).getD 0 else 0).sum

private theorem sum_le (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))
private theorem sum_more (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) {y : Nat} (hy : y ∈ l) (f0 : f y = 0) : (l.map f).sum + g y ≤ (l.map g).sum := by
  induction l with
  | nil => cases hy
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · have := sum_le l f g fun y hy => h y (.tail _ hy); omega
    · have := ih (fun y hy => h y (.tail _ hy)) hy; have := h x (.head _); omega

/-- If everything in `p` is in `q`, and part `y` is only in `q`, then `q` takes that much more. -/
theorem boxes_more {ks : List Kind} {p q : Nat → Bool} (h : ∀ j, p j = true → q j = true) {y : Nat} {k : Kind} (hy : ks[y]? = some k) (no : p y = false) (yes : q y = true) :
    boxes ks p + k.size ≤ boxes ks q := by
  have := sum_more (List.range ks.length) (fun j => if p j then (ks[j]?.map Kind.size).getD 0 else 0) (fun j => if q j then (ks[j]?.map Kind.size).getD 0 else 0)
    (fun x _ => by
      by_cases hp : p x = true
      · simp [hp, h x hp]
      · simp [hp]) (List.mem_range.2 (List.getElem?_eq_some_iff.1 hy).1) (by simp [no])
  simpa [boxes, yes, hy] using this

/-- **Math:** 8 + the sizes of all the parts that come before part i -/
def partAt (ks : List Kind) (i : Nat) : Nat := 8 + boxes ks (before ks i)

/-- **Math:** 8 + the sizes of all the parts -/
def size (ks : List Kind) : Nat := 8 + boxes ks fun _ => true

private theorem before_trans {ks : List Kind} {i j k : Nat} (h : before ks i j = true) (h' : before ks j k = true) : before ks i k = true := by
  simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *; omega
private theorem before_self (ks : List Kind) (i : Nat) : before ks i i = false := by simp [before]
private theorem either {ks : List Kind} {i j : Nat} (h : i ≠ j) : before ks i j = true ∨ before ks j i = true := by
  simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]; omega

end LeanLayout

open LeanLayout in
/-- **Lean's own layout.**

**Math:** tagAt = 7, partAt(ks, i) = 8 + the sizes of the parts that come before i, size(ks) = 8 + the sizes of all the parts, bare(i) = 2i + 1, and real = the even words. word(n) = 2n + 1 for a
`Nat` and for numbers of 1, 2 or 4 boxes. A number of 8 boxes gets a cell of its own. An `Int` from −2³¹ up to 2³¹ − 1 is in a word too: word(i mod 2³²).

**English:** `[]` is the word 1. `x :: xs` has 24 boxes: eight for Lean, then where `x` is, and then where `xs` is. If `x` is a `UInt64`, that's a cell too, with the number in its last eight boxes. If
it's a small `Nat`, it's in the link itself. An array says how many there are 8 boxes after its start, and its links begin after 24. -/
def leanLayout : Layout where
  size   := size
  tagAt  := 7
  partAt := partAt
  bare i := BitVec.ofNat 64 (2 * i + 1)
  alone s := if s = 8 then none else some { shift := 1, plus := 1 }
  nat    := { shift := 1, plus := 1 }
  intBits := 32
  real w := w.toNat % 2 = 0
  rows   := { sizeAt := 8, linksAt := 24, bytesAt := 24, lettersAt := 24, textAt := 32, ends := [0] }
  tag_inside ks := by simp only [size]; omega
  part_inside ks i k h := by
    have := boxes_more (ks := ks) (p := before ks i) (q := fun _ => true) (fun _ _ => rfl) h (before_self ks i) rfl
    simp only [size, partAt]; omega
  tag_apart ks i k _ := .inl (by simp only [partAt]; omega)
  parts_apart ks i j k l ne hi hj := by
    simp only [partAt]
    rcases either (ks := ks) ne with h | h
    · have := boxes_more (ks := ks) (p := before ks j) (q := before ks i) (fun x hx => before_trans h hx) hj (before_self ks j) h; omega
    · have := boxes_more (ks := ks) (p := before ks i) (q := before ks j) (fun x hx => before_trans h hx) hi (before_self ks i) h; omega
  bare_once i j hi hj h := by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  bare_unreal i hi := by simp only [BitVec.toNat_ofNat]; omega
  int_fits := by decide

instance : Inhabited Layout := ⟨leanLayout⟩

end LeanLean
