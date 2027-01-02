import LeanLean.Runtime.Alloc.RowOps

/-! # Layer 5: what the compiler knows about arrays

What a function like `xs.push x` makes, said in terms of links in a block. The compiler uses these facts, one for each step. -/

namespace LeanLean

/-! ## The steps, without a proof in them

`xs[i]` and `xs.set i x` have a proof in them that `i` is in range. While the compiler works out `i`, that proof is in the way: it's about `i`, and not about the register that has `i` in it. So the compiler notes what
the proof says, and goes on with one of these. They're the same as what's in the program, and each of them says so. Nobody can use one outside of its range: the step that it stands for asks for the proof again. -/

/-- `xs[i]`. -/
noncomputable def itemIn {α : Type} (some_ : Nonempty α) (xs : Array α) (i : Nat) : α := if h : i < xs.size then xs[i] else Classical.choice some_
/-- `xs.set i x`. -/
def putAt {α : Type} (xs : Array α) (i : Nat) (x : α) : Array α := xs.setIfInBounds i x
/-- `xs.swap i j`. -/
def swapAt {α : Type} (xs : Array α) (i j : Nat) : Array α := xs.swapIfInBounds i j

section
variable {α : Type} {xs : Array α} {i j : Nat}

theorem itemIn_eq (h : i < xs.size) : xs[i] = itemIn ⟨xs[i]⟩ xs i := by rw [itemIn, dite_eq_left h]
theorem putAt_eq (x : α) (h : i < xs.size) : xs.set i x h = putAt xs i x := by rw [putAt, Array.setIfInBounds, dite_eq_left h]
theorem swapAt_eq (hi : i < xs.size) (hj : j < xs.size) : xs.swap i j hi hj = swapAt xs i j := by rw [swapAt, Array.swapIfInBounds, dite_eq_left hi, dite_eq_left hj]
@[simp] theorem size_putAt (x : α) : (putAt xs i x).size = xs.size := Array.size_setIfInBounds
@[simp] theorem size_swapAt : (swapAt xs i j).size = xs.size := Array.size_swapIfInBounds
end

/-! ## A question whose answer is a proof

In `if h : i < xs.size then … else …`, both sides want a proof of just that. Once `xs.size` is in a register, the question is about the register. Here the question that's asked is `q`, and the sides still get their proof of
`p`. Both are the same, and the compiler has to prove that when it has the answer. -/

open Classical in
/-- `if h : p then a h else b h`, where the question is `q`. -/
noncomputable def askFor.{u} {α : Type u} {p : Prop} (some_ : Nonempty α) (q : Prop) (_ : Decidable q) (a : p → α) (b : ¬ p → α) : α :=
  if q then if h : p then a h else Classical.choice some_ else if h : p then Classical.choice some_ else b h

theorem askFor_eq.{u} {α : Type u} (p : Prop) (inst : Decidable p) (a : p → α) (b : ¬ p → α) : dite p a b = askFor (if h : p then ⟨a h⟩ else ⟨b h⟩) p inst a b := by
  unfold askFor; split <;> rfl
/-- What the question was before its numbers were worked out. -/
theorem askFor_before.{u} {α : Type u} {p q : Prop} {some_ : Nonempty α} {inst : Decidable q} {a : p → α} {b : ¬ p → α} (before : Decidable p) (is : p = q) :
    askFor some_ q inst a b = dite p a b := by
  subst is; unfold askFor; split <;> rfl
theorem askFor_yes.{u} {α : Type u} {p q : Prop} {some_ : Nonempty α} {inst : Decidable q} {a : p → α} {b : ¬ p → α} (hq : q) (hp : p) : askFor some_ q inst a b = a hp := by simp [askFor, hq, hp]
theorem askFor_no.{u} {α : Type u} {p q : Prop} {some_ : Nonempty α} {inst : Decidable q} {a : p → α} {b : ¬ p → α} (hq : ¬ q) (hp : ¬ p) : askFor some_ q inst a b = b hp := by simp [askFor, hq, hp]

/-! ## What each step needs, and what it makes -/

variable {L : Layout} {C : Counts L} {desk : Word} {R : List Holder} {P : Pool} {w wx i j : Word} {i' j' b n : Nat} {α : Type} {I : MadeOf α} {J : MadeOf (Array α)} {xs : Array α} {x : α}

/-- The bytes of an array, one thing at a time. -/
abbrev Itemwise (I : MadeOf α) (J : MadeOf (Array α)) : Prop := ∀ xs : Array α, J.made xs = .array (xs.toList.map I.made)

theorem itemwise {I : MadeOf α} : Itemwise I (@instMadeOfArray α I) := fun _ => rfl

theorem Fine.items (is : Itemwise I J) (h : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) : Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: R) := is xs ▸ h

theorem items_size : (xs.toList.map I.made).length = xs.size := by simp

/-- `xs.size` is in the block. -/
theorem size_can (is : Itemwise I J) (h : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) : Can P.bytes.out w L.rows.sizeAt := (h.items is).can_array.2.2.1
theorem size_got (is : Itemwise I J) (h : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) (can) : xs.size = (P.get w L.rows.sizeAt can).toNat := by
  rw [← items_size (I := I)]; exact ((h.items is).array_size can).1.symm
/-- The things in an array have to fit in memory, so there can't be many. -/
theorem size_small (is : Itemwise I J) (h : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) : xs.size < 2 ^ 61 := by
  have := (h.items is).array_size (size_can is h); rw [items_size] at this; omega

theorem get_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) (hi : i = BitVec.ofNat 64 i') (h : i' < xs.size) (few : Few C R 1) :
    Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: R) ∧ i = BitVec.ofNat 64 i' ∧ i' < (xs.toList.map I.made).length ∧ Few C R 1 := ⟨fine.items is, hi, by rw [items_size]; exact h, few⟩
theorem get_fine {r : Word × Pool} (is : Itemwise I J) (h : i' < xs.size) (some_ : Nonempty α) (got : Got C desk P (itemMade (xs.toList.map I.made) i') (.value w (.array (xs.toList.map I.made)) :: R) r) :
    Fine C desk r.2.bytes.out (.value r.1 (I.made (itemIn some_ xs i')) :: .value w (J.made xs) :: R) := by
  have e : itemMade (xs.toList.map I.made) i' = I.made (itemIn some_ xs i') := by rw [itemMade_eq (by rw [items_size]; exact h), itemIn, dite_eq_left h]; simp
  rw [is, ← e]; exact got.fine

theorem push_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out (.value w (J.made xs) :: .value wx (I.made x) :: R)) (room : b + rowNeed L.rows.linksAt (xs.size + 1) ≤ P.bytes.out.left desk + n) (few : Few C R 2) :
    Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: .value wx (I.made x) :: R) ∧ J.made (xs.push x) = .array (xs.toList.map I.made ++ [I.made x]) ∧
      b + rowRoom (L.rows.linksAt + 8 * ((xs.toList.map I.made).length + 1)) ≤ P.bytes.out.left desk + n ∧ Few C R 2 := ⟨fine.items is, by rw [is]; simp, by rw [items_size]; exact room, few⟩

theorem set_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out (.value w (J.made xs) :: .value wx (I.made x) :: R)) (hi : i = BitVec.ofNat 64 i') (h : i' < xs.size)
    (room : b + rowNeed L.rows.linksAt xs.size ≤ P.bytes.out.left desk + n) (few : Few C R 2) :
    Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: .value wx (I.made x) :: R) ∧ J.made (putAt xs i' x) = .array ((xs.toList.map I.made).set i' (I.made x)) ∧
      b + rowRoom (L.rows.linksAt + 8 * (xs.toList.map I.made).length) ≤ P.bytes.out.left desk + n ∧ i = BitVec.ofNat 64 i' ∧ i' < (xs.toList.map I.made).length ∧ Few C R 2 :=
  ⟨fine.items is, by rw [is, ← putAt_eq x h]; simp, by rw [items_size]; exact room, hi, by rw [items_size]; exact h, few⟩

theorem pop_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) (room : b + rowNeed L.rows.linksAt xs.size ≤ P.bytes.out.left desk + n) (few : Few C R 1) :
    Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: R) ∧ J.made xs.pop = .array (xs.toList.map I.made).dropLast ∧
      b + rowRoom (L.rows.linksAt + 8 * (xs.toList.map I.made).length) ≤ P.bytes.out.left desk + n ∧ Few C R 1 := ⟨fine.items is, by rw [is]; simp [List.map_dropLast], by rw [items_size]; exact room, few⟩

theorem swap_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out (.value w (J.made xs) :: R)) (hi : i = BitVec.ofNat 64 i') (h : i' < xs.size) (hj : j = BitVec.ofNat 64 j') (h' : j' < xs.size)
    (room : b + rowNeed L.rows.linksAt xs.size ≤ P.bytes.out.left desk + n) (few : Few C R 1) :
    Fine C desk P.bytes.out (.value w (.array (xs.toList.map I.made)) :: R) ∧
      (∃ (li : i' < (xs.toList.map I.made).length) (lj : j' < (xs.toList.map I.made).length), J.made (swapAt xs i' j') = .array (((xs.toList.map I.made).set i' (xs.toList.map I.made)[j']).set j' (xs.toList.map I.made)[i'])) ∧
      b + rowRoom (L.rows.linksAt + 8 * (xs.toList.map I.made).length) ≤ P.bytes.out.left desk + n ∧ i = BitVec.ofNat 64 i' ∧ j = BitVec.ofNat 64 j' ∧ Few C R 1 :=
  ⟨fine.items is, ⟨by rw [items_size]; exact h, by rw [items_size]; exact h', by rw [is, ← swapAt_eq h h', Array.swap]; simp⟩, by rw [items_size]; exact room, hi, hj, few⟩

theorem empty_pre (is : Itemwise I J) (fine : Fine C desk P.bytes.out R) (room : b + rowNeed L.rows.linksAt 0 ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out R ∧ J.made #[] = .array [] ∧ b + rowRoom L.rows.linksAt ≤ P.bytes.out.left desk + n := ⟨fine, is _, room⟩

/-- A word is the number that it is. -/
theorem word_again (w : Word) : w = BitVec.ofNat 64 w.toNat := by simp

end LeanLean
