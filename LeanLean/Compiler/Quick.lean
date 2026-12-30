import LeanLean.Compiler.Code

/-! # The bytes of a function, for Lean's proof checker

`Pieces.shape` says what the bytes of a function's own part are, and it says so in the plainest way: write down every instruction, and then write out each of them. To know how far a jump goes, it writes out everything that
the jump goes over, and that again for each question inside of another one. A program that runs doesn't care. But the checker works out all of it by hand, and with a long function that was most of what it had to do at the end.

Here's the same in one go. It counts what a jump goes over and doesn't write it out, and each byte is put in front of what comes after it once. Everything goes by the one rule for lists and the one for trees that Lean's checker
knows by itself, because each function that's written with `match` costs it a few steps more. `is_shape` says that it's the same, so nobody has to believe any of this. -/

namespace LeanLean.Compile.Pieces
variable (P : Pieces)

/-- `xs ++ ys` -/
noncomputable def quickAppend {α : Type} (xs ys : List α) : List α := List.rec ys (fun x _ r => x :: r) xs
theorem quickAppend_eq {α : Type} (xs ys : List α) : quickAppend xs ys = xs ++ ys := by
  induction xs with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih

/-- `xs.length` -/
noncomputable def quickLength {α : Type} (xs : List α) : Nat := List.rec 0 (fun _ _ r => Nat.add 1 r) xs
theorem quickLength_eq {α : Type} (xs : List α) : quickLength xs = xs.length := by
  induction xs with | nil => rfl | cons x xs ih => exact (congrArg (Nat.add 1) ih).trans (Nat.add_comm ..)

/-- How many bytes some instructions take. -/
noncomputable def codeSize (is : List P.Instr) : Nat := List.rec 0 (fun i _ r => Nat.add (quickLength (P.bytes i)) r) is
theorem codeSize_eq (is : List P.Instr) : P.codeSize is = (P.assemble is).length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [Chip.assemble, List.flatMap_cons, List.length_append] at ih ⊢; rw [← ih, ← quickLength_eq]; rfl

/-- The same with gaps in between. -/
noncomputable def bitsSize (bs : List P.Bit) : Nat := List.rec 0 (fun b _ r => Nat.add (match b with | .is i => quickLength (P.bytes i) | .call .. => P.callLength) r) bs
theorem bitsSize_eq (bs : List P.Bit) : P.bitsSize bs = P.bitsLength bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsLength, Chip.assemble, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [← ih]
    cases b with
    | is i => rw [Bit.fill, ← quickLength_eq]; rfl
    | call f a => rw [Bit.fill, P.call_length]; rfl

/-- Some instructions and gaps, in front of what comes after them. -/
noncomputable def bitsBefore (bs : List P.Bit) (s : Shape) : Shape :=
  List.rec s (fun b _ s => match b with | .is i => ⟨quickAppend (P.bytes i) s.first, s.gaps⟩ | .call f a => ⟨[], (f, a, s.first) :: s.gaps⟩) bs
theorem bitsBefore_eq (bs cs : List P.Bit) : P.bitsBefore bs (P.shapeOf cs) = P.shapeOf (bs ++ cs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append]
    cases b with
    | is i => exact (congrArg (fun s : Shape => (⟨quickAppend (P.bytes i) s.first, s.gaps⟩ : Shape)) ih).trans (congrArg (Shape.mk · _) (quickAppend_eq ..))
    | call f a => exact congrArg (fun s : Shape => (⟨[], (f, a, s.first) :: s.gaps⟩ : Shape)) ih

/-- Some instructions, in front of what comes after them. -/
noncomputable def codeBefore (is : List P.Instr) (s : Shape) : Shape := List.rec s (fun i _ s => ⟨quickAppend (P.bytes i) s.first, s.gaps⟩) is
theorem codeBefore_eq (is : List P.Instr) (cs : List P.Bit) : P.codeBefore is (P.shapeOf cs) = P.shapeOf (is.map .is ++ cs) := by
  rw [← bitsBefore_eq]
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg (fun s : Shape => (⟨quickAppend (P.bytes i) s.first, s.gaps⟩ : Shape)) ih

/-- Are these the same bytes? -/
noncomputable def quickSame (as : List Byte) : List Byte → Bool :=
  List.rec (motive := fun _ => List Byte → Bool) (fun bs => List.rec true (fun _ _ _ => false) bs)
    (fun a _ r bs => List.rec false (fun b bs _ => Bool.rec false (r bs) (Nat.beq a.toNat b.toNat)) bs) as
theorem quickSame_eq : ∀ {as bs : List Byte}, quickSame as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    change Bool.rec false (quickSame as bs) (Nat.beq a.toNat b.toNat) = true at h
    cases e : Nat.beq a.toNat b.toNat with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; rw [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e), quickSame_eq h]
/-- The same function, the same place and the same bytes, for each gap? -/
noncomputable def quickGaps (gs : List (Option Nat × Nat × List Byte)) : List (Option Nat × Nat × List Byte) → Bool :=
  List.rec (motive := fun _ => List (Option Nat × Nat × List Byte) → Bool) (fun gs' => List.rec true (fun _ _ _ => false) gs')
    (fun g _ r gs' => List.rec false (fun g' gs' _ =>
      Bool.rec false (Bool.rec false (Bool.rec false (r gs') (quickSame g.2.2 g'.2.2)) (Nat.beq g.2.1 g'.2.1))
        (Option.rec (Option.rec true (fun _ => false) g'.1) (fun f => Option.rec false (fun f' => Nat.beq f f') g'.1) g.1)) gs') gs
theorem quickGaps_eq : ∀ {gs gs' : List (Option Nat × Nat × List Byte)}, quickGaps gs gs' = true → gs = gs'
  | [], [], _ => rfl
  | (f, a, bs) :: gs, (f', a', bs') :: gs', h => by
    have both {x y : Bool} (h : Bool.rec false y x = true) : x = true ∧ y = true := by cases x <;> simp_all
    have ⟨h₁, h⟩ := both h; have ⟨h₂, h⟩ := both h; have ⟨h₃, h⟩ := both h
    have first : f = f' := by
      match f, f', h₁ with
      | none, none, _ => rfl
      | some f, some f', h => exact congrArg some (Nat.eq_of_beq_eq_true h)
    have second : a = a' := Nat.eq_of_beq_eq_true h₂
    have third : bs = bs' := quickSame_eq h₃
    rw [first, second, third, quickGaps_eq h]

theorem bitsLength_append (bs cs : List P.Bit) : P.bitsLength (bs ++ cs) = P.bitsLength bs + P.bitsLength cs := by
  simp only [bitsLength, Chip.assemble, List.map_append, List.flatMap_append, List.length_append]
theorem bitsLength_is (is : List P.Instr) : P.bitsLength (is.map .is) = (P.assemble is).length := by rw [bitsLength, fill_is]

/-- How long the code of `t` is. -/
noncomputable def treeSize (n : Nat) (t : Tree) : Nat → Nat → List Nat → Nat :=
  Tree.rec (motive := fun _ => Nat → Nat → List Nat → Nat)
    (fun s _ rest off g l => match s with
      | .forget keep => (P.codeSize (P.pack n l 0 keep)).add (rest (off.add (P.codeSize (P.pack n l 0 keep))) g keep)
      | s => (P.bitsSize (P.stepBits n off l.length (s.at_ l))).add (rest (off.add (P.bitsSize (P.stepBits n off l.length (s.at_ l)))) (s.after g) (s.live l g)))
    (fun c _ _ yes no off g l =>
      ((P.codeSize (P.condCode n l.length (c.at_ l))).add P.skipLength).add
        ((yes ((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength) g l).add
          (no (((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength).add (yes ((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength) g l)) g l)))
    (fun answer _ _ l => P.codeSize (P.answerCode n l.length (answer.map (·.at_ l)) ++ [P.ret]))
    (fun args off _ l => P.codeSize (P.moves n l.length (changed (args.map (·.at_ l))) ++ [P.jump 0 (off.add (P.codeSize (P.moves n l.length (changed (args.map (·.at_ l))))))]))
    t

/-- The bytes of `t`, in front of what comes after them. -/
noncomputable def treeBefore (n : Nat) (t : Tree) : Nat → Nat → List Nat → Shape → Shape :=
  Tree.rec (motive := fun _ => Nat → Nat → List Nat → Shape → Shape)
    (fun s _ rest off g l => match s with
      | .forget keep => fun k => P.codeBefore (P.pack n l 0 keep) (rest (off.add (P.codeSize (P.pack n l 0 keep))) g keep k)
      | s => fun k => P.bitsBefore (P.stepBits n off l.length (s.at_ l)) (rest (off.add (P.bitsSize (P.stepBits n off l.length (s.at_ l)))) (s.after g) (s.live l g) k))
    (fun c yes' _ yes no off g l k =>
      P.codeBefore (P.condCode n l.length (c.at_ l)) (P.codeBefore [P.skip c.isSame (P.treeSize n yes' ((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength) g l)]
        (yes ((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength) g l
          (no (((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength).add (P.treeSize n yes' ((off.add (P.codeSize (P.condCode n l.length (c.at_ l)))).add P.skipLength) g l)) g l k))))
    (fun answer _ _ l => P.codeBefore (P.answerCode n l.length (answer.map (·.at_ l)) ++ [P.ret]))
    (fun args off _ l => P.codeBefore (P.moves n l.length (changed (args.map (·.at_ l))) ++ [P.jump 0 (off.add (P.codeSize (P.moves n l.length (changed (args.map (·.at_ l))))))]))
    t

theorem codeSize_bits (is : List P.Instr) : P.codeSize is = P.bitsLength (is.map .is) := by rw [bitsLength_is, codeSize_eq]

theorem treeSize_eq (n : Nat) (t : Tree) : ∀ off g l, P.treeSize n t off g l = P.bitsLength (P.treeBits n off g l t) := by
  induction t with
  | step s rest ih =>
    intro off g l
    cases s with
    | forget keep => simp only [treeBits, bitsLength_append, ← ih, ← codeSize_eq, ← codeSize_bits]; rfl
    | _ => simp only [treeBits]; rw [bitsLength_append, ← ih, ← bitsSize_eq]; rfl
  | choose c yes no ihy ihn =>
    intro off g l
    have one (i : P.Bit) (bs : List P.Bit) : P.bitsLength (i :: bs) = P.bitsLength [i] + P.bitsLength bs := bitsLength_append P [i] bs
    have skip k : P.bitsLength [.is (P.skip c.isSame k)] = P.skipLength := by
      rw [show [Bit.is (P.skip c.isSame k)] = [P.skip c.isSame k].map Bit.is from rfl, bitsLength_is, Chip.assemble, List.flatMap_singleton, P.skip_length]
    simp only [treeBits]
    rw [bitsLength_append, one, skip, bitsLength_append, ← ihy, ← ihn, ← codeSize_eq, ← codeSize_bits]; exact Nat.add_assoc ..
  | done answer => intro off g l; rw [treeBits, ← codeSize_bits]; rfl
  | again args => intro off g l; rw [treeBits, ← codeSize_bits, ← codeSize_eq]; rfl

theorem treeBefore_eq (n : Nat) (t : Tree) : ∀ off g l cs, P.treeBefore n t off g l (P.shapeOf cs) = P.shapeOf (P.treeBits n off g l t ++ cs) := by
  induction t with
  | step s rest ih =>
    intro off g l cs
    cases s with
    | forget keep => simp only [treeBits, List.append_assoc, ← codeBefore_eq, ← ih, ← codeSize_eq]; rfl
    | _ => simp only [treeBits, List.append_assoc, ← bitsBefore_eq, ← ih, ← bitsSize_eq]; rfl
  | choose c yes no ihy ihn =>
    intro off g l cs
    have one (i : P.Instr) (bs : List P.Bit) : P.shapeOf (.is i :: bs) = P.codeBefore [i] (P.shapeOf bs) := (codeBefore_eq P [i] bs).symm
    simp only [treeBits, List.append_assoc, List.cons_append]
    rw [← codeBefore_eq, one, ← ihy, ← ihn, ← treeSize_eq, ← codeSize_eq]; rfl
  | done answer => intro off g l cs; rw [treeBits, ← codeBefore_eq]; rfl
  | again args => intro off g l cs; rw [treeBits, ← codeBefore_eq, ← codeSize_eq]; rfl

theorem shape_quick (n : Nat) (t : Tree) : P.shape n t = P.treeBefore n t 0 0 [] ⟨[], []⟩ := by
  rw [shape, ← List.append_nil (P.treeBits n 0 0 [] t)]; exact (treeBefore_eq P n t 0 0 [] []).symm

variable {P} in
/-- **English:** if the bytes from here are the same as these, then these are the function's own part. -/
theorem is_shape {n : Nat} {t : Tree} {s : Shape} (first : quickSame (P.treeBefore n t 0 0 [] ⟨[], []⟩).first s.first = true) (gaps : quickGaps (P.treeBefore n t 0 0 [] ⟨[], []⟩).gaps s.gaps = true) :
    P.shape n t = s := by
  rw [shape_quick]; exact congr (congrArg Shape.mk (quickSame_eq first)) (quickGaps_eq gaps)

end LeanLean.Compile.Pieces
