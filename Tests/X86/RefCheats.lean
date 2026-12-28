import Tests.X86.PoolCheats
import Tests.X86.Refs

/-! Attempts to cheat with references: code that says "out of memory" when there's enough, and code that puts something else in a reference before it says so.
Both break the promise, whichever function it's for, and wherever they're called.

"Not `MakesOn`" always means: nobody can prove it, whatever they try. -/

namespace Tests.Refs
open LeanLean Compile LeanLean.X86 Tests.X86

attribute [local instance] lowestFirst

/-! ## The same call has one end -/

section
variable {α : Type} [Passed α 64] {code : List Byte} {place back desk : Word} {x : α} {s : chip.S} {r r' : Word × Pool} {stack : Nat}

/-- If two claims say what comes back from the same call, then it's the same word, and both pools are in the same memory. -/
theorem same_end (call : Call linux code place back x s stack) (a : Returns linux code x r stack) (b : Returns linux code x r' stack) :
    r.1 = r'.1 ∧ ∃ m : Mem 64, r.2.bytes.out.In m ∧ r'.2.bytes.out.In m := by
  obtain ⟨t, run, end_, has, -⟩ := a.answers _ _ _ call
  obtain ⟨t', run', end', has', -⟩ := b.answers _ _ _ call
  have stop : (linux.until back).step t = none := ite_eq_left (c := linux.BackAt back t) end_
  have stop' : (linux.until back).step t' = none := ite_eq_left (c := linux.BackAt back t') end'
  have same : t' = t := (one_end run stop run').induct (motive := fun u => u = t') rfl (by rintro v w es - st rfl; rw [stop'] at st; cases st) |>.symm
  subst same
  refine ⟨?_, t'.2, fun a v h => has.memory a v ?_, fun a v h => has'.memory a v ?_⟩
  · exact (Option.some.inj (has.words 0 (show 0 < 1 by decide))).symm.trans (Option.some.inj (has'.words 0 (show 0 < 1 by decide)))
  · exact h
  · exact h

/-- And with the same boxes, it's the same pool. -/
theorem same_pool {m : Mem 64} {c d : Piece} (a : c.In m) (b : d.In m) (has : ∀ y, c.Has y ↔ d.Has y) : c = d := funext fun y => by
  cases hc : c y with
  | some v =>
    obtain ⟨u, hd⟩ := Option.ne_none_iff_exists'.1 ((has y).1 (by rw [Piece.Has, hc]; nofun))
    rw [hd, ← a y v hc, ← b y u hd]
  | none =>
    cases hd : d y with
    | none => rfl
    | some u => exact absurd hc ((has y).2 (by rw [Piece.Has, hd]; nofun))
end

variable {β σ γ : Type} [MadeOf β] {desk : Word} {R : List Holder} {P : Pool}

/-! ## Always out of memory

That would be the easiest way to keep a promise that lets a function fail. -/

/-- It comes back right away, and says that there was no room. It gets the desk and one value, whatever that is. -/
def giveUp (_desk _w : Word) (P : Pool) : Word × Pool := (0, P)
compile_def giveUp

/-- **Math:** if n ≤ left(P), then giveUp.code doesn't keep the promise with n boxes, for any steps t, any answer y and any store S'

**English:** with enough boxes that nobody has ever used, there's no reason to give up, whatever the function does with references. -/
theorem giving_up_breaks_it {place back : Word} {w : Word} {s : chip.S} (call : Call linux giveUp.code place back (desk, w, P) s) (t : Doing σ γ) (S S' : Store) (y : β) (n : Nat) (enough : n ≤ P.bytes.out.left desk) :
    ¬ MakesOn linux giveUp.code leanCounts desk (desk, w, P) y S' t S R P n := by
  rintro ⟨r, returns, gives, -⟩
  have zero : r.1 = 0 := (same_end call returns (giveUp.compiled desk w P)).1
  exact absurd (gives.none zero).2 (Nat.not_lt.2 enough)

/-- There are such calls. Here's one, with the pool from `Tests/X86/PoolCheats.lean`. -/
example : ∃ (P : Pool) (s : chip.S), Call linux giveUp.code 0 100 ((4096 : Word), (8192 : Word), P) s :=
  ⟨{ bytes := .mk (poolsPiece 1), own := by constructor }, _, is_a_pool_call 1 _ (by decide +kernel) (Erased.out_mk _)⟩

/-! ## Something of another type

This one puts an empty list in a reference to a `UInt64`, and then says that there was no room. Everything is in order: each count is right, and there's a list in the reference. But whoever has the reference thinks that there's
a number in it. -/

noncomputable def spoil (desk w : Word) (i : Erased Nat) (S : Erased (List Made)) (m : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (.ref i.out) :: .store S.out :: R.out) ∧ S.out[i.out]? = some m.out) :
    {r : Word × Pool // r.1 = 0 ∧ Fine leanCounts desk r.2.bytes.out (.store (S.out.set i.out (made ([] : List Nat))) :: R.out)} :=
  let a := leanCounts.swapRef w 1 (.mk desk) i S m (.mk (made ([] : List Nat))) R P (by
    simp only [Erased.out_mk]
    exact ⟨(Fine.addBare h.1 0 (by decide)).perm (.swap ..), h.2⟩)
  let b := leanCounts.letGo desk a.1.1 m (.mk 0) (.mk (.value w (.ref i.out) :: .store (S.out.set i.out (made ([] : List Nat))) :: R.out)) a.1.2 (by
    have := a.2.fine; simp only [Erased.out_mk] at this ⊢; exact ⟨this, Nat.zero_le _⟩)
  let c := leanCounts.letGo desk w (.mk (.ref i.out)) (.mk 0) (.mk (.store (S.out.set i.out (made ([] : List Nat))) :: R.out)) b.1 (by
    have := b.2.fine; simp only [Erased.out_mk] at this ⊢; exact ⟨this, Nat.zero_le _⟩)
  ⟨(0, c.1), rfl, by have := c.2.fine; simp only [Erased.out_mk] at this; exact this⟩
compile_def spoil

/-- **Nobody can take a list for a number.** The empty list is a word that's no address, and a `UInt64` in a reference has a box of its own. -/
theorem list_or_number {c : Piece} {w : Word} {i : Nat} {S T : List Made} {n : Nat} (has : .value w (.ref i) ∈ R) (a : Fine leanCounts desk c (.store S :: R)) (b : Fine leanCounts desk c (.store T :: R))
    (list : S[i]? = some (made ([] : List Nat))) (number : T[i]? = some (.number 8 n)) : False := by
  obtain ⟨m, e, -, M, _, _, _, -, -, -, is⟩ := a.ref_at (.tail _ has) (.head _)
  obtain ⟨m', e', -, M', _, _, _, -, r, -, is'⟩ := b.ref_at (.tail _ has) (.head _)
  cases list.symm.trans e; cases number.symm.trans e'
  cases (is _ (.head _)).1 with
  | bare j _ word =>
    cases (is' _ (.head _)).1 with
    | number _ alone => cases alone
    | boxed o mem _ at_ => exact leanLayout.bare_unreal 0 (by decide) (word ▸ at_ ▸ r.real o mem)
  | cell _ _ some_ => exact some_ rfl

/-- **Math:** let r be a reference to a UInt64 that's in S, and let somebody else have it too. Then spoil.code doesn't keep the promise, for any steps t, any answer y, any store S' and any amount of room n.

**English:** it may stop on the way, but what's in the references then has to come from the function's own steps. -/
theorem spoiling_breaks_it {place back w v : Word} {s : chip.S} {S S' : Store} {r : ST.Ref σ UInt64} {x : UInt64} (call : Call linux spoil.code place back (desk, w, P) s 192)
    (h : Fine leanCounts desk P.bytes.out (.value w (made r) :: .store S.made :: R)) (is : S.get? r = some x) (other : .value v (made r) ∈ R) (t : Doing σ γ) (y : β) (n : Nat) :
    ¬ MakesOn linux spoil.code leanCounts desk (desk, w, P) y S' t S R P n 192 := by
  rintro ⟨a, returns, gives, all⟩
  have there := Store.get?_iff.1 is
  have small : refNumber r.ref < S.made.length := by rw [Store.made_length]; exact (List.getElem?_eq_some_iff.1 there).1
  have h' : Fine leanCounts desk P.bytes.out (.value w (.ref (Erased.mk (refNumber r.ref)).out) :: .store (Erased.mk S.made).out :: (Erased.mk R).out) ∧
      (Erased.mk S.made).out[(Erased.mk (refNumber r.ref)).out]? = some (Erased.mk (made x)).out := by
    simp only [Erased.out_mk]; exact ⟨h, Store.made_at there⟩
  have p := (spoil desk w (.mk (refNumber r.ref)) (.mk S.made) (.mk (made x)) (.mk R) P h').2
  have runs := (spoil.compiled desk w _ _ _ _ P h').without
  have keeps := spoil.keeps desk w _ _ _ _ P h'
  revert p runs keeps
  generalize spoil desk w _ _ _ _ P h' = b
  intro p runs keeps
  simp only [Erased.out_mk] at p
  obtain ⟨same, m, ha, hb⟩ := same_end call returns runs
  obtain ⟨⟨T, stops, fine⟩, -⟩ := gives.none (same.trans p.1)
  obtain ⟨x', number⟩ := stops.get? is
  have pools : a.2.bytes.out = b.1.2.bytes.out := same_pool ha hb fun y =>
    ⟨fun k => none_first.1 (keeps y (none_first.2 (none_first.2 (none_first.1 (none_first.1 (returns.yours y (none_first.2 k))))))),
     fun k => all y (none_first.1 (none_first.1 (runs.yours y (none_first.2 k))))⟩
  rw [pools] at fine
  -- `still` only leaves out somebody who knows which cells stay for good, and `other` has a value.
  exact list_or_number (List.mem_filter.2 ⟨other, rfl⟩) (Fine.still (A := [.store _]) p.2) fine (List.getElem?_set_self small) (Store.made_at (Store.get?_iff.1 number))

end Tests.Refs
