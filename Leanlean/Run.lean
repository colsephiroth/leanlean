import Leanlean.Call
import Leanlean.Account

/-! # Layer 5: a run whose steps are all known

What it takes for a run to be Safe, once we know what each step does. The compiler's proof is built on this. Nobody has to read it to know
what the compiler promises. Nothing in this file is about a particular chip.
-/

namespace Leanlean.Compile

theorem in_row (place : Word) (n i : Nat) (h : i < n) : row place n (place + BitVec.ofNat 64 i) := by
  have : place + BitVec.ofNat 64 i - place = BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [row, this, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) h

/-- A run whose steps are all known: the cores one after the other, and what each step stores. If every store goes to `mine`, and every
step looks only at `mine` and `lent`, and those are apart, then the run ends where the last core is, and it's Safe. -/
theorem follow {T : Target} {back : Word} {s : T.chip.S} {mine lent : Word → Prop} (n : Nat) (core : Nat → T.chip.Core)
    (w : Nat → List Store) (first : core 0 = s.1) (last : T.pc (core n) = back)
    (step : ∀ k < n, ∀ m : Mem, (∀ a, may mine lent a → m a = put s.2 ((List.range k).flatMap w) a) →
      (T.until back).step (core k, m) = some ((core (k + 1), put m (w k)), []) ∧
      (∀ a, T.chip.reads (core k, m) a → may mine lent a) ∧ ∀ a, T.chip.writes (core k, m) a → mine a)
    (inside : ∀ k < n, ∀ v ∈ w k, mine v.1) :
    (T.until back).Reaches s (core n, put s.2 ((List.range n).flatMap w)) ∧
    ∃ own, Safe (T.until back) mine lent nothing (T.BackAt back) s own := by
  let mem (k : Nat) : Mem := put s.2 ((List.range k).flatMap w)
  have mem_succ (k : Nat) : mem (k + 1) = put (mem k) (w k) := by
    simp only [mem, List.range_succ, List.flatMap_append, put_append]; simp
  have go (k : Nat) (hk : k < n) : (T.until back).step (core k, mem k) = some ((core (k + 1), mem (k + 1)), []) := by
    rw [mem_succ]; exact (step k hk _ fun _ _ => rfl).1
  have start : s = (core 0, mem 0) := by rw [first]; rfl
  have reach (k : Nat) (hk : k ≤ n) : (T.until back).Reaches s (core k, mem k) := by
    induction k with
    | zero => exact start ▸ .here
    | succ k ih => exact .next (ih (by omega)) (go k (by omega))
  have stop (m : Mem) : (T.until back).step (core n, m) = none := ite_eq_left (c := T.BackAt back (core n, m)) last
  have all : ∀ t, (T.until back).Reaches s t → ∃ k ≤ n, t = (core k, mem k) := by
    intro t ht
    refine ht.induct (h := T.until back) (motive := fun t => ∃ k ≤ n, t = (core k, mem k)) ⟨0, by omega, start⟩ ?_
    rintro _ t es - st ⟨k, hk, rfl⟩
    by_cases h : k < n
    · cases (go k h).symm.trans st; exact ⟨k + 1, h, rfl⟩
    · obtain rfl : k = n := by omega
      cases (stop _).symm.trans st
  -- Every step is one that we know, and it shows nothing.
  have known : ∀ t u es, (T.until back).Reaches s t → (T.until back).step t = some (u, es) →
      es = [] ∧ ∃ k < n, t = (core k, mem k) ∧ u = (core (k + 1), put (mem k) (w k)) := by
    intro t u es ht st
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · have e := (go k h).symm.trans st
      rw [mem_succ] at e; cases e; exact ⟨rfl, k, h, rfl, rfl⟩
    · obtain rfl : k = n := by omega
      cases (stop _).symm.trans st
  refine ⟨reach n (by omega), fun _ => mine, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · exact .inr (Option.isSome_iff_exists.2 ⟨_, go k h⟩)
    · obtain rfl : k = n := by omega
      exact .inl last
  · rintro t ht ⟨_, m'⟩ ⟨rfl, same⟩ u es st a ha
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · obtain ⟨st', -, only⟩ := step k h m' fun a ha => (same a ha).symm
      refine ⟨fun h => ha (only a h), ?_⟩
      cases st'.symm.trans st
      exact put_other _ fun v hv e => ha (e ▸ inside k h v hv)
    · obtain rfl : k = n := by omega
      cases (stop _).symm.trans st
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · obtain ⟨st, only, -⟩ := step k h (mem k) fun _ _ => rfl
      refine ⟨fun a _ => only a, ?_⟩
      rintro ⟨_, m'⟩ ⟨rfl, same⟩
      exact .inr ⟨_, _, _, st, (step k h m' fun a ha => (same a ha).symm).1, rfl, fun a ha => put_same _ (same a ha)⟩
    · obtain rfl : k = n := by omega
      refine ⟨fun a go => ?_, ?_⟩
      · cases (congrArg Option.isSome (stop _)).symm.trans go
      · rintro ⟨_, m'⟩ ⟨rfl, -⟩; exact .inl ⟨stop _, stop _⟩
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    simp [Hardware.gaveAway] at h
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    exact .inl ⟨h, by simp [Hardware.gaveAway]⟩
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    simp [Hardware.given] at h

end Leanlean.Compile
