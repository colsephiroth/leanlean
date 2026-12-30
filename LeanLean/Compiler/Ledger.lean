import LeanLean.Machine.Account

/-! # Layer 5: the same account, written so that it stays short

`Account` says everything that has been done, the newest last, and every permission that there ever was, also those that are used up. That's good for proving that it's right. But a proof about a long function
has one line of the account for each thing that the function does, and each line says all of that again. So a function that's twice as long took Lean four times as long to check.

A `Ledger` is an account too. It says what has been done with the newest first, so each line only adds one thing in front of the list before. And it says only which permissions are still there, the newest first.
In a long function those are few. Every rule here follows from the one in `Account` with the same name, so there's nothing new to trust. -/

namespace LeanLean.Compile

-- When a function works with eight bytes at once, the lowest one comes first, as in `Machine/Account.lean`.
attribute [local instance] lowestFirst

variable {bits : Nat} {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Erased (Piece bits))}

/-- **Math:** Account(c₀, ls, reverse(as), lines), where `held` is what's left of `lines` without the ones that are crossed off, in some order

**English:** the same as an account, with less to say. -/
def Ledger (start : Piece bits) (lent : List (Piece bits)) (ws : List (Act bits)) (held : List (Erased (Piece bits))) : Prop :=
  ∃ lines, Account start lent ws.reverse lines ∧ (lines.filterMap id).Perm held

namespace Ledger

/-- Something that's still there is on a line. If that one is crossed off and others come after it, then this is what's left. -/
theorem find {lines : List (Option (Erased (Piece bits)))} (p : (lines.filterMap id).Perm held) {i : Nat} {c : Erased (Piece bits)} (hi : held[i]? = some c) :
    ∃ k : Nat, lines[k]? = some (some c) ∧ ((lines.set k none).filterMap id).Perm (held.eraseIdx i) := by
  have mem : c ∈ lines.filterMap id := p.mem_iff.2 (List.mem_of_getElem? hi)
  obtain ⟨_, h, rfl⟩ := List.mem_filterMap.1 mem
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  refine ⟨k, List.getElem?_eq_some_iff.2 ⟨hk, e⟩, ?_⟩
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
  have whole : lines = lines.take k ++ some c :: lines.drop (k + 1) := by
    rw [← show lines[k] = some c from e, List.getElem_cons_drop, List.take_append_drop]
  have one : (lines.filterMap id).Perm (c :: (lines.set k none).filterMap id) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hk]
    conv => lhs; rw [whole]
    simp only [List.filterMap_append, List.filterMap_cons, id]
    exact List.perm_middle
  have two : held.Perm (c :: held.eraseIdx i) := by
    conv => lhs; rw [← List.take_append_drop i held, ← List.getElem_cons_drop (h := li), ei]
    rw [List.eraseIdx_eq_take_drop_succ]
    exact List.perm_middle
  exact List.Perm.cons_inv (one.symm.trans (p.trans two))

theorem put {lines : List (Option (Erased (Piece bits)))} (p : (lines.filterMap id).Perm held) (more : List (Erased (Piece bits))) :
    ((lines ++ (more.map some)).filterMap id).Perm (more ++ held) := by
  rw [List.filterMap_append]
  have : (more.map some).filterMap id = more := by simp [List.filterMap_map]
  rw [this]
  exact (p.append_right _).trans List.perm_append_comm

/-- What's still there after a line was crossed off is on another line. -/
theorem still {lines : List (Option (Erased (Piece bits)))} {k n : Nat} {c : Erased (Piece bits)} (h : (lines.set k none)[n]? = some (some c)) : n ≠ k ∧ lines[n]? = some (some c) := by
  rw [List.getElem?_set] at h
  split at h
  · split at h <;> cases h
  · exact ⟨by omega, h⟩

/-! ## The rules -/

theorem begin : Ledger start lent [] [.mk start] := ⟨_, .begin, .refl _⟩

theorem cut (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (a : Erased (Piece bits)) (part : a.out.PartOf c.out) :
    Ledger start lent ws (.mk (c.out.without a.out) :: a :: held.eraseIdx i) := by
  obtain ⟨lines, h, p⟩ := h
  obtain ⟨k, hk, q⟩ := find p hi
  exact ⟨_, h.cut k hk a part, (put q [a, .mk (c.out.without a.out)]).trans (.swap ..)⟩

theorem join (h : Ledger start lent ws held) (i j : Nat) {a b : Erased (Piece bits)} (hi : held[i]? = some a) (hj : (held.eraseIdx i)[j]? = some b) :
    Ledger start lent ws (.mk (a.out.join b.out) :: (held.eraseIdx i).eraseIdx j) := by
  obtain ⟨lines, h, p⟩ := h
  obtain ⟨k, hk, q⟩ := find p hi
  obtain ⟨n, hn, q⟩ := find q hj
  obtain ⟨ne, hn⟩ := still hn
  exact ⟨_, h.join k n (Ne.symm ne) hk hn, put q [_]⟩

theorem as (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (d : Erased (Piece bits)) (same : c.out = d.out) :
    Ledger start lent ws (d :: held.eraseIdx i) := by
  obtain ⟨lines, h, p⟩ := h
  obtain ⟨k, hk, q⟩ := find p hi
  exact ⟨_, h.as k hk d same, put q [d]⟩

theorem write (h : Ledger start lent ws held) (i : Nat) (p : Ptr UInt8 bits) {x : UInt8} (hi : held[i]? = some (.mk (p.holds x))) (y : UInt8) :
    Ledger start lent (.put p.addr y.toBitVec :: ws) (.mk (p.holds (Erased.mk y).out) :: held.eraseIdx i) := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, q⟩ := find q hi
  exact ⟨_, List.reverse_cons ▸ h.write k p hk y, put q [_]⟩
theorem writeWord (h : Ledger start lent ws held) (i : Nat) (p : Ptr UInt64 bits) {x : UInt64} (hi : held[i]? = some (.mk (p.holds x))) (y : UInt64) :
    Ledger start lent (.putWord p.addr y.toBitVec :: ws) (.mk (p.holds (Erased.mk y).out) :: held.eraseIdx i) := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, q⟩ := find q hi
  exact ⟨_, List.reverse_cons ▸ h.writeWord k p hk y, put q [_]⟩

theorem look (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (p : Ptr UInt8 bits) (x : Erased UInt8) (part : (p.holds x.out).PartOf c.out) :
    Ledger start lent (.got p.addr x.out.toBitVec :: ws) held := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, -⟩ := find q hi
  exact ⟨_, List.reverse_cons ▸ h.look k hk p x part, q⟩
theorem lookWord (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (p : Ptr UInt64 bits) (x : Erased UInt64) (part : (p.holds x.out).PartOf c.out) :
    Ledger start lent (.gotWord p.addr x.out.toBitVec :: ws) held := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, -⟩ := find q hi
  exact ⟨_, List.reverse_cons ▸ h.lookWord k hk p x part, q⟩
theorem lookLent (h : Ledger start lent ws held) {c : Erased (Piece bits)} (loan : c.out ∈ lent) (p : Ptr UInt8 bits) (x : Erased UInt8) (part : (p.holds x.out).PartOf c.out) :
    Ledger start lent (.got p.addr x.out.toBitVec :: ws) held := by
  obtain ⟨lines, h, q⟩ := h
  exact ⟨_, List.reverse_cons ▸ h.lookLent loan p x part, q⟩
theorem lookLentWord (h : Ledger start lent ws held) {c : Erased (Piece bits)} (loan : c.out ∈ lent) (p : Ptr UInt64 bits) (x : Erased UInt64) (part : (p.holds x.out).PartOf c.out) :
    Ledger start lent (.gotWord p.addr x.out.toBitVec :: ws) held := by
  obtain ⟨lines, h, q⟩ := h
  exact ⟨_, List.reverse_cons ▸ h.lookLentWord loan p x part, q⟩

/-- Something that a function can lend to another one: something that it was lent itself, or something that it has.

**Math:** l ∈ loans, or l = cᵢ for some i -/
def Lends (loans : List (Piece bits)) (held : List (Erased (Piece bits))) (l : Piece bits) : Prop := l ∈ loans ∨ ∃ (i : Nat) (c : Erased (Piece bits)), held[i]? = some c ∧ l = c.out

theorem Lends.can {lines : List (Option (Erased (Piece bits)))} (p : (lines.filterMap id).Perm held) {l : Piece bits} (h : Lends lent held l) : CanLend lent lines l :=
  h.imp id fun ⟨_, c, hi, is⟩ => let ⟨k, hk, _⟩ := find p hi; ⟨k, c, hk, is⟩

theorem Lends.line {loans : List (Piece bits)} (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (l : Piece bits) (is : l = c.out) : Lends loans held l := .inr ⟨i, c, hi, is⟩
theorem Lends.loan {loans : List (Piece bits)} (i : Nat) (l : Piece bits) (is : loans[i]? = some l) : Lends loans held l := .inl (List.mem_of_getElem? is)
theorem Lends.none {loans : List (Piece bits)} : ∀ l ∈ ([] : List (Piece bits)), Lends loans held l := nofun
theorem Lends.more {loans looks : List (Piece bits)} {l : Piece bits} (first : Lends loans held l) (rest : ∀ l ∈ looks, Lends loans held l) : ∀ k ∈ l :: looks, Lends loans held k := by
  intro k hk; rcases List.mem_cons.1 hk with rfl | hk
  · exact first
  · exact rest k hk

theorem call (h : Ledger start lent ws held) (looks : List (Piece bits)) (can : ∀ l ∈ looks, Lends lent held l) : Ledger start lent (.called .empty looks .empty :: ws) held := by
  obtain ⟨lines, h, q⟩ := h
  exact ⟨_, List.reverse_cons ▸ h.call looks fun l hl => (can l hl).can q, q⟩
theorem give (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) (gave back : Piece bits) (is : gave = c.out)
    (part : ∀ a, back.Has a → gave.Has a) (looks : List (Piece bits)) (can : ∀ l ∈ looks, Lends lent (held.eraseIdx i) l) :
    Ledger start lent (.called gave looks back :: ws) (.mk back :: held.eraseIdx i) := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, q⟩ := find q hi
  exact ⟨_, List.reverse_cons ▸ h.give k hk gave back is part looks fun l hl => (can l hl).can q, put q [_]⟩

/-! What `Account` says about a line, about the ledger. -/

/-- **English:** whatever a function has was there at the start. -/
theorem mine (h : Ledger start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) {a : Piece bits} (ha : a = c.out) (x : Address bits) (hx : a.Has x) : start.Has x := by
  obtain ⟨_, h, q⟩ := h
  obtain ⟨k, hk, -⟩ := find q hi
  exact h.mine k hk ha x hx

/-- **English:** two things that a function has at the same time share no box. -/
theorem are_apart (h : Ledger start lent ws held) (i j : Nat) {c d : Erased (Piece bits)} (hi : held[i]? = some c) (hj : (held.eraseIdx i)[j]? = some d) {a b : Piece bits}
    (ha : a = c.out) (hb : b = d.out) : a.Apart b := by
  obtain ⟨_, h, q⟩ := h
  obtain ⟨k, hk, q⟩ := find q hi
  obtain ⟨n, hn, -⟩ := find q hj
  obtain ⟨ne, hn⟩ := still hn
  exact h.are_apart k n (Ne.symm ne) hk hn ha hb

/-- **English:** at the end there's only one thing left, and that's the memory of the answer. So everything is in there. -/
theorem all_kept {last : Erased (Piece bits)} (h : Ledger start lent ws [last]) (back : ∀ w ∈ ws, w.GivesBack) {y : Piece bits} (memory : y = last.out) (a : Address bits) (ha : start.Has a) :
    y.Has a := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨j, c, hj, k⟩ := h.keeps (fun w hw => back w (List.mem_reverse.1 hw)) ha
  have : c ∈ [last] := q.mem_iff.1 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hj, rfl⟩)
  rw [memory, ← List.mem_singleton.1 this]; exact k

/-- Back to an account, with everything that has been done in the order in which it happened. -/
theorem account {done : List (Act bits)} (h : Ledger start lent ws held) (is : ws.reverse = done) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some c) :
    ∃ (lines : List (Option (Erased (Piece bits)))) (k : Nat), Account start lent done lines ∧ lines[k]? = some (some c) := by
  obtain ⟨lines, h, q⟩ := h
  obtain ⟨k, hk, -⟩ := find q hi
  exact ⟨lines, k, is ▸ h, hk⟩

end Ledger
end LeanLean.Compile
