import LeanLean.Runtime.Alloc.Big

/-! # Layer 5: adding, taking away and comparing big numbers

All of them go word by word, the way you learn it at school. The words of a small number and of a big one are read the same way, so there's only one loop for each. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w v a : Word} {n m s r i k left : Nat}

attribute [local instance] lowestFirst

/-! ## A number that's being written, by its value -/

/-- **Math:** there are words w₀ … wₖ₋₁ with s = Σ wᵢ · 2⁶⁴ⁱ, and they're in the block a

**English:** the block has `k` words in it so far, and together they say `s`. -/
def SoFar (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r k s : Nat) (R : List Holder) : Prop := ∃ ws, Building C desk left c a r ws R ∧ s = wordsNat ws ∧ ws.length = k

namespace SoFar

theorem same {s' : Nat} (h : SoFar C desk left c a r k s R) (e : s = s') : SoFar C desk left c a r k s' R := e ▸ h
theorem count {k' : Nat} (h : SoFar C desk left c a r k s R) (e : k = k') : SoFar C desk left c a r k' s R := e ▸ h
theorem fine (h : SoFar C desk left c a r k s R) : Fine C desk c (.room a r :: R) := let ⟨_, b, _⟩ := h; b.fine
theorem lt (h : SoFar C desk left c a r k s R) : s < 2 ^ (64 * k) := by obtain ⟨ws, -, rfl, rfl⟩ := h; exact wordsNat_lt ws
theorem below (h : SoFar C desk left c a r k s R) : a.toNat + r < 2 ^ 64 := let ⟨_, b, _⟩ := h; b.below
theorem few (h : SoFar C desk left c a r k s R) : k < 2 ^ 61 := by obtain ⟨ws, b, -, rfl⟩ := h; have := b.below; have := b.fits; omega

theorem start (b : Building C desk left c a r [] R) : SoFar C desk left c a r 0 0 R := ⟨[], b, rfl, rfl⟩

/-- One word more. -/
theorem push (h : SoFar C desk left c a r k s R) (v : Word) (more : C.bigAt + 8 * (k + 1) ≤ r) :
    Can c a (C.bigAt + 8 * k) ∧ SoFar C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * k))) v) a r (k + 1) (s + 2 ^ (64 * k) * v.toNat) R := by
  obtain ⟨ws, b, rfl, rfl⟩ := h
  have t := b.push v more
  exact ⟨t.1, _, t.2, (wordsNat_push ws v).symm, by simp⟩

/-- Another word in one of the places. `s'` is the number without the old one. -/
theorem set (h : SoFar C desk left c a r k s R) (v : Word) (hi : i < k) :
    Can c a (C.bigAt + 8 * i) ∧ ∃ s', s = s' + 2 ^ (64 * i) * (c.num (a.toNat + (C.bigAt + 8 * i))).toNat ∧
      SoFar C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * i))) v) a r k (s' + 2 ^ (64 * i) * v.toNat) R := by
  obtain ⟨ws, b, rfl, rfl⟩ := h
  have t := b.set v hi
  have e := wordsNat_set hi v
  have z := wordsNat_set hi 0
  rw [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at z
  exact ⟨t.1, wordsNat (ws.set i 0), by rw [b.wrote i hi]; exact z.symm, _, t.2, by omega, by simp⟩

end SoFar

/-- `finishBig`, by the value. -/
def finishNat (C : Counts L) (desk a r k : Word) (left n : Erased Nat) (R : Erased (List Holder)) (P : Pool) (h : SoFar C desk left.out P.bytes.out a r.toNat k.toNat n.out R.out) :
    {x : Word × Pool // Built C desk left.out n.out R.out x} :=
  finishBig C desk a r k left n (.mk h.choose) R P (by rw [Erased.out_mk]; have t := h.choose_spec; exact ⟨t.1, t.2.1, t.2.2.symm⟩)

/-! ## Adding -/

/-- **What's true each time around the loop.** The lowest `i` words of the sum are there, and `x` is what's left over. -/
structure Adding (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a w v : Word) (r n m s i k x : Nat) (R : List Holder) : Prop where
  holds : SoFar C desk left c a r i s R
  first : .value w (.nat n) ∈ R
  other : .value v (.nat m) ∈ R
  room  : C.bigAt + 8 * (k + 1) ≤ r
  upto  : i ≤ k
  is    : s + 2 ^ (64 * i) * x = n % 2 ^ (64 * i) + m % 2 ^ (64 * i)
  one   : x ≤ 1

theorem Adding.next {x y : Nat} (h : Adding C desk left c a w v r n m s i k x R) (more : i < k) (t : Word) (is : t.toNat + 2 ^ 64 * y = wordOf n i + wordOf m i + x) (one : y ≤ 1) :
    Can c a (C.bigAt + 8 * i) ∧ Adding C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * i))) t) a w v r n m (s + 2 ^ (64 * i) * t.toNat) (i + 1) k y R := by
  have room := h.room
  have p := h.holds.push t (by omega)
  refine ⟨p.1, p.2, h.first, h.other, room, more, ?_, one⟩
  have e := h.is
  have := congrArg (2 ^ (64 * i) * ·) is
  simp only [Nat.mul_add] at this
  rw [mod_word, mod_word, pow_word, Nat.mul_assoc]; omega

/-- Add one word. What's left over for the next one comes back too. -/
def addTurn (C : Counts L) (desk : Erased Word) (a w v i x : Word) (r left n m s k : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Adding C desk.out left.out P.bytes.out a w v r.out n.out m.out s.out i.toNat k.out x.toNat R.out ∧ i.toNat < k.out) :
    {y : Word × Pool // ∃ s', Adding C desk.out left.out y.2.bytes.out a w v r.out n.out m.out s' (i.toNat + 1) k.out y.1.toNat R.out} :=
  have more := h.2; have small := h.1.holds.below; have room := h.1.room
  let p := readWord C desk w i n (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.holds.fine, .tail _ h.1.first⟩, by omega⟩)
  let q := readWord C desk v i m (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.holds.fine, .tail _ h.1.other⟩, by omega⟩)
  let t := addWords ⟨p.1⟩ ⟨q.1⟩ ⟨x⟩
  have is : t.1.toBitVec.toNat + 2 ^ 64 * t.2.toBitVec.toNat = wordOf n.out i.toNat + wordOf m.out i.toNat + x.toNat ∧ t.2.toBitVec.toNat ≤ 1 := by
    have k := addWords_is ⟨p.1⟩ ⟨q.1⟩ ⟨x⟩ h.1.one
    rw [← p.2, ← q.2]; exact k
  have next := h.1.next more t.1.toBitVec is.1 is.2
  ⟨(t.2.toBitVec, P.setNext a i C.bigAt t.1.toBitVec next.1), _, by rw [Pool.setNext_out]; exact next.2⟩

/-- **Add word by word**, from number `i` on. `x` is what's left over from the last one, and `k` is how many words the longer number has. -/
def addFrom (C : Counts L) (desk : Erased Word) (a w v i k x : Word) (r left n m s : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Adding C desk.out left.out P.bytes.out a w v r.out n.out m.out s.out i.toNat k.toNat x.toNat R.out ∧ wordsFor n.out ≤ k.toNat ∧ wordsFor m.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (k.toNat + 1) (n.out + m.out) R.out} :=
  if z : i = k then
    have t := h.1.holds.push x (by have := h.1.room; rw [z]; exact this)
    ⟨P.setNext a i C.bigAt x t.1, by
      rw [Pool.setNext_out, ← z]
      refine t.2.same ?_
      rw [h.1.is, z, mod_wordsFor h.2.1, mod_wordsFor h.2.2]⟩
  else
    have more : i.toNat < k.toNat := Nat.lt_of_le_of_ne h.1.upto fun e => z (BitVec.eq_of_toNat_eq e)
    have small := h.1.holds.below; have room := h.1.room
    let t := addTurn C desk a w v i x r left n m s (.mk k.toNat) R P (by rw [Erased.out_mk]; exact ⟨h.1, more⟩)
    addFrom C desk a w v (i + 1) k t.1.1 r left n m (.mk t.2.choose) R t.1.2 (by
      rw [word_next more (by omega)]; have p := t.2.choose_spec; simp only [Erased.out_mk] at p ⊢; exact ⟨p, h.2⟩)
termination_by k.toNat - i.toNat
decreasing_by rw [word_next more (by omega)]; omega

/-! ## Taking away -/

/-- **What's true each time around the loop.** The lowest `i` words of the difference are there, and `x` says if something's missing. -/
structure Taking (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a w v : Word) (r n m s i k x : Nat) (R : List Holder) : Prop where
  holds : SoFar C desk left c a r i s R
  first : .value w (.nat n) ∈ R
  other : .value v (.nat m) ∈ R
  room  : C.bigAt + 8 * k ≤ r
  upto  : i ≤ k
  is    : s + m % 2 ^ (64 * i) = n % 2 ^ (64 * i) + 2 ^ (64 * i) * x
  one   : x ≤ 1

theorem Taking.next {x y : Nat} (h : Taking C desk left c a w v r n m s i k x R) (more : i < k) (t : Word) (is : t.toNat + wordOf m i + x = wordOf n i + 2 ^ 64 * y) (one : y ≤ 1) :
    Can c a (C.bigAt + 8 * i) ∧ Taking C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * i))) t) a w v r n m (s + 2 ^ (64 * i) * t.toNat) (i + 1) k y R := by
  have room := h.room
  have p := h.holds.push t (by omega)
  refine ⟨p.1, p.2, h.first, h.other, room, more, ?_, one⟩
  have e := h.is
  have := congrArg (2 ^ (64 * i) * ·) is
  simp only [Nat.mul_add] at this
  rw [mod_word, mod_word, pow_word, Nat.mul_assoc]; omega

theorem Taking.done {x : Nat} (h : Taking C desk left c a w v r n m s k k x R) (hn : wordsFor n ≤ k) (le : m ≤ n) : s = n - m := by
  have e := h.is; have lt := h.holds.lt; have one := h.one
  rw [mod_wordsFor hn, mod_wordsFor (Nat.le_trans (wordsFor_mono le) hn)] at e
  have : x = 0 := by
    rcases Nat.lt_or_ge x 1 with h | h
    · omega
    · obtain rfl : x = 1 := by omega
      omega
  subst this; omega

/-- Take away one word. What's left over for the next one comes back too. -/
def subTurn (C : Counts L) (desk : Erased Word) (a w v i x : Word) (r left n m s k : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Taking C desk.out left.out P.bytes.out a w v r.out n.out m.out s.out i.toNat k.out x.toNat R.out ∧ i.toNat < k.out) :
    {y : Word × Pool // ∃ s', Taking C desk.out left.out y.2.bytes.out a w v r.out n.out m.out s' (i.toNat + 1) k.out y.1.toNat R.out} :=
  have more := h.2; have small := h.1.holds.below; have room := h.1.room
  let p := readWord C desk w i n (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.holds.fine, .tail _ h.1.first⟩, by omega⟩)
  let q := readWord C desk v i m (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.holds.fine, .tail _ h.1.other⟩, by omega⟩)
  let t := subWords ⟨p.1⟩ ⟨q.1⟩ ⟨x⟩
  have is : t.1.toBitVec.toNat + wordOf m.out i.toNat + x.toNat = wordOf n.out i.toNat + 2 ^ 64 * t.2.toBitVec.toNat ∧ t.2.toBitVec.toNat ≤ 1 := by
    have k := subWords_is ⟨p.1⟩ ⟨q.1⟩ ⟨x⟩ h.1.one
    rw [← p.2, ← q.2]; exact k
  have next := h.1.next more t.1.toBitVec is.1 is.2
  ⟨(t.2.toBitVec, P.setNext a i C.bigAt t.1.toBitVec next.1), _, by rw [Pool.setNext_out]; exact next.2⟩

/-- **Take away word by word**, from number `i` on. `x` says if something's missing from the last one, and `k` is how many words the larger number has. -/
def subFrom (C : Counts L) (desk : Erased Word) (a w v i k x : Word) (r left n m s : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Taking C desk.out left.out P.bytes.out a w v r.out n.out m.out s.out i.toNat k.toNat x.toNat R.out ∧ wordsFor n.out ≤ k.toNat ∧ m.out ≤ n.out) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.toNat (n.out - m.out) R.out} :=
  if z : i = k then ⟨P, by
    have t := h.1; rw [z] at t
    exact t.holds.same (t.done h.2.1 h.2.2)⟩
  else
    have more : i.toNat < k.toNat := Nat.lt_of_le_of_ne h.1.upto fun e => z (BitVec.eq_of_toNat_eq e)
    have small := h.1.holds.below; have room := h.1.room
    let t := subTurn C desk a w v i x r left n m s (.mk k.toNat) R P (by rw [Erased.out_mk]; exact ⟨h.1, more⟩)
    subFrom C desk a w v (i + 1) k t.1.1 r left n m (.mk t.2.choose) R t.1.2 (by
      rw [word_next more (by omega)]; have p := t.2.choose_spec; simp only [Erased.out_mk] at p ⊢; exact ⟨p, h.2⟩)
termination_by k.toNat - i.toNat
decreasing_by rw [word_next more (by omega)]; omega

/-! ## Which one is larger? -/

/-- **Math:** x = 0 ⇔ n < m, x = 1 ⇔ n = m, and x = 2 ⇔ n > m -/
def Order (n m : Nat) (x : Word) : Prop := (x = 0 ↔ n < m) ∧ (x = 1 ↔ n = m) ∧ (x = 2 ↔ m < n)

theorem Order.less (h : n < m) : Order n m 0 := ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨nofun, fun e => absurd h (by omega)⟩, ⟨nofun, fun e => absurd h (by omega)⟩⟩
theorem Order.same (h : n = m) : Order n m 1 := ⟨⟨nofun, fun e => absurd h (by omega)⟩, ⟨fun _ => h, fun _ => rfl⟩, ⟨nofun, fun e => absurd h (by omega)⟩⟩
theorem Order.more (h : m < n) : Order n m 2 := ⟨⟨nofun, fun e => absurd h (by omega)⟩, ⟨nofun, fun e => absurd h (by omega)⟩, ⟨fun _ => h, fun _ => rfl⟩⟩

/-- If the words above are the same, the first one that isn't decides. -/
theorem first_word (above : n / 2 ^ (64 * (i + 1)) = m / 2 ^ (64 * (i + 1))) :
    (wordOf n i < wordOf m i → n < m) ∧ (wordOf n i = wordOf m i → n / 2 ^ (64 * i) = m / 2 ^ (64 * i)) := by
  have a := div_word n i; have b := div_word m i
  refine ⟨fun h => Nat.lt_of_not_le fun le => ?_, fun h => by omega⟩
  have := Nat.div_le_div_right (c := 2 ^ (64 * i)) le
  omega

/-- **Compare word by word**, from the highest one down. The words from number `i` on are the same. -/
def orderFrom (C : Counts L) (desk : Erased Word) (w v i : Word) (n m : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : (Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) ∧ i.toNat ≤ 2 ^ 61 ∧ n.out / 2 ^ (64 * i.toNat) = m.out / 2 ^ (64 * i.toNat)) : {x : Word // Order n.out m.out x} :=
  if z : i = 0 then ⟨1, .same (by have := h.2.2; rw [z] at this; simpa using this)⟩
  else
    have pos : 0 < i.toNat := Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
    let j := i - 1
    have hj : i.toNat = j.toNat + 1 := by simp only [j]; rw [BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    let p := readWord C desk w j n R P ⟨⟨h.1.1, h.1.2.1⟩, by have := h.2.1; omega⟩
    let q := readWord C desk v j m R P ⟨⟨h.1.1, h.1.2.2⟩, by have := h.2.1; omega⟩
    have above := h.2.2; have above' := h.2.2.symm
    if same : p.1 = q.1 then orderFrom C desk w v j n m R P ⟨h.1, by have := h.2.1; omega, (first_word (hj ▸ above)).2 (by rw [← p.2, ← q.2, same])⟩
    else if less : p.1.toNat < q.1.toNat then ⟨0, .less ((first_word (hj ▸ above)).1 (by rw [← p.2, ← q.2]; exact less))⟩
    else ⟨2, .more ((first_word (hj ▸ above')).1 (by rw [← p.2, ← q.2]; exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt less) fun e => same (BitVec.eq_of_toNat_eq e.symm)))⟩
termination_by i.toNat
decreasing_by
  show (i - 1).toNat < _
  rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 < _; omega

/-- **Which one is larger?** 0 says that it's the second one, 1 that they're the same, and 2 that it's the first one. -/
def orderNat (C : Counts L) (desk : Erased Word) (w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) : {x : Word // Order n.out m.out x} :=
  let j := countWords C desk w n R P ⟨h.1, h.2.1⟩
  let k := countWords C desk v m R P ⟨h.1, h.2.2⟩
  if same : j.1 = k.1 then orderFrom C desk w v j.1 n m R P ⟨h, by have := j.2; omega, by
    have hk := k.2.1; rw [← same] at hk
    rw [div_wordsFor (Nat.le_of_eq j.2.1.symm), div_wordsFor (Nat.le_of_eq hk.symm)]⟩
  else if less : j.1.toNat < k.1.toNat then ⟨0, .less (Nat.lt_of_not_le fun le => by have := wordsFor_mono le; have := j.2.1; have := k.2.1; omega)⟩
  else ⟨2, .more (Nat.lt_of_not_le fun le => by
    have := wordsFor_mono le; have := j.2.1; have := k.2.1; exact same (BitVec.eq_of_toNat_eq (by omega)))⟩

/-- **`n < m`**, for a pool. -/
def lessNat (C : Counts L) (desk : Erased Word) (w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) : {b : Bool // b = true ↔ n.out < m.out} :=
  let x := orderNat C desk w v n m R P h
  if z : x.1 = 0 then ⟨true, by simpa using x.2.1.1 z⟩ else ⟨false, by simpa using fun k => z (x.2.1.2 k)⟩

/-- **`n = m`**, for a pool. -/
def sameNat (C : Counts L) (desk : Erased Word) (w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) : {b : Bool // b = true ↔ n.out = m.out} :=
  let x := orderNat C desk w v n m R P h
  if z : x.1 = 1 then ⟨true, by simpa using x.2.2.1.1 z⟩ else ⟨false, by simpa using fun k => z (x.2.2.1.2 k)⟩

end LeanLean
