import LeanLean.Compiler.Arm.Straight
import LeanLean.Compiler.Code

/-! # Layer 5: what `Code.lean` needs of Arm

Here are the instructions that Arm uses for each of the small things that the compiler does, and the proofs that they do them. The compiler itself, and the proof that it's right, are
in `Code.lean`. -/

namespace LeanLean.Arm
open Compile

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-! ## Registers -/

/-- Number `d` of the registers to work in: `x9` to `x15`, which Arm's rules leave free. None of them ever has an argument in it, so it doesn't matter how many of those there are. -/
def work (_ d : Nat) : Reg := BitVec.ofNat 5 (9 + d)

/-- An argument has at most eight numbers in registers. They can stay there, because the registers to work in are other ones. `mov` and `movk` together have room for 32 bits. `strb` and `ldrb` have room for 12, and so have `str` and `ldr`, but those count in
eights. What's left over after a division takes two instructions, and a register for what goes from one to the other. -/
abbrev limits : Limits where
  args   := 8
  stay   := 8
  above  := 0
  number := 2 ^ 32
  offset := 4096
  wide i := i % 8 = 0 ∧ i < 32768
  room _ := 7
  extra
    | .mod, _ => 1
    | _, _ => 0
  inside op v := match op.easier v with
    | (.add, v) | (.sub, v) => v < 4096
    | (.and, v) => v + 1 = 2 ^ (v + 1).log2 ∧ 0 < v ∧ v < 2 ^ 64
    | (.shl, v) | (.shr, v) => v < 64
    | _ => false
  compares := (· < 4096)

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`. -/
def rank (_ : Nat) (q : Reg) : Nat := if 9 ≤ q.toNat ∧ q.toNat ≤ 15 then q.toNat - 8 else 0

/-- A function may use this register for itself. -/
def Own (q : Reg) : Prop := q ≠ 31 ∧ q ∉ theirs
instance (q : Reg) : Decidable (Own q) := by unfold Own; infer_instance

theorem rank_work (n : Nat) : ∀ d < 7, rank n (work n d) = d + 1 := show ∀ d < 7, rank 0 (work 0 d) = d + 1 by decide
theorem rank_param (n : Nat) : ∀ i < 8, rank n (param i) = 0 := show ∀ i < 8, rank 0 (param i) = 0 by decide
theorem work_own (n : Nat) : ∀ d < 7, Own (work n d) := show ∀ d < 7, Own (work 0 d) by decide
theorem param_own : ∀ i < 8, Own (param i) := by decide
theorem param_ne : ∀ i < 8, ∀ j < 8, i ≠ j → param i ≠ param j := by decide

/-! ## Numbers -/

/-- Put a number in a register: the lower 16 bits, and then the higher ones if there are any. -/
def num (d : Reg) (v : Nat) : List Instr :=
  .mov d (BitVec.ofNat 16 v) :: if v < 65536 then [] else [.movk d (BitVec.ofNat 16 (v / 65536))]

/-- For a register that a function may use, number 31 doesn't matter. -/
theorem base_is {c : Core} {b : Reg} (own : Own b) : c.base b = c.get b := by simp only [Core.base, Core.get, own.1, ite_false]
theorem setBase_is {c : Core} {d : Reg} {v : Word} (own : Own d) : c.setBase d v = c.set d v := ite_eq_right own.1

/-- What it takes to be quiet, one instruction at a time. -/
theorem quiet_one {i : Instr} (h : match i with | .add d .. | .mov d _ | .movk d _ | .sub d .. | .uxtb d _ | .mul d .. | .udiv d .. | .msub d .. | .and d .. | .orr d .. | .eor d .. | .mvn d _ | .lsl d .. | .lsr d .. | .addNum d .. | .subNum d .. | .ubfm d .. => Own d | .cmp .. | .cmpNum .. => True | _ => False) : asChip.Quiet i := by
  have keep {c : Core} {d q : Reg} {v : Word} (h : Own d) (hq : q ∈ theirs) : (c.set d v).get q = c.get q := set_other _ _ (by rintro rfl; exact h.2 hq)
  cases i <;> first
    | exact h.elim
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => set_sp .., fun _ _ _ hq => keep h hq⟩, fun _ _ => id, fun _ _ => id⟩
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => (congrArg Core.sp (setBase_is h)).trans (set_sp ..), fun _ _ _ hq => (congrArg (Core.get · _) (setBase_is h)).trans (keep h hq)⟩,
        fun _ _ => id, fun _ _ => id⟩
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id, fun _ _ => id⟩

theorem makes_one {i : Instr} {s : Core × Mem 64} {d : Reg} {v : Word} (own : Own d) (q : asChip.Quiet i) (h : (s.1.exec s.2 i).1.get = (s.1.set d v).get) :
    asChip.Makes [i] s d v where
  calm := q.calm s
  has := (congrFun h d).trans (set_same _ _ own.1)
  same p hp := (congrFun h p).trans (set_other _ _ hp)

theorem move_right {d a : Reg} (own : Own d) (s : Core × Mem 64) : asChip.Makes [.add d a 31] s d (s.1.get a) :=
  makes_one own (quiet_one own) (congrArg (fun w => (s.1.set d w).get) (BitVec.add_zero _))

theorem num_right {d : Reg} {v : Nat} (own : Own d) (small : v < 2 ^ 32) (s : Core × Mem 64) : asChip.Makes (num d v) s d (BitVec.ofNat 64 v) := by
  have first : asChip.Makes [.mov d (BitVec.ofNat 16 v)] s d ((BitVec.ofNat 16 v).setWidth 64) := makes_one own (quiet_one own) rfl
  unfold num; split
  · rename_i h
    rwa [show (BitVec.ofNat 16 v).setWidth 64 = BitVec.ofNat 64 v by apply BitVec.eq_of_toNat_eq; simp; omega] at first
  · have second := makes_one (s := asChip.run s [.mov d (BitVec.ofNat 16 v)]) own (quiet_one (i := .movk d (BitVec.ofNat 16 (v / 65536))) own) rfl
    refine ⟨first.calm.append second.calm, second.has.trans ?_, fun q hq => (second.same q hq).trans (first.same q hq)⟩
    · rw [show (asChip.run s [.mov d (BitVec.ofNat 16 v)]).1.get d = (BitVec.ofNat 16 v).setWidth 64 from first.has]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show v % 2 ^ 16 % 2 ^ 64 / 2 ^ 32 % 2 ^ 32 = 0 by omega, Nat.zero_mul, Nat.zero_or, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
      omega

/-- **Math:** t := op(a, b)

**English:** put what comes out of `a` and `b` in `t`. Dividing by 0 gives 0 on Arm, and so it does in Lean. There's no instruction for what's left over, so that's a - ⌊a / b⌋ · b, and it's `a`
if `b` is 0, which is right too. In between, ⌊a / b⌋ is in `q`. -/
def two (t q a b : Reg) : Op → List Instr
  | .add => [.add t a b]
  | .sub => [.sub t a b]
  | .mul => [.mul t a b]
  | .div => [.udiv t a b]
  | .mod => [.udiv q a b, .msub t q b a]
  | .and => [.and t a b]
  | .or  => [.orr t a b]
  | .xor => [.eor t a b]
  | .shl => [.lsl t a b]
  | .shr => [.lsr t a b]

theorem left_over (a b : Word) : a - a / b * b = a % b := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.div_add_mod a.toNat b.toNat
  have l := Nat.mul_div_le a.toNat b.toNat
  have := a.isLt
  rw [Nat.mul_comm] at h l
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, Nat.mod_eq_of_lt (by omega : a.toNat / b.toNat * b.toNat < 2 ^ 64)]
  omega

theorem two_right {op : Op} {t q a b : Reg} (own : Own t) (spare : op = .mod → Own q ∧ a ≠ q ∧ b ≠ q) (s : Core × Mem 64) :
    asChip.Calm s (two t q a b op) ∧ (asChip.run s (two t q a b op)).1.get t = op.eval (s.1.get a) (s.1.get b) ∧
      ∀ p, p ≠ t → (op = .mod → p ≠ q) → (asChip.run s (two t q a b op)).1.get p = s.1.get p := by
  have one {i : Instr} {v : Word} (h : asChip.Makes [i] s t v) : asChip.Calm s [i] ∧ (asChip.run s [i]).1.get t = v ∧ ∀ p, p ≠ t → (op = .mod → p ≠ q) → (asChip.run s [i]).1.get p = s.1.get p :=
    ⟨h.calm, h.has, fun p hp _ => h.same p hp⟩
  have six (v w : Word) : v <<< (w % 64) = v <<< (w.toNat % 64) := by rw [BitVec.shiftLeft_eq', BitVec.toNat_umod]; rfl
  have six' (v w : Word) : v >>> (w % 64) = v >>> (w.toNat % 64) := by rw [BitVec.ushiftRight_eq', BitVec.toNat_umod]; rfl
  cases op with
  | mod =>
    obtain ⟨ownq, aq, bq⟩ := spare rfl
    obtain ⟨c, v, k⟩ := makes_one (s := s) (i := .udiv q a b) (v := s.1.get a / s.1.get b) ownq (quiet_one ownq) rfl
    obtain ⟨c', v', k'⟩ := makes_one (s := asChip.run s [.udiv q a b]) (i := .msub t q b a) own (quiet_one own) rfl
    refine ⟨c.append c', v'.trans ?_, fun p hp hq => (k' p hp).trans (k p (hq rfl))⟩
    rw [show Core.get _ q = _ from v, show Core.get _ a = _ from k a aq, show Core.get _ b = _ from k b bq]
    exact left_over ..
  | shl => exact one (makes_one own (quiet_one own) (by rw [Op.eval, six]; rfl))
  | shr => exact one (makes_one own (quiet_one own) (by rw [Op.eval, six']; rfl))
  | _ => exact one (makes_one own (quiet_one own) rfl)

theorem short_right {k : Nat} (h : k < 4096) : (BitVec.ofNat 12 k).setWidth 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- **Math:** d := op(a, v)

**English:** the same as `two`, with a number `v` that's inside of the instruction, if there is one for that. -/
def with_ : Op × Nat → Option (Reg → Reg → List Instr)
  | (.add, v) => if v < 4096 then some fun d a => [.addNum d a (BitVec.ofNat 12 v)] else none
  | (.sub, v) => if v < 4096 then some fun d a => [.subNum d a (BitVec.ofNat 12 v)] else none
  | (.and, v) => if v + 1 = 2 ^ (v + 1).log2 ∧ 0 < v ∧ v < 2 ^ 64 then some fun d a => [.ubfm d a 0 (BitVec.ofNat 6 ((v + 1).log2 - 1))] else none
  | (.shl, v) => if v < 64 then some fun d a => [.ubfm d a (BitVec.ofNat 6 (64 - v)) (BitVec.ofNat 6 (63 - v))] else none
  | (.shr, v) => if v < 64 then some fun d a => [.ubfm d a (BitVec.ofNat 6 v) 63] else none
  | _ => none

/-- There's a way for just the ones that `limits` says there is. -/
theorem with_some {op : Op} {v : Nat} (h : limits.inside op v = true) : (with_ (op.easier v)).isSome = true := by
  revert h
  show (match op.easier v with
    | (.add, v) | (.sub, v) => decide (v < 4096)
    | (.and, v) => decide (v + 1 = 2 ^ (v + 1).log2 ∧ 0 < v ∧ v < 2 ^ 64)
    | (.shl, v) | (.shr, v) => decide (v < 64)
    | _ => false) = true → _
  rcases op.easier v with ⟨op, v⟩
  cases op
  case and => intro h; rw [with_, ite_eq_left (of_decide_eq_true h)]; rfl
  all_goals simp +contextual [with_]

theorem with_right {o : Op × Nat} {f : Reg → Reg → List Instr} (h : with_ o = some f) {d a : Reg} (own : Own d) (own' : Own a) (s : Core × Mem 64) :
    asChip.Makes (f d a) s d (o.1.eval (s.1.get a) (BitVec.ofNat 64 o.2)) := by
  obtain ⟨op, v⟩ := o
  have x := (s.1.get a).isLt
  have num {v : Nat} (h : v < 64) : (BitVec.ofNat 64 v % 64#64).toNat = v := by rw [BitVec.toNat_umod, BitVec.toNat_ofNat]; show v % 2 ^ 64 % 64 = v; omega
  have six {v : Nat} (h : v < 64) : (BitVec.ofNat 6 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
  cases op <;> simp only [with_, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case add =>
    obtain ⟨h, rfl⟩ := h
    exact makes_one own (quiet_one own) ((congrArg Core.get (setBase_is own)).trans (by rw [base_is own', short_right h]; rfl))
  case sub =>
    obtain ⟨h, rfl⟩ := h
    exact makes_one own (quiet_one own) ((congrArg Core.get (setBase_is own)).trans (by rw [base_is own', short_right h]; rfl))
  case and =>
    obtain ⟨⟨e, pos, h⟩, rfl⟩ := h
    generalize (v + 1).log2 = k at *
    have k0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; omega
    have k64 : k ≤ 64 := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 (by omega)
    refine makes_one own (quiet_one own) (congrArg (fun w => (s.1.set d w).get) (BitVec.eq_of_toNat_eq ?_))
    show (field (s.1.get a) 0 (BitVec.ofNat 6 (k - 1))).toNat = (s.1.get a &&& BitVec.ofNat 64 v).toNat
    simp only [field, six (show k - 1 < 64 by omega)]
    rw [ite_eq_left (show (0 : BitVec 6).toNat ≤ k - 1 from Nat.zero_le _), BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, show v = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
      show k - 1 + 1 = k by omega]
    show _ % 2 ^ k / 2 ^ 0 % 2 ^ 64 = _
    rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x)]
  case shl =>
    obtain ⟨h, rfl⟩ := h
    refine makes_one own (quiet_one own) (congrArg (fun w => (s.1.set d w).get) (BitVec.eq_of_toNat_eq ?_))
    show (field (s.1.get a) (BitVec.ofNat 6 (64 - v)) (BitVec.ofNat 6 (63 - v))).toNat = (s.1.get a <<< (BitVec.ofNat 64 v % 64#64)).toNat
    rw [BitVec.shiftLeft_eq', num h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [field, six (show 63 - v < 64 by omega)]
    rw [BitVec.toNat_ofNat, show 63 - v + 1 = 64 - v by omega]
    by_cases v0 : v = 0
    · subst v0
      rw [BitVec.toNat_ofNat, ite_eq_left (by decide)]
      show _ % 2 ^ 64 / 2 ^ 0 % 2 ^ 64 = _ * 2 ^ 0 % 2 ^ 64
      rw [Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_mod]
    · rw [six (by omega), ite_eq_right (by omega), show 64 - (64 - v) = v by omega, ← Nat.mul_mod_mul_right, ← Nat.pow_add, show 64 - v + v = 64 by omega, Nat.mod_mod]
  case shr =>
    obtain ⟨h, rfl⟩ := h
    refine makes_one own (quiet_one own) (congrArg (fun w => (s.1.set d w).get) (BitVec.eq_of_toNat_eq ?_))
    show (field (s.1.get a) (BitVec.ofNat 6 v) 63).toNat = (s.1.get a >>> (BitVec.ofNat 64 v % 64#64)).toNat
    rw [BitVec.ushiftRight_eq', num h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [field, six h]
    rw [ite_eq_left (show v ≤ (63 : BitVec 6).toNat from Nat.le_of_lt_succ h), BitVec.toNat_ofNat]
    show _ % 2 ^ 64 / _ % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x)]

theorem wide_right {i : Nat} (h : limits.wide i = true) : (BitVec.ofNat 12 (i / 8) ++ 0#3).setWidth 64 = BitVec.ofNat 64 i := by
  have h := of_decide_eq_true h
  rw [slot (by omega), show 8 * (i / 8) = i by omega]

/-- What it takes for an instruction that loads or stores to be plain. -/
theorem plain_one {i : Instr} (h : match i with | .ldrb d b _ | .ldr d b _ => Own d ∧ Own b | .strb _ b _ | .str _ b _ => Own b | _ => False) : asChip.Plain i := by
  have keep {c : Core} {d q : Reg} {v : Word} (h : Own d) (hq : q ∈ theirs) : (c.set d v).get q = c.get q := set_other _ _ (by rintro rfl; exact h.2 hq)
  cases i <;> first
    | exact h.elim
    | exact ⟨fun _ e => (h.2.1 e).elim, fun _ _ => rfl, fun _ _ => set_sp .., fun _ _ _ hq => keep h.1 hq⟩
    | exact ⟨fun _ e => (h.1 e).elim, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

abbrev numbers : Numbers where
  toChip := asChip
  limits := limits
  param  := param
  work   := work
  rank   := rank
  Own    := Own
  num    := num
  move d a  := [.add d a 31]
  low d a   := [.uxtb d a]
  not d a   := [.mvn d a]
  fixed op v := with_ (op.easier v)
  two op _ n d t a b := two (work n d) (work n t) a b op
  load d b i := .ldrb d b (BitVec.ofNat 12 i)
  store b i v := .strb v b (BitVec.ofNat 12 i)
  loadWord d b i := .ldr d b (BitVec.ofNat 12 (i / 8))
  storeWord b i v := .str v b (BitVec.ofNat 12 (i / 8))
  loadSp d j := .ldr d 31 (BitVec.ofNat 12 j)
  storeSp j q := .str q 31 (BitVec.ofNat 12 j)
  down k := .down (BitVec.ofNat 12 (8 * k))
  up k   := .up (BitVec.ofNat 12 (8 * k))
  level w := w.toNat % 16 = 0
  rank_work n _  := rank_work n
  rank_param n few i h := rank_param n i (Nat.lt_of_lt_of_le h few)
  work_own n _   := work_own n
  param_own  := param_own
  param_ne   := param_ne
  number_le  := by decide
  num_right own small s := num_right own small s
  move_right := move_right
  low_right own _ := makes_one own (quiet_one own) rfl
  not_right own _ := makes_one own (quiet_one own) rfl
  inside_right := with_some
  fixed_right h small _ _ own own' s := by rw [← Op.easier_right (Nat.lt_trans small (by decide))]; exact with_right h own own' s
  two_right {op _ n d t a b} _ lt _ enough _ ra _ rb _ s _ := by
    have enough : t + limits.extra op _ ≤ 7 := enough
    have hd : d < 7 := by omega
    obtain ⟨c, v, k⟩ := two_right (op := op) (q := work n t) (a := a) (b := b) (work_own n d hd) (fun e => by
      subst e
      have ht : t < 7 := by change t + 1 ≤ 7 at enough; omega
      have ne {q : Reg} (h : rank n q ≤ t) : q ≠ work n t := by rintro rfl; rw [rank_work n t ht] at h; omega
      exact ⟨work_own n t ht, ne (by omega), ne rb⟩) s
    refine ⟨c, v, fun q hq => k q (by rintro rfl; rw [rank_work n d hd] at hq; omega) fun e => ?_⟩
    subst e; rintro rfl
    rw [rank_work n t (by change t + 1 ≤ 7 at enough; omega)] at hq; omega
  load_right {d b i} own ownb near := ⟨plain_one ⟨own, ownb⟩, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near, base_is ownb], fun c m => by
      refine ⟨(set_same _ _ own.1).trans ?_, fun q hq => set_other _ _ hq⟩
      rw [short_right near, base_is ownb]⟩
  store_right {b i v} ownb near := ⟨plain_one ownb, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near, base_is ownb], fun c m => ⟨fun _ => rfl, by
      show (fun a => if a = _ + _ then _ else _) = _; rw [short_right near, base_is ownb]⟩⟩
  loadWord_right {d b i} own ownb near := ⟨plain_one ⟨own, ownb⟩, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [wide_right near, base_is ownb], fun c m => by
      refine ⟨(set_same _ _ own.1).trans ?_, fun q hq => set_other _ _ hq⟩
      rw [wide_right near, base_is ownb]⟩
  storeWord_right {b i v} ownb near := ⟨plain_one ownb, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [wide_right near, base_is ownb], fun c m => ⟨fun _ => rfl, by
      show putWord _ (_ + _) _ = _; rw [wide_right near, base_is ownb]⟩⟩
  loadSp_right {d j c} own near level := by
    have e : c.sp + (BitVec.ofNat 12 j ++ 0#3).setWidth 64 = c.sp + BitVec.ofNat 64 (8 * j) := by rw [slot (by omega)]
    exact ⟨fun _ => level, fun _ => id, fun a h => by rw [← e]; exact h, fun m => ⟨rfl, set_sp .., (set_same _ _ own.1).trans (congrArg (wordAt m) e), fun q hq => set_other _ _ hq⟩⟩
  storeSp_right {j q c} near level := by
    have e : c.sp + (BitVec.ofNat 12 j ++ 0#3).setWidth 64 = c.sp + BitVec.ofNat 64 (8 * j) := by rw [slot (by omega)]
    exact ⟨fun _ => level, fun _ => id, fun a h => by rw [← e]; exact h, fun m => ⟨rfl, rfl, fun _ => rfl, congrArg (putWord m · _) e⟩⟩
  down_right {k c} near := by
    have e : (BitVec.ofNat 12 (8 * k)).setWidth 64 = BitVec.ofNat 64 (8 * k) := short_right (by omega)
    exact ⟨trivial, fun _ => id, fun _ => id, fun m => ⟨rfl, congrArg (c.sp - ·) e, fun _ _ => rfl⟩⟩
  up_right {k c} near := by
    have e : (BitVec.ofNat 12 (8 * k)).setWidth 64 = BitVec.ofNat 64 (8 * k) := short_right (by omega)
    exact ⟨trivial, fun _ => id, fun _ => id, fun m => ⟨rfl, congrArg (c.sp + ·) e, fun _ _ => rfl⟩⟩
  own_theirs h := h.2

/-! What `Code.lean` proves about numbers, in the words of this chip. -/

abbrev code (z n : Nat) (e : Num) (d : Nat) : List Instr := numbers.code z n e d
abbrev reg (n : Nat) (e : Num) (d : Nat) : Reg := numbers.reg n e d
abbrev Has (n w : Nat) (base : Word) (xs : List Word) (s : Core × Mem 64) : Prop := numbers.Has n w base xs s
abbrev HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : Core) : Prop := numbers.HasGot n gs g c

theorem Has.keep {n w : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {s s' : Core × Mem 64} {d : Nat} (has : Has n w base xs s) (mem : s'.2 = s.2) (same : ∀ q, rank n q ≤ d → s'.1.get q = s.1.get q) :
    Has n w base xs s' := Numbers.Has.keep (N := numbers) few has mem same
theorem HasGot.keep {n : Nat} (few : n ≤ 8) {gs : List (Got 64)} {g d : Nat} (le : g ≤ 7) (le' : g ≤ d) {c c' : Core} (got : HasGot n gs g c)
    (same : ∀ q, rank n q ≤ d → c'.get q = c.get q) : HasGot n gs g c' := Numbers.HasGot.keep (N := numbers) few le le' got same
theorem rank_ne {n d : Nat} (few : n ≤ 8) (hd : d < 7) {q : Reg} (hq : rank n q ≤ d) : q ≠ work n d := Numbers.rank_ne (N := numbers) few hd hq
theorem code_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem 64)
    (far : z + w ≤ 512) (at_ : s.1.sp + BitVec.ofNat 64 (8 * z) = base) (level : s.1.sp.toNat % 16 = 0)
    (le : g ≤ 7) (lo : g ≤ d) (hi : 0 < room → d + room ≤ 7) (ok : e.ok limits n w g room = true) (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Peeks (row base (8 * w)) s (code z n e d) ∧ (asChip.run s (code z n e d)).1.get (reg n e d) = e.eval xs gs ∧ rank n (reg n e d) ≤ d + 1 ∧
      ∀ q, rank n q ≤ d → (asChip.run s (code z n e d)).1.get q = s.1.get q := Numbers.code_right (N := numbers) few e d room s far at_ level le lo hi ok has got

/-- Work a number out, and put it in register `t`. The other registers that this uses are the ones from `work n d` on. -/
def into (z n d : Nat) (t : Reg) : Num → List Instr
  | .arg i => if i < 8 then (if param i = t then [] else [.add t (param i) 31]) else [.ldr t 31 (BitVec.ofNat 12 (z + (i - 8)))]
  | .got k => [.add t (work n k) 31]
  | .lit v => num t v
  | .two op a b =>
    match numbers.brief op b with
    | some f => code z n a d ++ f t (reg n a d)
    | none => code z n a d ++ code z n b (d + 1) ++ two t (work n (d + 1 + b.takes limits)) (reg n a d) (reg n b (d + 1)) op
  | .byte a => code z n a d ++ [.uxtb t (reg n a d)]
  | .not a => code z n a d ++ [.mvn t (reg n a d)]

theorem into_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {gs : List (Got 64)} {g : Nat} {t : Reg} (own : Own t) (e : Num) (d room : Nat) (s : Core × Mem 64)
    (far : z + w ≤ 512) (at_ : s.1.sp + BitVec.ofNat 64 (8 * z) = base) (level : s.1.sp.toNat % 16 = 0) (le : g ≤ 7) (lo : g ≤ d) (hi : 0 < room → d + room ≤ 7) (ok : e.ok limits n w g room = true) (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Peeks (row base (8 * w)) s (into z n d t e) ∧ (asChip.run s (into z n d t e)).1.get t = e.eval xs gs ∧
      ∀ q, rank n q ≤ d → q ≠ t → (asChip.run s (into z n d t e)).1.get q = s.1.get q := by
  cases e with
  | arg i =>
    simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h8 : i < 8
    · have v := has.regs i (by omega)
      rw [into, ite_eq_left h8]; split
      · subst t; exact ⟨Chip.calm_nil.peeks, v, fun _ _ _ => rfl⟩
      · obtain ⟨q, h, k⟩ := move_right (a := param i) own s
        exact ⟨q.peeks, h.trans v, fun q _ ne => k q ne⟩
    · obtain ⟨able, none_, looks, does⟩ := numbers.loadSp_right (d := t) (j := z + (i - 8)) (c := s.1) own (by omega) level
      obtain ⟨pc, sp, v, k⟩ := does s.2
      rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, show numbers.sp s.1 = s.1.sp from rfl, at_] at looks v
      rw [into, ite_eq_right h8]
      refine ⟨⟨⟨⟨⟨able, pc⟩, trivial⟩, sp, fun q hq => k q fun e => own.2 (e ▸ hq)⟩, fun a l => ?_, fun a l => l.elim (none_ a) id⟩, ?_, fun q _ hq => k q hq⟩
      · have l := looks a (l.elim id False.elim)
        have := a.isLt; have := base.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at l ⊢; omega
      · refine v.trans ((has.put _ (by omega)).trans ?_)
        rw [Num.eval, show limits.args + (i - 8) = i by show 8 + _ = _; omega]
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    obtain ⟨q, h, k'⟩ := move_right (a := work n k) own s
    exact ⟨q.peeks, h.trans (got k hk), fun q _ ne => k' q ne⟩
  | lit v =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨q, h, k⟩ := num_right own ok.1 s
    exact ⟨q.peeks, h, fun q _ ne => k q ne⟩
  | two op a b =>
    simp only [Num.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨r1, oka⟩, okb⟩ := ok
    obtain ⟨small, okb⟩ := Numbers.second_ok (N := numbers) (k := 1 + b.takes limits + limits.extra op b.sure) (okb.imp_right fun h => ⟨h.1, Nat.le_trans h.2 (by omega)⟩)
    have hd := hi (by omega)
    obtain ⟨qa, va, ra, ka⟩ := code_right few a d room s far at_ level le lo hi oka has got
    rw [into]; split
    · next f h =>
      obtain ⟨ql, vl, kl⟩ := Numbers.brief_right (N := numbers) h small own (Numbers.reg_rank (N := numbers) few le lo hi a oka).1 xs gs (asChip.run s (code z n a d))
      refine ⟨qa.append ql.peeks, ?_, fun q hq ne => ?_⟩
      · rw [asChip.run_append]; exact vl.trans (by rw [Num.eval, ← va])
      · rw [asChip.run_append]; exact (kl q ne).trans (ka q hq)
    obtain ⟨okb, enough⟩ := okb (by assumption)
    obtain ⟨qb, vb, -, kb⟩ := code_right few b (d + 1) (room - 1) (asChip.run s (code z n a d)) far (by rw [show (asChip.run s (code z n a d)).1.sp = _ from qa.sp]; exact at_) (by rw [show (asChip.run s (code z n a d)).1.sp = _ from qa.sp]; exact level) le (by omega) (by omega) okb (has.keep few qa.mem ka) (got.keep few le lo ka)
    have rb := Numbers.reg_takes (N := numbers) (room := room - 1) few le (Nat.le_succ_of_le lo) (fun _ => show d + 1 + (room - 1) ≤ 7 by omega) b okb
    have spare : op = .mod → d + 1 + b.takes limits < 7 := by rintro rfl; have : 1 + b.takes limits + 1 ≤ room - 1 + 1 := enough; omega
    obtain ⟨ql, vl, kl⟩ := two_right (op := op) (q := work n (d + 1 + b.takes limits)) (a := reg n a d) (b := reg n b (d + 1)) own (fun e => by
      have ht := spare e
      have ne {q : Reg} (h : rank n q ≤ d + 1 + b.takes limits) : q ≠ work n (d + 1 + b.takes limits) := by rintro rfl; rw [rank_work _ _ ht] at h; omega
      exact ⟨work_own _ _ ht, ne (Nat.le_trans ra (by omega)), ne rb⟩) (asChip.run (asChip.run s (code z n a d)) (code z n b (d + 1)))
    refine ⟨(qa.append qb).append (by rw [asChip.run_append]; exact ql.peeks), ?_, fun q hq ne => ?_⟩
    · rw [asChip.run_append, asChip.run_append]
      exact vl.trans (by rw [vb, show Core.get _ (reg n a d) = _ from (kb _ ra).trans va, Num.eval])
    · rw [asChip.run_append, asChip.run_append]
      refine (kl q ne fun e => ?_).trans ((kb q (by omega)).trans (ka q hq))
      rintro rfl; rw [rank_work _ _ (spare e)] at hq; omega
  | not a =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, va, -, ka⟩ := code_right few a d room s far at_ level le lo hi ok.2 has got
    obtain ⟨ql, vl, kl⟩ := makes_one (s := asChip.run s (code z n a d)) (i := .mvn t (reg n a d)) own (quiet_one own) rfl
    refine ⟨qa.append ql.peeks, ?_, fun q hq ne => ?_⟩
    · rw [into, asChip.run_append]; exact vl.trans (by rw [Num.eval, ← va])
    · rw [into, asChip.run_append]; exact (kl q ne).trans (ka q hq)
  | byte a =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, va, -, ka⟩ := code_right few a d room s far at_ level le lo hi ok.2 has got
    obtain ⟨ql, vl, kl⟩ := makes_one (s := asChip.run s (code z n a d)) (i := .uxtb t (reg n a d)) own (quiet_one own) rfl
    refine ⟨qa.append ql.peeks, ?_, fun q hq ne => ?_⟩
    · rw [into, asChip.run_append]; exact vl.trans (by rw [Num.eval, ← va])
    · rw [into, asChip.run_append]; exact (kl q ne).trans (ka q hq)

/-! ## Around a call -/

/-- What has to survive a call: the address to go back to, the argument, and everything that the function got so far. Any function may use those registers for itself. -/
def saved (n g : Nat) : List Reg := 30 :: ((List.range n).map param ++ (List.range g).map (work n))

/-- How many numbers for the other function go over the stack. -/
def spill (args : List Num) : Nat := if args.length ≤ 2 then 0 else args.length

/-- How many boxes of the stack that takes, in eights. It's always an even number of those, so that `sp` stays at a multiple of 16. -/
def slots (n g : Nat) (args : List Num) : Nat := (n + g + spill args + 2) / 2 * 2

/-- Work out some numbers, and put each of them on the stack, from `sp + 8k` on. -/
def spills (z n g : Nat) : Nat → List Num → List Instr
  | _, [] => []
  | k, a :: as => code z n a g ++ .str (reg n a g) 31 (BitVec.ofNat 12 k) :: spills z n g (k + 1) as

/-- Two numbers go to `x0` and `x1`. The second one is worked out before the first one goes to `x0`, because it may need what's in there. -/
def pair (z n g : Nat) (a b : Num) : List Instr :=
  code z n a g ++ ([.add (work n g) (reg n a g) 31] ++ (into z n (g + 1) 1 b ++ [.add 0 (work n g) 31]))

/-- Put the numbers for another function where it looks for them. With more than two, they all go over the stack: the registers where they have to go may be in use until the last one is
worked out. The ones that there are no registers for are the lowest ones there, and that's where they stay. `z` is how many eights the function took for the call, so that much further up is what it had on the stack before. -/
def argCode (z n g : Nat) : List Num → List Instr
  | [] => []
  | [a] => into z n g 0 a
  | [a, b] => pair z n g a b
  | args => spills z n g 0 (args.drop 8 ++ args.take 8) ++ gets ((List.range (min args.length 8)).map param) (args.length - 8)

/-- What comes before a call: make room on the stack, save the registers at the top of that, and get the argument ready. -/
def before (n g : Nat) (args : List Num) : List Instr :=
  .down (BitVec.ofNat 12 (8 * slots n g args)) :: (puts (saved n g).reverse (slots n g args - (saved n g).length) ++ argCode (slots n g args) n g args)

/-- Put the answer in the next free registers, or as much of it as anybody needs. -/
def keep (n g kept : Nat) : List Instr := (if 1 ≤ kept then [.add (work n g) 0 31] else []) ++ if 2 ≤ kept then [.add (work n (g + 1)) 1 31] else []

/-- What comes after a call: keep the answer, and get the others back. -/
def behind (n g : Nat) (args : List Num) (kept : Nat) : List Instr :=
  keep n g kept ++ (gets (saved n g).reverse (slots n g args - (saved n g).length) ++ [.up (BitVec.ofNat 12 (8 * slots n g args))])

theorem saved_length (n g : Nat) : (saved n g).length = n + g + 1 := by simp [saved]
theorem slots_facts {n g : Nat} {args : List Num} (hn : n ≤ 8) (hg : g < 7) (ha : args.length ≤ mostArgs) :
    slots n g args ≤ 144 ∧ slots n g args % 2 = 0 ∧ (saved n g).length + spill args ≤ slots n g args := by
  have p128 : args.length ≤ 128 := ha
  have : spill args ≤ 128 := by rw [spill]; split <;> omega
  rw [saved_length, slots]; omega

/-- Two numbers go where a function looks for them. -/
theorem pair_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {gs : List (Got 64)} {g : Nat} (a b : Num) (s : Core × Mem 64) (far : z + w ≤ 512) (at_ : s.1.sp + BitVec.ofNat 64 (8 * z) = base) (level : s.1.sp.toNat % 16 = 0) (lt : g < 7)
    (oka : a.ok limits n w g (7 - g - 1) = true) (okb : b.ok limits n w g (7 - g - 1) = true) (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Peeks (row base (8 * w)) s (pair z n g a b) ∧ (asChip.run s (pair z n g a b)).1.get 0 = a.eval xs gs ∧ (asChip.run s (pair z n g a b)).1.get 1 = b.eval xs gs := by
  obtain ⟨qa, va, -, ka⟩ := code_right few a g (7 - g - 1) s far at_ level (by omega) (Nat.le_refl _) (by omega) oka has got
  let s₁ := asChip.run s (code z n a g)
  obtain ⟨qc, c1, c2⟩ := move_right (a := reg n a g) (work_own n g lt) s₁
  let s₂ := asChip.run s₁ [.add (work n g) (reg n a g) 31]
  have k₂ : ∀ q, rank n q ≤ g → s₂.1.get q = s.1.get q := fun q hq => (c2 q (rank_ne few lt hq)).trans (ka q hq)
  obtain ⟨qb, vb, kb⟩ := into_right few (by decide : Own 1) b (g + 1) (7 - g - 1) s₂ far (by rw [show s₂.1.sp = _ from qc.sp.trans qa.sp]; exact at_) (by rw [show s₂.1.sp = _ from qc.sp.trans qa.sp]; exact level) (by omega) (by omega) (by omega) okb (has.keep few (qc.mem.trans qa.mem) k₂) (got.keep few (by omega) (Nat.le_refl _) k₂)
  let s₃ := asChip.run s₂ (into z n (g + 1) 1 b)
  obtain ⟨qe, e1, e2⟩ := move_right (a := work n g) (by decide : Own 0) s₃
  have all : asChip.run s (pair z n g a b) = asChip.run s₃ [.add 0 (work n g) 31] := by simp only [pair, asChip.run_append]; rfl
  refine ⟨qa.append (qc.peeks.append (qb.append qe.peeks)), ?_, ?_⟩
  · have ne : ∀ d < 7, work n d ≠ 1 := show ∀ d < 7, work 0 d ≠ 1 by decide
    rw [all]
    exact e1.trans ((kb _ (by rw [rank_work _ g lt]; exact Nat.le_refl _) (ne g lt)).trans (c1.trans va))
  · rw [all]; exact (e2 1 (by decide)).trans vb

/-- Work out some numbers, and put them on the stack one after the other. -/
theorem spills_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {gs : List (Got 64)} {g : Nat} (args : List Num) (k : Nat) (s : Core × Mem 64) (far : z + w ≤ 512) (at_ : s.1.sp + BitVec.ofNat 64 (8 * z) = base) (under : k + args.length ≤ z) (lt : g < 7)
    (ok : args.all (·.ok limits n w g (7 - g - 1)) = true) (has : Has n w base xs s) (got : HasGot n gs g s.1)
    (level : s.1.sp.toNat % 16 = 0) :
    asChip.Goes s (spills z n g k args) ∧
    (∀ q, rank n q ≤ g → (asChip.run s (spills z n g k args)).1.get q = s.1.get q) ∧
    (asChip.run s (spills z n g k args)).1.sp = s.1.sp ∧
    Stacked (asChip.run s (spills z n g k args)).2 (s.1.sp + BitVec.ofNat 64 (8 * k)) (args.map (·.eval xs gs)) ∧
    (∀ a, asChip.Stores s (spills z n g k args) a → row (s.1.sp + BitVec.ofNat 64 (8 * k)) (8 * args.length) a) ∧
    ∀ a, asChip.Looks s (spills z n g k args) a → row base (8 * w) a := by
  induction args generalizing k s with
  | nil => exact ⟨trivial, fun _ _ => rfl, rfl, trivial, fun _ h => h.elim, fun _ h => h.elim⟩
  | cons e args ih =>
    simp only [List.length_cons] at under
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨q₁, v₁, -, k₁⟩ := code_right few e g (7 - g - 1) s far at_ level (by omega) (Nat.le_refl _) (by omega) ok.1 has got
    let s₁ := asChip.run s (code z n e g)
    have sp₁ : s₁.1.sp = s.1.sp := q₁.sp
    have mem₁ : s₁.2 = s.2 := q₁.mem
    let s₂ := asChip.run s₁ [.str (reg n e g) 31 (BitVec.ofNat 12 k)]
    have at_' : s₁.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64 = s.1.sp + BitVec.ofNat 64 (8 * k) := by rw [slot (by omega), ← sp₁]; rfl
    have mem : s₂.2 = putWord s₁.2 (s.1.sp + BitVec.ofNat 64 (8 * k)) (e.eval xs gs) := by rw [← at_', ← v₁]; rfl
    have sp₂ : s₂.1.sp = s.1.sp := sp₁
    have w₂ (a : Word) (h : asChip.Stores s₁ [.str (reg n e g) 31 (BitVec.ofNat 12 k)] a) : row (s.1.sp + BitVec.ofNat 64 (8 * k)) 8 a := by rw [← at_']; exact h.elim id False.elim
    have has₂ : Has n w base xs s₂ := has.same (fun i hi => k₁ _ (by rw [rank_param _ i (by omega)]; omega)) fun a ha => (asChip.run_other fun h => by
      have h := w₂ a h
      rw [← at_] at ha
      have := s.1.sp.isLt; have := a.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ha; omega).trans (congrFun mem₁ a)
    obtain ⟨go, regs, sp, there, stores, looks⟩ := ih (k + 1) s₂ (by rw [sp₂]; exact at_) (by omega) ok.2 has₂ (got.keep few (by omega) (Nat.le_refl _) k₁) (by rw [sp₂]; exact level)
    rw [sp₂] at sp there stores
    have split : asChip.run s (spills z n g k (e :: args)) = asChip.run s₂ (spills z n g (k + 1) args) := by
      simp only [spills, asChip.run_append]; rfl
    have wrap := (s.1.sp + BitVec.ofNat 64 (8 * k)).isLt
    refine ⟨?_, fun q hq => by rw [split]; exact (regs q hq).trans (k₁ q hq), by rw [split]; exact sp, ?_, fun a h => ?_, fun a h => ?_⟩
    · exact (asChip.goes_append ..).2 ⟨q₁.goes, ⟨fun _ => by rw [show s₁.1.sp = _ from sp₁]; exact level, rfl⟩, go⟩
    · rw [split]
      refine ⟨?_, by rw [next_slot]; exact there⟩
      have put : wordAt s₂.2 (s.1.sp + BitVec.ofNat 64 (8 * k)) = e.eval xs gs := by rw [mem]; exact wordAt_putWord ..
      refine (wordAt_same fun a ha => ?_).trans put
      refine asChip.run_other (s := s₂) fun h => ?_
      have h := stores a h
      rw [← next_slot] at h
      have := a.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at ha h wrap; omega
    · rw [List.length_cons]
      rcases (asChip.stores_append ..).1 h with h | h | h
      · exact (q₁.stores _ h).elim
      · have h : row (s₁.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64) 8 a := h
        rw [at_'] at h; unfold row at h ⊢; omega
      · have h := stores a h
        rw [← next_slot] at h
        have := a.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at h wrap ⊢; omega
    · rcases (asChip.looks_append ..).1 h with h | h | h
      · exact q₁.looks _ h
      · exact h.elim
      · exact looks a h

/-- The code for another function's argument works it out, and changes nothing that matters to this one. On the stack it uses only the lowest boxes. -/
theorem arg_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 8) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (far : z + w ≤ 512) (at_ : s.1.sp + BitVec.ofNat 64 (8 * z) = base) (under : spill args ≤ z) (lt : g < 7)
    (few' : args.length ≤ mostArgs) (ok : args.all (·.ok limits n w g (7 - g - 1)) = true) (has : Has n w base xs s)
    (got : HasGot n gs g s.1) (level : s.1.sp.toNat % 16 = 0) :
    let t := asChip.run s (argCode z n g args)
    asChip.Goes s (argCode z n g args) ∧ (∀ i (h : i < args.length), i < 8 → t.1.get (param i) = args[i].eval xs gs) ∧ t.1.sp = s.1.sp ∧
      (∀ q ∈ theirs, t.1.get q = s.1.get q) ∧
      (∀ a, asChip.Stores s (argCode z n g args) a → row s.1.sp (8 * spill args) a) ∧
      (∀ a, asChip.Looks s (argCode z n g args) a → row s.1.sp (8 * spill args) a ∨ row base (8 * w) a) ∧
      Stacked t.2 s.1.sp ((args.drop 8).map (·.eval xs gs)) := by
  have quiet {args : List Num} (two : args.length ≤ 2) (h : asChip.Peeks (row base (8 * w)) s (argCode z n g args))
      (v : ∀ i (h : i < args.length), (asChip.run s (argCode z n g args)).1.get (param i) = args[i].eval xs gs) :
      let t := asChip.run s (argCode z n g args)
      asChip.Goes s (argCode z n g args) ∧ (∀ i (h : i < args.length), i < 8 → t.1.get (param i) = args[i].eval xs gs) ∧ t.1.sp = s.1.sp ∧
        (∀ q ∈ theirs, t.1.get q = s.1.get q) ∧
        (∀ a, asChip.Stores s (argCode z n g args) a → row s.1.sp (8 * spill args) a) ∧
        (∀ a, asChip.Looks s (argCode z n g args) a → row s.1.sp (8 * spill args) a ∨ row base (8 * w) a) ∧ Stacked t.2 s.1.sp ((args.drop 8).map (·.eval xs gs)) :=
    ⟨h.goes, fun i hi _ => v i hi, h.sp, h.kept, fun _ h' => (h.stores _ h').elim, fun _ h' => .inr (h.looks _ h'), by rw [List.drop_eq_nil_of_le (by omega)]; trivial⟩
  match args, few', ok, under with
  | [], _, _, _ => exact quiet (args := []) (by decide) Chip.calm_nil.peeks nofun
  | [a], _, ok, _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨q, v, -⟩ := into_right few (by decide : Own 0) a g (7 - g - 1) s far at_ level (by omega) (Nat.le_refl _) (by omega) ok has got
    refine quiet (args := [a]) (by decide : 1 ≤ 2) q fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    exact v
  | [a, b], _, ok, _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    obtain ⟨q, va, vb⟩ := pair_right few a b s far at_ level lt ok.1 ok.2 has got
    refine quiet (args := [a, b]) (by decide : 2 ≤ 2) q fun i hi => ?_
    match i, hi with
    | 0, _ => exact va
    | 1, _ => exact vb
  | a :: b :: c :: more, few', ok, under =>
    generalize e : a :: b :: c :: more = args at few' ok under ⊢
    have three : 2 < args.length := by rw [← e]; simp
    have p128 : args.length ≤ 128 := few'
    have code_ : argCode z n g args = spills z n g 0 (args.drop 8 ++ args.take 8) ++ gets ((List.range (min args.length 8)).map param) (args.length - 8) := by rw [← e]; rfl
    have sp_ : spill args = args.length := ite_eq_right (by omega)
    have len : (args.drop 8 ++ args.take 8).length = args.length := by rw [List.length_append, List.length_drop, List.length_take]; omega
    rw [sp_] at under
    simp only [List.all_eq_true] at ok
    obtain ⟨on, regs, sp, there, stores, looks⟩ := spills_right few (args.drop 8 ++ args.take 8) 0 s far at_ (by rw [len]; omega) lt
      (by simp only [List.all_eq_true, List.mem_append]; exact fun a ha => ok a (ha.elim List.mem_of_mem_drop List.mem_of_mem_take)) has got level
    have zero : s.1.sp + BitVec.ofNat 64 (8 * 0) = s.1.sp := BitVec.add_zero _
    rw [zero, List.map_append, Stacked.append, List.length_map, List.length_drop] at there
    rw [zero, len] at stores
    let s₁ := asChip.run s (spills z n g 0 (args.drop 8 ++ args.take 8))
    -- Which number goes to which register.
    let v : Reg → Word := fun q => (args[q.toNat]?.map (·.eval xs gs)).getD 0
    have vp (i : Nat) (hi : i < args.length) (h8 : i < 8) : v (param i) = args[i].eval xs gs := by
      have : (param i).toNat = i := by simp only [param, BitVec.toNat_ofNat]; omega
      simp only [v, this, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    have list : ((List.range (min args.length 8)).map param).map v = (args.take 8).map (·.eval xs gs) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      have hi : i < args.length ∧ i < 8 := by simp at h2; omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]; exact vp i hi.1 hi.2
    have mem_param (q : Reg) : q ∈ (List.range (min args.length 8)).map param ↔ ∃ i < min args.length 8, param i = q := by simp only [List.mem_map, List.mem_range]
    have real : 31 ∉ (List.range (min args.length 8)).map param := fun h => by
      obtain ⟨i, hi, e⟩ := (mem_param 31).1 h; exact named i (by omega) e
    obtain ⟨go₂, r₂, o₂, sp₂, l₂, w₂⟩ := gets_right _ real (args.length - 8) s₁ v (by rw [List.length_map, List.length_range]; omega) (by rw [show s₁.1.sp = _ from sp]; exact level)
      (by rw [show s₁.1.sp = _ from sp, list]; exact there.2)
    rw [show s₁.1.sp = _ from sp] at sp₂ l₂
    rw [List.length_map, List.length_range] at l₂
    have split : asChip.run s (argCode z n g args) = asChip.run s₁ (gets ((List.range (min args.length 8)).map param) (args.length - 8)) := by rw [code_, asChip.run_append]
    refine ⟨?_, fun i hi h8 => ?_, by rw [split]; exact sp₂, fun q hq => ?_, fun a h => ?_, fun a h => ?_, ?_⟩
    · rw [code_, asChip.goes_append]; exact ⟨on, go₂⟩
    · rw [split, r₂ _ ((mem_param _).2 ⟨i, by omega, rfl⟩), vp i hi h8]
    · have r0 : ∀ q ∈ theirs, rank n q = 0 := show ∀ q ∈ theirs, rank 0 q = 0 by decide
      have out : ∀ q ∈ theirs, ∀ i < 8, param i ≠ q := by decide
      rw [split, o₂ q fun h => by obtain ⟨i, hi, e⟩ := (mem_param q).1 h; exact out q hq i (by omega) e]
      exact regs q (by rw [r0 q hq]; omega)
    · rw [code_, asChip.stores_append] at h
      rw [sp_]; exact h.elim (stores a) fun h => (w₂ a h).elim
    · rw [code_, asChip.looks_append] at h
      rw [sp_]
      refine h.elim (fun h => .inr (looks a h)) fun h => .inl ?_
      have h := l₂ a h
      have := s.1.sp.isLt; have := a.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢; omega
    · rw [split]
      exact Stacked.same there.1 (fun a _ => asChip.run_other (w₂ a)) (by rw [List.length_map, List.length_drop]; omega)

/-! Some facts about which registers get saved. There are only a few cases, so Lean tries them all. -/

/-- Lean finds this by itself, but too slowly for the proofs below. -/
private instance (q : Reg) (l : List Reg) : Decidable (q ∈ l) := List.instDecidableMemOfLawfulBEq q l

theorem saved_real : ∀ n ≤ 8, ∀ g < 7, 31 ∉ saved n g := by decide
theorem saved_theirs : ∀ n ≤ 8, ∀ g < 7, ∀ q ∈ theirs, q = 30 ∨ q ∉ saved n g := by decide
theorem saved_param {n g i : Nat} (h : i < n) : param i ∈ saved n g := by simp only [saved, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact .inr (.inl ⟨i, h, rfl⟩)
theorem saved_work {n g k : Nat} (h : k < g) : work n k ∈ saved n g := by simp only [saved, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]; exact .inr (.inr ⟨k, h, rfl⟩)
theorem saved_free : ∀ n ≤ 8, ∀ g < 7, ∀ k < 7, k < g ∨ work n k ∉ saved n g := by decide

/-- What the answer's registers held ends up where it's kept, and nothing else changes. -/
theorem keep_right {n g : Nat} (kept : Nat) (lt : g + kept ≤ 7) (s : Core × Mem 64) :
    asChip.Calm s (keep n g kept) ∧ (1 ≤ kept → (asChip.run s (keep n g kept)).1.get (work n g) = s.1.get 0) ∧
      (2 ≤ kept → (asChip.run s (keep n g kept)).1.get (work n (g + 1)) = s.1.get 1) ∧
      ∀ q, (∀ k < 7, g ≤ k → q ≠ work n k) → (asChip.run s (keep n g kept)).1.get q = s.1.get q := by
  by_cases h₁ : 1 ≤ kept
  · obtain ⟨qb, b1, b2⟩ := move_right (a := 0) (work_own n g (by omega)) s
    by_cases h₂ : 2 ≤ kept
    · have lt1 : g + 1 < 7 := by omega
      obtain ⟨qc, c1, c2⟩ := move_right (a := 1) (work_own n (g + 1) lt1) (asChip.run s [.add (work n g) 0 31])
      have all : asChip.run s (keep n g kept) = asChip.run (asChip.run s [.add (work n g) 0 31]) [.add (work n (g + 1)) 1 31] := by
        simp only [keep, h₁, h₂, ite_true, asChip.run_append]
      have ne : work n g ≠ work n (g + 1) := by
        intro e; have e := congrArg (rank n) e; rw [rank_work n _ lt1, rank_work n g (by omega)] at e; omega
      have ne1 : ∀ d < 7, 1 ≠ work n d := show ∀ d < 7, 1 ≠ work 0 d by decide
      refine ⟨?_, fun _ => ?_, fun _ => ?_, fun q h => ?_⟩
      · simp only [keep, h₁, h₂, ite_true]; exact qb.append qc
      · rw [all]; exact (c2 _ ne).trans b1
      · rw [all]; exact c1.trans (b2 _ (ne1 g (by omega)))
      · rw [all]; exact (c2 q (h _ lt1 (by omega))).trans (b2 q (h g (by omega) (Nat.le_refl _)))
    · have code_ : keep n g kept = [.add (work n g) 0 31] := by simp only [keep, h₁, h₂, ite_true, ite_false, List.append_nil]
      rw [code_]; exact ⟨qb, fun _ => b1, fun h => absurd h h₂, fun q h => b2 q (h g (by omega) (Nat.le_refl _))⟩
  · have h₂ : ¬ 2 ≤ kept := by omega
    have code_ : keep n g kept = [] := by simp only [keep, h₁, h₂, ite_false, List.nil_append]
    rw [code_]; exact ⟨Chip.calm_nil, fun h => absurd h h₁, fun h => absurd h h₂, fun _ _ => rfl⟩

/-- What has to survive a call is right below where the stack pointer was. -/
def Saved (n g : Nat) (m : Mem 64) (sp : Word) (c : Core) : Prop := Stacked m (sp - BitVec.ofNat 64 (8 * (saved n g).length)) ((saved n g).reverse.map c.get)

theorem frame_small {n g : Nat} {args : List Num} (hn : n ≤ 8) (hg : g < 7) (ha : args.length ≤ mostArgs) :
    (BitVec.ofNat 12 (8 * slots n g args)).setWidth 64 = BitVec.ofNat 64 (8 * slots n g args) := by
  have := slots_facts hn hg ha; exact short_right (by omega)

/-- `sp` stays at a multiple of 16. -/
theorem frame_level {n g : Nat} {args : List Num} (hn : n ≤ 8) (hg : g < 7) (ha : args.length ≤ mostArgs) {sp : Word} (level : sp.toNat % 16 = 0) :
    (sp - BitVec.ofNat 64 (8 * slots n g args)).toNat % 16 = 0 := by
  have := slots_facts hn hg ha
  have h := even_sub (slots n g args / 2) level
  rwa [show 16 * (slots n g args / 2) = 8 * slots n g args by omega] at h

theorem before_right {n w : Nat} {xs : List Word} {gs : List (Got 64)} {g : Nat} {args : List Num} {s : Core × Mem 64} (few : n ≤ 8) (near : w ≤ 256) (lt : g < 7)
    (few' : args.length ≤ mostArgs) (ok : args.all (·.ok limits n w g (7 - g - 1)) = true) (has : Has n w s.1.sp xs s) (got : HasGot n gs g s.1) (level : s.1.sp.toNat % 16 = 0) :
    let t := asChip.run s (before n g args)
    asChip.Goes s (before n g args) ∧ (∀ i (h : i < args.length), i < 8 → t.1.get (param i) = args[i].eval xs gs) ∧
      t.1.sp = s.1.sp - BitVec.ofNat 64 (8 * slots n g args) ∧ (∀ q ∈ theirs, t.1.get q = s.1.get q) ∧
      (∀ a, asChip.Stores s (before n g args) a → 0 < depth s.1.sp a ∧ depth s.1.sp a ≤ 8 * slots n g args) ∧
      (∀ a, asChip.Looks s (before n g args) a → (0 < depth s.1.sp a ∧ depth s.1.sp a ≤ 8 * slots n g args) ∨ row s.1.sp (8 * w) a) ∧
      Saved n g t.2 s.1.sp s.1 ∧ Stacked t.2 t.1.sp ((args.drop 8).map (·.eval xs gs)) := by
  obtain ⟨f1, f2, f3⟩ := slots_facts few lt few'
  have small := frame_small few lt few'
  have level₁ := frame_level few lt few' level
  obtain ⟨F, hF⟩ : ∃ F, F = slots n g args := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (saved n g).length := ⟨_, rfl⟩
  have code_ : before n g args = .down (BitVec.ofNat 12 (8 * F)) :: (puts (saved n g).reverse (F - L) ++ argCode F n g args) := by rw [hF, hL]; rfl
  unfold Saved; rw [← hL, ← hF, code_]
  rw [← hF] at f1 f2 f3 small level₁
  rw [← hL] at f3
  let s₁ := asChip.run s [.down (BitVec.ofNat 12 (8 * F))]
  have sp₁ : s₁.1.sp = s.1.sp - BitVec.ofNat 64 (8 * F) := by rw [← small]; rfl
  have r₁ (q : Reg) : s₁.1.get q = s.1.get q := rfl
  obtain ⟨go₂, r₂, sp₂, there₂, w₂, l₂⟩ := puts_right (saved n g).reverse (F - L) s₁ (by rw [List.length_reverse, ← hL]; omega) (by rw [sp₁]; exact level₁)
  let s₂ := asChip.run s₁ (puts (saved n g).reverse (F - L))
  rw [sp₁, sub_add _ (by omega), show 8 * F - 8 * (F - L) = 8 * L by omega] at there₂ w₂
  rw [List.length_reverse, ← hL] at w₂
  have spIs : s₂.1.sp = s.1.sp - BitVec.ofNat 64 (8 * F) := sp₂.trans sp₁
  have has₂ : Has n w s.1.sp xs s₂ := has.same (fun i hi => r₂ _) fun a ha => (asChip.run_other fun h => by
    have h := w₂ a h
    rw [row_depth (Nat.le_refl _) (by omega)] at h
    have := s.1.sp.isLt; have := a.isLt
    simp only [row, depth, BitVec.toNat_sub] at ha h; omega).trans rfl
  obtain ⟨go₃, v₃, sp₃, k₃, w₃, l₃, st₃⟩ := arg_right (z := F) few args s₂ (by omega) (by rw [spIs]; exact BitVec.sub_add_cancel ..) (by omega) lt few' ok has₂ (fun k hk => (r₂ _).trans (got k hk)) (by rw [spIs]; exact level₁)
  rw [spIs] at w₃ l₃ st₃
  have all : asChip.run s (.down (BitVec.ofNat 12 (8 * F)) :: (puts (saved n g).reverse (F - L) ++ argCode F n g args)) = asChip.run s₂ (argCode F n g args) :=
    asChip.run_append ..
  -- Whatever goes over the stack goes below what's saved.
  have low {a : Word} (h : row (s.1.sp - BitVec.ofNat 64 (8 * F)) (8 * spill args) a) : 8 * L < depth s.1.sp a ∧ depth s.1.sp a ≤ 8 * F := by
    rw [row_depth (by omega) (by omega)] at h; omega
  refine ⟨⟨⟨trivial, rfl⟩, (asChip.goes_append ..).2 ⟨go₂, go₃⟩⟩, by rw [all]; exact v₃, by rw [all]; exact sp₃.trans spIs, fun q hq => by rw [all]; exact (k₃ q hq).trans (r₂ q), fun a h => ?_,
    fun a h => ?_, ?_, by rw [all, show (asChip.run s₂ (argCode F n g args)).1.sp = _ from sp₃.trans spIs]; exact st₃⟩
  · rcases h with h | h
    · exact h.elim
    · rcases (asChip.stores_append ..).1 h with h | h
      · have h := w₂ a h
        rw [row_depth (Nat.le_refl _) (by omega)] at h; omega
      · have := low (w₃ a h); omega
  · rcases h with h | h
    · exact h.elim
    · rcases (asChip.looks_append ..).1 h with h | h
      · exact (l₂ a h).elim
      · exact (l₃ a h).imp (fun h => by have := low h; omega) id
  · rw [all]
    refine Stacked.same there₂ (fun a ha => asChip.run_other fun h => ?_) (by simp only [List.length_map, List.length_reverse, ← hL]; omega)
    have := low (w₃ a h)
    simp only [List.length_map, List.length_reverse, ← hL] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha; omega

theorem behind_right {n g kept : Nat} {args : List Num} {s : Core × Mem 64} {sp : Word} {c : Core} (few : n ≤ 8) (lt0 : g < 7) (few' : args.length ≤ mostArgs) (lt : g + kept ≤ 7)
    (at_ : s.1.sp = sp - BitVec.ofNat 64 (8 * slots n g args)) (level : sp.toNat % 16 = 0) (there : Saved n g s.2 sp c) :
    let t := asChip.run s (behind n g args kept)
    asChip.Goes s (behind n g args kept) ∧ (∀ a, ¬ asChip.Stores s (behind n g args kept) a) ∧
      (∀ a, asChip.Looks s (behind n g args kept) a → 0 < depth sp a ∧ depth sp a ≤ 8 * slots n g args) ∧ t.1.sp = sp ∧
      (∀ i < n, t.1.get (param i) = c.get (param i)) ∧ (∀ k < g, t.1.get (work n k) = c.get (work n k)) ∧
      (1 ≤ kept → t.1.get (work n g) = s.1.get 0) ∧ (2 ≤ kept → t.1.get (work n (g + 1)) = s.1.get 1) ∧ t.1.get 30 = c.get 30 ∧ ∀ q ∈ theirs, q ≠ 30 → t.1.get q = s.1.get q := by
  obtain ⟨f1, f2, f3⟩ := slots_facts few lt0 few'
  have small := frame_small few lt0 few'
  have level₁ := frame_level few lt0 few' level
  obtain ⟨F, hF⟩ : ∃ F, F = slots n g args := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (saved n g).length := ⟨_, rfl⟩
  have code_ : behind n g args kept = keep n g kept ++ (gets (saved n g).reverse (F - L) ++ [.up (BitVec.ofNat 12 (8 * F))]) := by rw [hF, hL]; rfl
  unfold Saved at there; rw [← hL] at there
  rw [← hF, code_]
  rw [← hF] at f1 f2 f3 small level₁ at_
  rw [← hL] at f3
  obtain ⟨q₁, a₁, a₁', o₁⟩ := keep_right (n := n) kept lt s
  let s₁ := asChip.run s (keep n g kept)
  have sp₁ : s₁.1.sp = sp - BitVec.ofNat 64 (8 * F) := q₁.sp.trans at_
  have m₁ : s₁.2 = s.2 := q₁.mem
  have to : sp - BitVec.ofNat 64 (8 * F) + BitVec.ofNat 64 (8 * (F - L)) = sp - BitVec.ofNat 64 (8 * L) := by
    rw [sub_add _ (by omega), show 8 * F - 8 * (F - L) = 8 * L by omega]
  obtain ⟨go₂, r₂, o₂, sp₂, l₂, w₂⟩ := gets_right (saved n g).reverse (by simpa using saved_real n few g lt0) (F - L) s₁ c.get (by rw [List.length_reverse, ← hL]; omega)
    (by rw [sp₁]; exact level₁) (by rw [m₁, sp₁, to]; exact there)
  simp only [List.mem_reverse] at r₂ o₂
  rw [sp₁, to, List.length_reverse, ← hL] at l₂
  let s₂ := asChip.run s₁ (gets (saved n g).reverse (F - L))
  have all : asChip.run s (keep n g kept ++ (gets (saved n g).reverse (F - L) ++ [.up (BitVec.ofNat 12 (8 * F))])) = asChip.run s₂ [.up (BitVec.ofNat 12 (8 * F))] := by
    rw [asChip.run_append, asChip.run_append]
  have r₃ (q : Reg) : (asChip.run s₂ [.up (BitVec.ofNat 12 (8 * F))]).1.get q = s₂.1.get q := rfl
  have outs (k : Nat) (hk : k < 7) (le : g ≤ k) : s₂.1.get (work n k) = s₁.1.get (work n k) := o₂ _ ((saved_free n few g lt0 k hk).resolve_left (by omega))
  have ne : ∀ q ∈ theirs, ∀ k < 7, q ≠ work n k := show ∀ q ∈ theirs, ∀ k < 7, q ≠ work 0 k by decide
  simp only [all, r₃]
  refine ⟨(asChip.goes_append ..).2 ⟨q₁.goes, (asChip.goes_append ..).2 ⟨go₂, ⟨trivial, rfl⟩, trivial⟩⟩, fun a h => ?_, fun a h => ?_, ?_,
    fun i hi => r₂ _ (saved_param hi), fun k hk => r₂ _ (saved_work hk), fun h => (outs g lt0 (Nat.le_refl _)).trans (a₁ h), fun h => (outs (g + 1) (by omega) (by omega)).trans (a₁' h),
    r₂ 30 (.head _), fun q hq h => (o₂ q ((saved_theirs n few g lt0 q hq).resolve_left h)).trans (o₁ q fun k hk _ => ne q hq k hk)⟩
  · rcases (asChip.stores_append ..).1 h with h | h
    · exact q₁.stores _ h
    · rcases (asChip.stores_append ..).1 h with h | h | h
      · exact w₂ a h
      · exact h
      · exact h
  · rcases (asChip.looks_append ..).1 h with h | h
    · exact (q₁.looks _ h).elim
    · rcases (asChip.looks_append ..).1 h with h | h | h
      · have h := l₂ a h
        rw [row_depth (Nat.le_refl _) (by omega)] at h; omega
      · exact h.elim
      · exact h.elim
  · show s₂.1.sp + (BitVec.ofNat 12 (8 * F)).setWidth 64 = sp
    rw [small, show s₂.1.sp = _ from sp₂.trans sp₁, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact BitVec.sub_zero _

abbrev around : Around numbers calls where
  before := before
  behind := behind
  down n g args := 8 * slots n g args
  over _ _ _ := 0
  Saved := Saved
  hold n g := 8 * (saved n g).length
  level_is h := h
  down_even few lt few' := by have := slots_facts few lt few'; show (8 * _ + 0) % 16 = 0; omega
  down_hold {n g args} few lt few' := by
    have := slots_facts few lt few'
    have : args.length - 8 ≤ spill args := by rw [spill]; split <;> omega
    show 8 * (saved n g).length + 8 * (args.length - 8) ≤ 8 * slots n g args; omega
  down_small few lt few' := by have := slots_facts few lt few'; show 8 * _ + 0 ≤ 4096; omega
  saved_same {n g _ _ _ _} few lt there same := by
    have few : n ≤ 8 := few
    have lt : g < 7 := lt
    refine Stacked.same there (fun a ha => ?_) (by simp only [List.length_map, List.length_reverse, saved_length]; omega)
    simp only [List.length_map, List.length_reverse] at ha
    rw [row_depth (Nat.le_refl _) (by rw [saved_length]; omega)] at ha
    exact same a (by omega) ha.2
  before_right few near lt few' ok has got level := before_right few near lt few' ok has got level
  behind_right few lt0 few' _ lt at_ level there := by
    obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := behind_right few lt0 few' lt at_ level there
    exact ⟨a, b, c, d, e, f, g, h, fun q hq => by cases List.mem_singleton.1 hq; exact i, fun q hq h => j q hq fun e => h (List.mem_singleton.2 e)⟩

/-! ## Jumps -/

/-- How far it is from byte `from_` of the code to byte `to`, in instructions. That can be backwards.

`to` isn't the first number in the sum, because then Lean counts all the way up to 2²⁸ when it checks a proof about this. -/
def far (w to from_ : Nat) : BitVec w := BitVec.ofNat w ((2 ^ (w + 2) + to - from_) / 4)

/-- Only the way between them counts. -/
theorem far_moved {w : Nat} (a to from_ : Nat) : far w (a + to) (a + from_) = far w to from_ := by unfold far; congr 2; omega

/-- That's where the core goes on. -/
theorem far_right (place : Word) {w to from_ : Nat} (hw : w = 19 ∨ w = 26) (ht : to < 1048576) (hf : from_ < 1048576) (et : 4 ∣ to) (ef : 4 ∣ from_) :
    place + BitVec.ofNat 64 from_ + (far w to from_ ++ 0#2).signExtend 64 = place + BitVec.ofNat 64 to := by
  rw [BitVec.add_assoc]; congr 1
  obtain ⟨t, rfl⟩ := et
  obtain ⟨f, rfl⟩ := ef
  have fn : (far w (4 * t) (4 * f) ++ 0#2).toNat = (2 ^ (w + 2) + 4 * t - 4 * f) % 2 ^ (w + 2) := by
    rcases hw with rfl | rfl <;>
      simp only [far, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq] <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide, fn]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fn]
  rcases hw with rfl | rfl <;> split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- If the answer is no, skip so many bytes. -/
def skip (same : Bool) (by_ : Nat) : Instr := if same then .bne (far 19 (by_ + 4) 0) else .bhs (far 19 (by_ + 4) 0)

theorem skip_right {same : Bool} {k : Nat} {c : Core} {v w : Word} (small : k < 1048572) (even : 4 ∣ k) (fl : c.flags = .ofSub v w) :
    c.Level (skip same k) ∧ (∀ a, ¬ c.loads (skip same k) a ∧ ¬ c.stores (skip same k) a) ∧
    ∀ m, (c.exec m (skip same k)).2 = m ∧ (c.exec m (skip same k)).1.sp = c.sp ∧ (∀ q, (c.exec m (skip same k)).1.get q = c.get q) ∧
      ((if same then v = w else v.toNat < w.toNat) → (c.exec m (skip same k)).1.pc = c.pc + BitVec.ofNat 64 4) ∧
      (¬ (if same then v = w else v.toNat < w.toNat) → (c.exec m (skip same k)).1.pc = c.pc + BitVec.ofNat 64 (4 + k)) := by
  have add : c.pc + (far 19 (k + 4) 0 ++ 0#2).signExtend 64 = c.pc + BitVec.ofNat 64 (4 + k) := by
    have := far_right c.pc (w := 19) (to := k + 4) (from_ := 0) (.inl rfl) (by omega) (by decide) (Nat.dvd_add even (Nat.dvd_refl 4)) (Nat.dvd_zero _)
    rw [show c.pc + BitVec.ofNat 64 0 = c.pc from BitVec.add_zero _] at this
    rw [this, Nat.add_comm]
  generalize hf : far 19 (k + 4) 0 = i at add
  cases same with
  | true =>
    rw [show skip true k = .bne i from congrArg Instr.bne hf]
    refine ⟨trivial, fun _ => ⟨id, id⟩, fun m => ⟨rfl, rfl, fun _ => rfl, fun h => ?_, fun h => ?_⟩⟩
    · show (if c.flags.zero then _ else _) = _
      rw [fl]; exact ite_eq_left (decide_eq_true (show v = w from h))
    · show (if c.flags.zero then _ else _) = _
      rw [fl]; exact (ite_eq_right (by simpa [Flags.ofSub] using h)).trans add
  | false =>
    rw [show skip false k = .bhs i from congrArg Instr.bhs hf]
    refine ⟨trivial, fun _ => ⟨id, id⟩, fun m => ⟨rfl, rfl, fun _ => rfl, fun h => ?_, fun h => ?_⟩⟩
    · show (if c.flags.carry then _ else _) = _
      rw [fl]; exact ite_eq_right (by simpa [Flags.ofSub] using h)
    · show (if c.flags.carry then _ else _) = _
      rw [fl]; exact (ite_eq_left (by simpa [Flags.ofSub] using h)).trans add

theorem jump_with {c : Core} {w : Word} (i : BitVec 26) (go : c.pc + (i ++ 0#2).signExtend 64 = w) :
    c.Level (.b i) ∧ (∀ a, ¬ c.loads (.b i) a ∧ ¬ c.stores (.b i) a) ∧
    ∀ m, (c.exec m (.b i)).2 = m ∧ (c.exec m (.b i)).1.sp = c.sp ∧ (∀ q, (c.exec m (.b i)).1.get q = c.get q) ∧ (c.exec m (.b i)).1.pc = w :=
  ⟨trivial, fun _ => ⟨id, id⟩, fun _ => ⟨rfl, rfl, fun _ => rfl, go⟩⟩

theorem call_with {c : Core} {w next : Word} (i : BitVec 26) (go : c.pc + (i ++ 0#2).signExtend 64 = w) (is : c.pc + 4 = next) :
    c.Level (.bl i) ∧ (∀ a, ¬ c.loads (.bl i) a) ∧ (∀ a, c.stores (.bl i) a → row (c.sp - BitVec.ofNat 64 0) 0 a) ∧
    ∀ m, (c.exec m (.bl i)).1.sp = c.sp - BitVec.ofNat 64 0 ∧ (∀ q, Own q ∨ q ∈ theirs → q ∉ [30] → (c.exec m (.bl i)).1.get q = c.get q) ∧
      (c.exec m (.bl i)).1.pc = w ∧ (c.exec m (.bl i)).1.get 30 = next :=
  ⟨trivial, fun _ => id, fun _ h => h.elim, fun _ => ⟨(set_sp c 30 (c.pc + 4)).trans (BitVec.sub_zero _).symm,
    fun _ _ hq => set_other c (c.pc + 4) fun e => hq (List.mem_singleton.2 e), go, (set_same c (c.pc + 4) (by decide : (30 : Reg) ≠ 31)).trans is⟩⟩

theorem lands {to at_ : Nat} {place : Word} {c : Core} (ht : to < 1048572) (hf : at_ + 4 < 1048572) (et : 4 ∣ to) (ef : 4 ∣ at_) (pc : c.pc = place + BitVec.ofNat 64 at_) :
    c.pc + (far 26 to at_ ++ 0#2).signExtend 64 = place + BitVec.ofNat 64 to := by
  have a : to < 1048576 := by omega
  have b : at_ < 1048576 := by omega
  rw [pc]; exact far_right place (w := 26) (.inr rfl) a b et ef

theorem goes_back {at_ : Nat} {place : Word} {c : Core} (pc : c.pc = place + BitVec.ofNat 64 at_) : c.pc + 4 = place + BitVec.ofNat 64 (at_ + 4) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem ret_right {c : Core} {m : Mem 64} {back : Word} (home : c.get 30 = back) :
    c.Level (.ret 30) ∧ (∀ a, c.loads (.ret 30) a → row c.sp 0 a) ∧ (∀ a, ¬ c.stores (.ret 30) a) ∧ (c.exec m (.ret 30)).1.pc = back ∧ (c.exec m (.ret 30)).2 = m ∧
      (c.exec m (.ret 30)).1.sp = c.sp + BitVec.ofNat 64 0 ∧ ∀ q, Own q ∨ q ∈ theirs → (c.exec m (.ret 30)).1.get q = c.get q :=
  ⟨trivial, fun _ h => h.elim, fun _ => id, home, rfl, (BitVec.add_zero _).symm, fun _ _ => rfl⟩

/-! ## Answering -/

/-- Put the numbers of the answer where they go: `x0`, and `x1` for a second one. -/
def answerCode (n g : Nat) : List Num → List Instr
  | [a] | [a, .arg 1] => into 0 n g 0 a
  | [a, .lit v] => into 0 n g 0 a ++ num 1 v
  | [a, b] => pair 0 n g a b
  | _ => []

theorem answer_right {n w : Nat} {xs : List Word} (few : n ≤ 8) (near : w ≤ 256) {gs : List (Got 64)} {g : Nat} (answer : List Num) (s : Core × Mem 64) (level : s.1.sp.toNat % 16 = 0) (le : g ≤ 7)
    (ok : answerOk limits n w g answer = true) (has : Has n w s.1.sp xs s) (got : HasGot n gs g s.1) :
    let t := asChip.run s (answerCode n g answer)
    asChip.Peeks (row s.1.sp (8 * w)) s (answerCode n g answer) ∧ ∀ i (h : i < answer.length), t.1.get (if i = 0 then 0 else 1) = answer[i].eval xs gs := by
  have one {a : Num} (oka : a.ok limits n w g (7 - g) = true) := into_right few (by decide : Own 0) a g (7 - g) s (z := 0) (by omega) (BitVec.add_zero _) level le (Nat.le_refl _) (by omega) oka has got
  match answer, ok with
  | [a], ok =>
    obtain ⟨q, v, -⟩ := one ok
    refine ⟨q, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact v
  | [a, b], ok =>
    by_cases hb : b = .arg 1
    · subst hb
      simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨q, v, k⟩ := one ok.1
      refine ⟨q, fun i hi => ?_⟩
      match i, hi with
      | 0, _ => exact v
      | 1, _ => exact (k 1 (by rw [show rank n 1 = 0 from rank_param _ 1 (by decide)]; omega) (by decide)).trans (has.regs 1 ok.2)
    · by_cases hl : ∃ v, b = .lit v
      · obtain ⟨v, rfl⟩ := hl
        simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨q, w, -⟩ := one ok.1
        obtain ⟨q', w', k'⟩ := num_right (by decide : Own 1) ok.2 (asChip.run s (into 0 n g 0 a))
        refine ⟨q.append q'.peeks, fun i hi => ?_⟩
        rw [answerCode, asChip.run_append]
        match i, hi with
        | 0, _ => exact (k' 0 (by decide)).trans w
        | 1, _ => exact w'
      have code_ : answerCode n g [a, b] = pair 0 n g a b := by
        unfold answerCode; split <;> first | rfl | (rename_i h; simp at h; done) | (rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim) | skip
        all_goals simp_all
      have ok : g < 7 ∧ a.ok limits n w g (7 - g - 1) = true ∧ b.ok limits n w g (7 - g - 1) = true := by
        unfold answerOk at ok
        split at ok
        · rename_i h; simp at h
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hl ⟨_, h.2⟩).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ⟨ok.1.1, ok.1.2, ok.2⟩
        · rename_i h; cases h
        · cases ok
      obtain ⟨q, va, vb⟩ := pair_right few a b s (z := 0) (by omega) (BitVec.add_zero _) level ok.1 ok.2.1 ok.2.2 has got
      rw [code_]
      refine ⟨q, fun i hi => ?_⟩
      match i, hi with
      | 0, _ => exact va
      | 1, _ => exact vb
  | [], _ => exact ⟨Chip.calm_nil.peeks, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | _ :: _ :: _ :: _, ok => simp [answerOk] at ok

/-! ## All of it -/

/-- Arm, with all that the compiler needs of it. `b.ne` and `b.hs` reach 1 MB, so no function can be longer than that, with everything that it calls. -/
abbrev pieces : Pieces where
  toNumbers  := numbers
  calls      := calls
  around     := around
  Compared c v w := c.flags = .ofSub v w
  compare    := .cmp
  compareWith a v := if v < 4096 then some (.cmpNum a (BitVec.ofNat 12 v)) else none
  skip       := skip
  skipLength := 4
  jump to at_ := .b (far 26 to at_)
  call to at_ := .bl (far 26 to at_)
  callLength := 4
  ret        := .ret 30
  reach      := 1048572
  answerCode := answerCode
  args_is    := rfl
  above_is   := rfl
  above_le   := by decide
  stay_le    := by decide
  stay_room _ := Nat.zero_lt_succ 6
  args_le    := by decide
  argument_is _ _ := rfl
  result_own | 0 => (by decide : Own 0) | _ + 1 => (by decide : Own 1)
  few_link q own h := by cases List.mem_singleton.1 h; exact absurd own (by decide)
  reach_le   := by decide
  compare_right _ _ := ⟨quiet_one trivial, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  compares_right h := by simp only [decide_eq_true_eq] at h; simp only [ite_eq_left h, Option.isSome_some]
  compareWith_right h _ own := by
    obtain ⟨small, e⟩ := Option.ite_none_right_eq_some.1 h; cases e
    exact ⟨quiet_one trivial, fun c _ => ⟨by show Flags.ofSub _ _ = _; rw [short_right small, base_is own], fun _ => rfl⟩⟩
  skip_length _ _ := rfl
  skip_right small even fl := skip_right small even fl
  jump_right ht hf et ef pc := jump_with _ (lands ht hf et ef pc)
  jump_moved a to at_ := congrArg _ (far_moved a ..)
  call_moved a to at_ := congrArg _ (far_moved a ..)
  call_length _ _ := rfl
  call_right ht hf et ef pc := call_with _ (lands ht hf et ef pc) (goes_back pc)
  ret_right home := ret_right home
  answer_right few near level le ok has got := answer_right few near _ _ level le ok has got

end LeanLean.Arm
