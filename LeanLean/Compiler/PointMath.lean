import LeanLean.Machine.Along

/-! # Layer 5: what the bits of a `Float` say

`Float.Model` takes the bits apart, calculates, and puts them together again. Here's the proof that taking apart and putting together gives back the same bits, and that all the patterns for "not a number" are
one and the same in Lean. The proofs about our code for `+` and the like need no more than that: what the calculating itself does, Lean and the chip say in the same words. -/

namespace LeanLean.Point
set_option linter.panic false
open Float (Model)
open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

private theorem parts (v : BitVec 64) : v.extractLsb' 63 1 ++ v.extractLsb' 52 11 ++ v.extractLsb' 0 52 = v := by bv_decide

/-- What Lean makes of the bits: the sign, the eleven bits of the exponent and the 52 bits of the mantissa. -/
theorem unpack_is (v : Word) : unpack .binary64 v =
    if v.extractLsb' 52 11 = -1#11 then if v.extractLsb' 0 52 = 0#52 then .infinity (Sign.ofBitVec (v.extractLsb' 63 1)) else .notANumber
    else if v.extractLsb' 52 11 = 0#11 then
      if h : v.extractLsb' 0 52 = 0#52 then .zero (Sign.ofBitVec (v.extractLsb' 63 1))
      else .finite (Sign.ofBitVec (v.extractLsb' 63 1)) (v.extractLsb' 0 52).toNat (((v.extractLsb' 52 11).toNat : Int) - (1023 + 52) + 1) (Nat.pos_of_ne_zero fun z => h (BitVec.eq_of_toNat_eq z))
    else .finite (Sign.ofBitVec (v.extractLsb' 63 1)) (1#1 ++ v.extractLsb' 0 52).toNat (((v.extractLsb' 52 11).toNat : Int) - (1023 + 52)) (by simp) := rfl

theorem pack_is (s : Sign) (m : Nat) (e : Int) (h : 0 < m) : pack .binary64 (.finite s m e h) =
    if 2048 ≤ (e + 1023 + 52).toNat + 1 then packedInfinity .binary64 s
    else if m.log2 + 1 = 53 then s.toBitVec ++ BitVec.ofNat 11 (e + 1023 + 52).toNat ++ BitVec.ofNat 52 m
    else s.toBitVec ++ 0#11 ++ BitVec.ofNat 52 m := rfl

/-- **Math:** unpack(v) is "not a number" if and only if v is a NaN -/
theorem unpack_NaN (v : Word) : unpack .binary64 v = .notANumber ↔ NaN v := by
  rw [NaN_iff]
  rw [unpack_is]
  constructor
  · intro h; split at h
    · rename_i e; split at h
      · cases h
      · rename_i m; exact ⟨e, m⟩
    · split at h
      · split at h <;> cases h
      · cases h
  · rintro ⟨e, m⟩
    rw [ite_eq_left e, ite_eq_right m]

private theorem sign_back : ∀ s : BitVec 1, (Sign.ofBitVec s).toBitVec = s := by decide

/-- **Math:** pack(unpack(v)) = v, unless v is a NaN -/
theorem pack_unpack (v : Word) (h : ¬ NaN v) : pack .binary64 (unpack .binary64 v) = v := by
  rw [NaN_iff] at h
  rw [unpack_is]
  have lt := (v.extractLsb' 0 52).isLt
  split
  · rename_i e
    have m : v.extractLsb' 0 52 = 0#52 := Classical.byContradiction fun m => h ⟨e, m⟩
    rw [ite_eq_left m]
    show (Sign.ofBitVec (v.extractLsb' 63 1)).toBitVec ++ (-1#11) ++ 0#52 = v
    rw [sign_back, ← e, ← m]; exact parts v
  · rename_i ne
    split
    · rename_i e
      split
      · rename_i m
        show (Sign.ofBitVec (v.extractLsb' 63 1)).toBitVec ++ 0#11 ++ 0#52 = v
        rw [sign_back, ← e, ← m]; exact parts v
      · rename_i m
        have small : (v.extractLsb' 0 52).toNat.log2 < 52 := (Nat.log2_lt fun z => m (BitVec.eq_of_toNat_eq z)).2 lt
        have zero_ : (v.extractLsb' 52 11).toNat = 0 := by rw [e]; rfl
        rw [pack_is, zero_, ite_eq_right (by decide), ite_eq_right (by omega), sign_back, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← e]; exact parts v
    · have elt : (v.extractLsb' 52 11).toNat < 2047 := by
        have := (v.extractLsb' 52 11).isLt
        have : (v.extractLsb' 52 11).toNat ≠ 2047 := fun z => ne (BitVec.eq_of_toNat_eq (by rw [z]; rfl))
        omega
      have whole : (1#1 ++ v.extractLsb' 0 52).toNat = 2 ^ 52 + (v.extractLsb' 0 52).toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lt]; simp [Nat.shiftLeft_eq]
      have log : (1#1 ++ v.extractLsb' 0 52).toNat.log2 = 52 := by
        rw [whole, Nat.log2_eq_iff (by omega)]; omega
      have biased : (((v.extractLsb' 52 11).toNat : Int) - (1023 + 52) + 1023 + 52).toNat = (v.extractLsb' 52 11).toNat := by omega
      rw [pack_is, log, biased, ite_eq_right (by omega), ite_eq_left rfl, sign_back, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat,
        show (1#1 ++ v.extractLsb' 0 52).setWidth 52 = v.extractLsb' 0 52 by bv_decide]
      exact parts v

theorem unpack_one : unpack .binary64 one = .notANumber := (unpack_NaN _).2 (by decide)
theorem pack_nan : pack .binary64 .notANumber = one := by decide

/-- **Math:** bits(model(v)) is `one` if v is a NaN, and v if not -/
theorem bits_model (v : Word) : bits (model v) = if NaN v then one else v := by
  show pack .binary64 (unpack .binary64 v) = _
  split
  · rename_i h; rw [(unpack_NaN v).2 h]; exact pack_nan
  · rename_i h; exact pack_unpack v h

theorem model_ext {f g : Model} (h : bits f = bits g) : f = g := by
  obtain ⟨⟨a⟩, _⟩ := f; obtain ⟨⟨b⟩, _⟩ := g; cases h; rfl

/-- The bits of a `Float` stand for that `Float`. -/
theorem model_bits (f : Model) : model (bits f) = f := model_ext <| by
  rw [bits_model]; split
  · rename_i h; exact (bits_NaN f h).symm
  · rfl

/-- **Math:** bits(x) = bits(y) ⇔ x = y -/
theorem same_bits (x y : Float) : Along.plain x = Along.plain y ↔ x = y := ⟨Along.same x y, congrArg _⟩

theorem isNaN_iff (f : Model) : f.isNaN = true ↔ NaN (bits f) := by
  rw [← unpack_NaN]
  show (unpack .binary64 (bits f)).isNaN = true ↔ _
  cases unpack .binary64 (bits f) <;> simp [UnpackedFloat.isNaN]

theorem model_NaN {v : Word} (h : NaN v) : model v = model one := model_ext <| by rw [bits_model, bits_model, ite_eq_left h, ite_eq_left (by decide)]

/-- If one of the two isn't a number, then what comes out isn't one either. -/
theorem lean_NaN (op : Calc) (a b : Model) (h : op ≠ .sqrt ∧ NaN (bits a) ∨ NaN (bits b)) : bits (op.lean a b) = one := by
  have left {a : Model} (h : NaN (bits a)) : a.unpack = .notANumber := (unpack_NaN _).2 h
  rcases h with ⟨no, h⟩ | h
  · cases op <;> first | exact (no rfl).elim | (
      show pack .binary64 _ = _
      simp only [left h, UnpackedFloat.add, UnpackedFloat.sub, UnpackedFloat.mul, UnpackedFloat.div]; exact pack_nan)
  · cases op <;> (
      show pack .binary64 _ = _
      simp only [left h]
      first | exact pack_nan | (cases a.unpack <;> exact pack_nan))

/-! ## What only looks at the bits

For these, no chip has to calculate anything: they come down to a few steps with 64 plain bits. So they need nothing to be known about a chip's setting. -/

theorem valid {v : Word} (h : NaN v → v = one) : Format.binary64.Valid v := ⟨fun e m => (h ((NaN_iff v).2 ⟨e, m⟩)).trans pack_nan.symm⟩

/-- The `Float` with these bits. -/
def made (v : UInt64) (h : NaN v.toBitVec → v.toBitVec = one) : Float := .ofModel ⟨v, valid h⟩

private theorem made_is {v : UInt64} {h : NaN v.toBitVec → v.toBitVec = one} {f : Model} (e : bits f = v.toBitVec) : Float.ofModel f = made v h :=
  congrArg Float.ofModel (model_ext e)

private theorem other_sign (s : BitVec 1) : Sign.ofBitVec (s ^^^ 1#1) = -Sign.ofBitVec s := by revert s; decide
private theorem no_sign (s : BitVec 1) : Sign.ofBitVec (s &&& 0#1) = .positive := by revert s; decide

private theorem unpack_neg (v : Word) : unpack .binary64 (v ^^^ 0x8000000000000000#64) = (unpack .binary64 v).neg := by
  have s : (v ^^^ 0x8000000000000000#64).extractLsb' 63 1 = v.extractLsb' 63 1 ^^^ 1#1 := by rw [BitVec.extractLsb'_xor]; rfl
  have e : (v ^^^ 0x8000000000000000#64).extractLsb' 52 11 = v.extractLsb' 52 11 := by rw [BitVec.extractLsb'_xor]; exact BitVec.xor_zero
  have m : (v ^^^ 0x8000000000000000#64).extractLsb' 0 52 = v.extractLsb' 0 52 := by rw [BitVec.extractLsb'_xor]; exact BitVec.xor_zero
  simp only [unpack_is, s, e, m, other_sign]
  repeat' split
  all_goals rfl

private theorem unpack_abs (v : Word) : unpack .binary64 (v &&& 0x7fffffffffffffff#64) = (unpack .binary64 v).abs := by
  have s : (v &&& 0x7fffffffffffffff#64).extractLsb' 63 1 = v.extractLsb' 63 1 &&& 0#1 := by rw [BitVec.extractLsb'_and]; rfl
  have e : (v &&& 0x7fffffffffffffff#64).extractLsb' 52 11 = v.extractLsb' 52 11 := by rw [BitVec.extractLsb'_and]; exact BitVec.and_allOnes
  have m : (v &&& 0x7fffffffffffffff#64).extractLsb' 0 52 = v.extractLsb' 0 52 := by rw [BitVec.extractLsb'_and]; exact BitVec.and_allOnes
  simp only [unpack_is, s, e, m, no_sign]
  repeat' split
  all_goals rfl

private theorem NaN_other_sign (v : Word) : NaN (v ^^^ 0x8000000000000000#64) ↔ NaN v := by
  rw [NaN_iff, NaN_iff, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor]
  show v.extractLsb' 52 11 ^^^ 0#11 = _ ∧ v.extractLsb' 0 52 ^^^ 0#52 ≠ _ ↔ _
  rw [BitVec.xor_zero, BitVec.xor_zero]
private theorem NaN_no_sign (v : Word) : NaN (v &&& 0x7fffffffffffffff#64) ↔ NaN v := by unfold NaN; rw [BitVec.and_assoc, BitVec.and_self]

theorem bits_neg (f : Model) : bits f.neg = if NaN (bits f) then one else bits f ^^^ 0x8000000000000000#64 := by
  show pack .binary64 (unpack .binary64 (bits f)).neg = _
  split
  · rename_i h; rw [(unpack_NaN _).2 h]; exact pack_nan
  · rename_i h; rw [← unpack_neg, pack_unpack _ (mt (NaN_other_sign _).1 h)]

theorem bits_abs (f : Model) : bits f.abs = bits f &&& 0x7fffffffffffffff#64 := by
  show pack .binary64 (unpack .binary64 (bits f)).abs = _
  by_cases h : NaN (bits f)
  · rw [(unpack_NaN _).2 h, bits_NaN f h]; decide
  · rw [← unpack_abs, pack_unpack _ (mt (NaN_no_sign _).1 h)]

/-- In a `Float`, there's only one pattern that isn't a number. -/
theorem NaN_one (f : Model) : NaN (bits f) ↔ f.toBits = 0x7ff8000000000000 :=
  ⟨fun h => UInt64.toBitVec_inj.1 (bits_NaN f h), fun h => by unfold bits; rw [h]; decide⟩

theorem usual_one (v : Word) : NaN (usual ⟨v⟩).toBitVec → (usual ⟨v⟩).toBitVec = one := by
  rw [usual_is]; split
  · exact fun _ => rfl
  · rename_i h; exact fun n => (h n).elim

theorem fast_one (v : UInt64) : NaN (fast v).toBitVec → (fast v).toBitVec = one := usual_fast v ▸ usual_one v.toBitVec

private theorem usual_bits (v : UInt64) : (usual v).toBitVec = if NaN v.toBitVec then one else v.toBitVec := by rw [usual_is]; split <;> rfl

/-- Every pattern that isn't a number becomes Lean's own one. -/
theorem ofBits_way (v : UInt64) : Float.ofBits v = made (fast v) (fast_one v) :=
  made_is ((bits_model v.toBitVec).trans ((usual_bits v).symm.trans (congrArg UInt64.toBitVec (usual_fast v))))

/-- **Math:** -x is x with the other sign, and x if it isn't a number -/
theorem neg_way (x : Float) : x.neg = made (fast (x.toModel.toBits ^^^ 0x8000000000000000)) (fast_one _) := by
  refine made_is ((bits_neg _).trans (Eq.trans ?_ (congrArg UInt64.toBitVec (usual_fast _))))
  rw [usual_bits]
  show _ = if NaN (bits x.toModel ^^^ 0x8000000000000000#64) then one else bits x.toModel ^^^ 0x8000000000000000#64
  by_cases h : NaN (bits x.toModel)
  · rw [ite_eq_left h, ite_eq_left ((NaN_other_sign _).2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (NaN_other_sign _).1 h)]

/-- **Math:** |x| is x with the sign bit off -/
theorem abs_way (x : Float) : x.abs = made (x.toModel.toBits &&& 0x7fffffffffffffff) (fun h => by
    have := bits_NaN x.toModel ((NaN_no_sign _).1 h)
    show bits x.toModel &&& 0x7fffffffffffffff#64 = one; rw [this]; decide) := made_is (bits_abs _)

/-! The same about the bits. These three are a few steps on a register, so no value gets in between. -/

theorem made_bits (v : UInt64) (h : NaN v.toBitVec → v.toBitVec = one) : Along.plain (made v h) = v := rfl
theorem neg_bits (x : Float) : Along.plain x.neg = fast (Along.plain x ^^^ 0x8000000000000000) := congrArg Along.plain (neg_way x)
theorem abs_bits (x : Float) : Along.plain x.abs = Along.plain x &&& 0x7fffffffffffffff := congrArg Along.plain (abs_way x)
theorem ofBits_bits (v : UInt64) : Along.plain (Float.ofBits v) = fast v := congrArg Along.plain (ofBits_way v)

theorem isNaN_way (x : Float) : x.isNaN = decide (x.toModel.toBits = 0x7ff8000000000000) :=
  Bool.eq_iff_iff.2 (((isNaN_iff _).trans (NaN_one _)).trans decide_eq_true_iff.symm)

private theorem all_on (v : Word) : v &&& 0x7ff0000000000000#64 = 0x7ff0000000000000#64 ↔ v.extractLsb' 52 11 = -1#11 := by
  have a : (v &&& 0x7ff0000000000000#64).extractLsb' 52 11 = v.extractLsb' 52 11 := by rw [BitVec.extractLsb'_and]; exact BitVec.and_allOnes
  constructor
  · intro h; rw [← a, h]; decide
  · intro h
    rw [← parts (v &&& 0x7ff0000000000000#64), a, h, BitVec.extractLsb'_and, BitVec.extractLsb'_and,
      show (0x7ff0000000000000#64).extractLsb' 63 1 = 0#1 from by decide, show (0x7ff0000000000000#64).extractLsb' 0 52 = 0#52 from by decide, BitVec.and_zero, BitVec.and_zero]; decide

/-- **Math:** x is finite ⇔ not all 11 bits of the exponent are on -/
theorem isFinite_way (x : Float) : x.isFinite = !decide (x.toModel.toBits &&& 0x7ff0000000000000 = 0x7ff0000000000000) := by
  have : (x.toModel.toBits &&& 0x7ff0000000000000 = 0x7ff0000000000000) ↔ (bits x.toModel).extractLsb' 52 11 = -1#11 := UInt64.toBitVec_inj.symm.trans (all_on _)
  show (unpack .binary64 (bits x.toModel)).isFinite = _
  rw [unpack_is, show decide _ = decide ((bits x.toModel).extractLsb' 52 11 = -1#11) from decide_eq_decide.2 this]
  repeat' split
  all_goals simp_all [UnpackedFloat.isFinite]

/-- **Math:** x is ∞ or -∞ ⇔ all 11 bits of the exponent are on, and no others but maybe the sign -/
theorem isInf_way (x : Float) : x.isInf = decide (x.toModel.toBits &&& 0x7fffffffffffffff = 0x7ff0000000000000) := by
  have : (x.toModel.toBits &&& 0x7fffffffffffffff = 0x7ff0000000000000) ↔ (bits x.toModel).extractLsb' 52 11 = -1#11 ∧ (bits x.toModel).extractLsb' 0 52 = 0#52 := by
    refine UInt64.toBitVec_inj.symm.trans ?_
    show bits x.toModel &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 ↔ _
    generalize bits x.toModel = v
    have e : (v &&& 0x7fffffffffffffff#64).extractLsb' 52 11 = v.extractLsb' 52 11 := by rw [BitVec.extractLsb'_and]; exact BitVec.and_allOnes
    have m : (v &&& 0x7fffffffffffffff#64).extractLsb' 0 52 = v.extractLsb' 0 52 := by rw [BitVec.extractLsb'_and]; exact BitVec.and_allOnes
    constructor
    · intro h; rw [← e, ← m, h]; decide
    · rintro ⟨a, b⟩
      rw [← parts (v &&& 0x7fffffffffffffff#64), e, m, a, b, BitVec.extractLsb'_and, show (0x7fffffffffffffff#64).extractLsb' 63 1 = 0#1 from by decide, BitVec.and_zero]; decide
  show (unpack .binary64 (bits x.toModel)).isInf = _
  rw [unpack_is, show decide _ = decide ((bits x.toModel).extractLsb' 52 11 = -1#11 ∧ (bits x.toModel).extractLsb' 0 52 = 0#52) from decide_eq_decide.2 this]
  repeat' split
  all_goals simp_all [UnpackedFloat.isInf]

/-! # Whole numbers

Lean says what `Float.toUInt64`, `UInt64.toFloat`, `Float.minimum` and the like give, step by step, with numbers of any size. Here every one of them gets a few steps with 64-bit words that give the same. The compiler follows those.
Only `fromSigned` is a step of its own: chips have an instruction for it. -/

theorem mantissa_shift (n : Nat) (em : ExtendedMantissa) : (em >>> n).mantissa = em.mantissa >>> n := by
  show (Nat.repeat ExtendedMantissa.shiftRightOne n em).mantissa = _
  induction n with
  | zero => rfl
  | succ n ih => show (Nat.repeat _ n em).mantissa / 2 = _; rw [ih, Nat.shiftRight_succ]

/-- **Math:** toInt(±m · 2ᵉ) = ±⌊m · 2ᵉ⌋ -/
theorem roundToInt_is (s : Sign) (m : Nat) (e : Int) : roundToInt s m e = s.apply ((m <<< e.toNat) >>> (-e).toNat) := by
  unfold roundToInt decreaseExponent shiftToExponent
  simp only [Int.sub_zero, mantissa_shift, Int.zero_sub]
  show s.apply (((m <<< e.toNat) >>> (-(e - (e.toNat : Int))).toNat : Nat) : Int) = _
  have : (-(e - (e.toNat : Int))).toNat = (-e).toNat := by omega
  rw [this]

private theorem below_none (n : Nat) : (-(n : Int)).toNat = 0 := by omega

/-- What a number from 0 on says as a whole number, out of its bits: ⌊(2⁵² + M) · 2ᴱ⁻¹⁰⁷⁵⌋, and `most` if that's more. -/
def wholeNat (v most : Nat) : Nat :=
  if 2 ^ 63 ≤ v ∨ v < 0x3ff0000000000000 then 0
  else if 0x7ff0000000000000 < v then 0
  else min (((2 ^ 52 + v % 2 ^ 52) <<< (v / 2 ^ 52 - 1075)) >>> (1075 - v / 2 ^ 52)) most

theorem toInt_is (v : Word) (most : Nat) (big : most ≤ 2 ^ 64 - 1) :
    min ((unpack .binary64 v).toInt 0 (most : Int)).toNat most = if NaN v then 0 else wholeNat v.toNat most := by
  have lt := v.isLt
  have s : (v.extractLsb' 63 1).toNat = v.toNat / 2 ^ 63 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have e : (v.extractLsb' 52 11).toNat = v.toNat / 2 ^ 52 % 2 ^ 11 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have m : (v.extractLsb' 0 52).toNat = v.toNat % 2 ^ 52 := by rw [BitVec.extractLsb'_toNat]; rfl
  split
  · rename_i h; rw [(unpack_NaN v).2 h]; simp [toInt]
  rename_i nan
  rw [NaN_iff, ← BitVec.toNat_inj, Ne, ← BitVec.toNat_inj, e, m] at nan
  have sign : Sign.ofBitVec (v.extractLsb' 63 1) = if 2 ^ 63 ≤ v.toNat then .negative else .positive := by
    split
    · rw [show v.extractLsb' 63 1 = 1#1 from BitVec.eq_of_toNat_eq (by rw [s]; show _ = 1; omega)]; rfl
    · rw [show v.extractLsb' 63 1 = 0#1 from BitVec.eq_of_toNat_eq (by rw [s]; show _ = 0; omega)]; rfl
  have gone (m k : Nat) (h : m < 2 ^ 53) (k53 : 53 ≤ k) : m >>> k = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) k53))
  have low : (v.extractLsb' 0 52).toNat < 2 ^ 52 := (v.extractLsb' 0 52).isLt
  rw [unpack_is]
  simp only [sign]
  unfold wholeNat
  split
  · rename_i he
    have he := congrArg BitVec.toNat he; rw [e] at he
    have he : v.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := he
    split
    · rename_i hm
      have hm := congrArg BitVec.toNat hm; rw [m] at hm
      have hm : v.toNat % 2 ^ 52 = 0 := hm
      by_cases neg : 2 ^ 63 ≤ v.toNat
      · rw [ite_eq_left neg, ite_eq_left (.inl neg)]; exact Nat.zero_min _
      · rw [ite_eq_right neg, ite_eq_right (by omega), ite_eq_right (by omega), hm, show v.toNat / 2 ^ 52 = 2047 from by omega]
        show min ((most : Int)).toNat most = min ((2 ^ 52) <<< 972 >>> 0) most
        rw [Int.toNat_natCast, Nat.min_self, Nat.min_eq_right]
        exact Nat.le_trans big (by decide +kernel)
    · rename_i hm; exact (nan ⟨he, fun z => hm (BitVec.eq_of_toNat_eq (m.trans z))⟩).elim
  · rename_i he
    have he : ¬ v.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := fun z => he (BitVec.eq_of_toNat_eq (e.trans z))
    split
    · rename_i z
      have z := congrArg BitVec.toNat z; rw [e] at z
      have z : v.toNat / 2 ^ 52 % 2 ^ 11 = 0 := z
      rw [ite_eq_left (c := 2 ^ 63 ≤ v.toNat ∨ _) (by omega)]
      split
      · exact Nat.zero_min _
      · show min (roundToInt _ _ _).toNat most = 0
        rw [roundToInt_is, e, z]
        have : ((v.extractLsb' 0 52).toNat <<< (((0 : Nat) : Int) - (1023 + 52) + 1).toNat) >>> (-(((0 : Nat) : Int) - (1023 + 52) + 1)).toNat = 0 := gone _ _ (by show _ <<< 0 < _; rw [Nat.shiftLeft_zero]; omega) (by omega)
        rw [this]
        split <;> exact Nat.zero_min _
    · rename_i z
      have z : ¬ v.toNat / 2 ^ 52 % 2 ^ 11 = 0 := fun h => z (BitVec.eq_of_toNat_eq (e.trans h))
      have one : (1#1 ++ v.extractLsb' 0 52).toNat = 2 ^ 52 + v.toNat % 2 ^ 52 := by
        rw [BitVec.toNat_append, m, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]; rfl
      show min (roundToInt _ _ _).toNat most = _
      rw [roundToInt_is, one, e]
      by_cases neg : 2 ^ 63 ≤ v.toNat
      · rw [ite_eq_left neg, ite_eq_left (.inl neg)]
        show min (-(_ : Int)).toNat most = 0
        rw [below_none]
        exact Nat.zero_min _
      · have E : v.toNat / 2 ^ 52 % 2 ^ 11 = v.toNat / 2 ^ 52 := by omega
        rw [ite_eq_right neg, E, show (((v.toNat / 2 ^ 52 : Nat) : Int) - (1023 + 52)).toNat = v.toNat / 2 ^ 52 - 1075 from by omega,
          show (-(((v.toNat / 2 ^ 52 : Nat) : Int) - (1023 + 52))).toNat = 1075 - v.toNat / 2 ^ 52 from by omega]
        show min ((_ : Nat) : Int).toNat most = _
        rw [Int.toNat_natCast]
        split
        · rename_i small
          rw [show v.toNat / 2 ^ 52 - 1075 = 0 from by omega, Nat.shiftLeft_zero, gone _ _ (by omega) (by omega)]; exact Nat.zero_min _
        · rw [ite_eq_right (by omega)]

/-- The whole number in front of the point, out of the bits of a number, and `2⁶⁴ - 1` if it's more than that. What's below 0 or isn't a number gives 0. -/
@[inline] def wholePart (b : UInt64) : UInt64 :=
  if 0x8000000000000000 ≤ b then 0
  else if b < 0x3ff0000000000000 then 0
  else if 0x7ff0000000000000 < b then 0
  else if 0x43f0000000000000 ≤ b then 0xffffffffffffffff
  else if b < 0x4330000000000000 then ((b &&& 0xfffffffffffff) + 0x10000000000000) >>> ((1075 : UInt64) - b >>> 52)
  else ((b &&& 0xfffffffffffff) + 0x10000000000000) <<< (b >>> 52 - (1075 : UInt64))

theorem wholePart_is (b : UInt64) : (wholePart b).toNat = wholeNat b.toNat (2 ^ 64 - 1) := by
  have lt := b.toNat_lt
  have m : (b &&& 0xfffffffffffff).toNat = b.toNat % 2 ^ 52 := by
    rw [UInt64.toNat_and, show (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 from rfl]; exact Nat.and_two_pow_sub_one_eq_mod _ 52
  have m' : ((b &&& 0xfffffffffffff) + 0x10000000000000).toNat = 2 ^ 52 + b.toNat % 2 ^ 52 := by
    rw [UInt64.toNat_add, m, show (0x10000000000000 : UInt64).toNat = 2 ^ 52 from rfl]; omega
  have e : (b >>> 52).toNat = b.toNat / 2 ^ 52 := by rw [UInt64.toNat_shiftRight]; show b.toNat >>> 52 = _; rw [Nat.shiftRight_eq_div_pow]
  unfold wholePart wholeNat
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  show UInt64.toNat (if 2 ^ 63 ≤ b.toNat then 0 else if b.toNat < 0x3ff0000000000000 then 0 else if 0x7ff0000000000000 < b.toNat then 0 else
    if 0x43f0000000000000 ≤ b.toNat then _ else if b.toNat < 0x4330000000000000 then _ else _) = _
  split
  · rw [ite_eq_left (by omega)]; rfl
  split
  · rw [ite_eq_left (by omega)]; rfl
  rw [ite_eq_right (c := 2 ^ 63 ≤ b.toNat ∨ _) (by omega)]
  split
  · rfl
  split
  · rename_i h
    rw [show 1075 - b.toNat / 2 ^ 52 = 0 from by omega, Nat.shiftRight_zero, Nat.min_eq_right]
    · rfl
    · rw [Nat.shiftLeft_eq]
      calc 2 ^ 64 - 1 ≤ 2 ^ 52 * 2 ^ 12 := by decide
        _ ≤ (2 ^ 52 + b.toNat % 2 ^ 52) * 2 ^ (b.toNat / 2 ^ 52 - 1075) := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right (by decide) (by omega))
  split
  · rw [UInt64.toNat_shiftRight, m', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e]; show b.toNat / 2 ^ 52 ≤ 1075; omega)), e, show b.toNat / 2 ^ 52 - 1075 = 0 from by omega, Nat.shiftLeft_zero]
    show (2 ^ 52 + b.toNat % 2 ^ 52) >>> ((1075 - b.toNat / 2 ^ 52) % 64) = _
    rw [Nat.mod_eq_of_lt (by omega : 1075 - b.toNat / 2 ^ 52 < 64), Nat.min_eq_left]
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.le_trans (Nat.div_le_self ..) (by omega)
  · rw [UInt64.toNat_shiftLeft, m', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e]; show 1075 ≤ b.toNat / 2 ^ 52; omega)), e, show 1075 - b.toNat / 2 ^ 52 = 0 from by omega, Nat.shiftRight_zero]
    show (2 ^ 52 + b.toNat % 2 ^ 52) <<< ((b.toNat / 2 ^ 52 - 1075) % 64) % 2 ^ 64 = _
    have : (2 ^ 52 + b.toNat % 2 ^ 52) <<< (b.toNat / 2 ^ 52 - 1075) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      calc (2 ^ 52 + b.toNat % 2 ^ 52) * 2 ^ (b.toNat / 2 ^ 52 - 1075) < 2 ^ 53 * 2 ^ (b.toNat / 2 ^ 52 - 1075) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
        _ ≤ 2 ^ 53 * 2 ^ 11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt (by omega : b.toNat / 2 ^ 52 - 1075 < 64), Nat.mod_eq_of_lt this, Nat.min_eq_left (by omega)]

theorem toUInt64_way (x : Float) : x.toUInt64 = wholePart x.toModel.toBits := by
  refine UInt64.toNat_inj.1 ((BitVec.toNat_ofNatClamp).trans ?_)
  refine (toInt_is (bits x.toModel) (2 ^ 64 - 1) (Nat.le_refl _)).trans ?_
  rw [wholePart_is]
  split
  · rename_i h; rw [show x.toModel.toBits = 0x7ff8000000000000 from (NaN_one _).1 h]; decide
  · rfl

theorem wholeNat_min (v most : Nat) (big : most ≤ 2 ^ 64 - 1) : wholeNat v most = min (wholeNat v (2 ^ 64 - 1)) most := by
  unfold wholeNat
  split
  · exact (Nat.zero_min _).symm
  split
  · exact (Nat.zero_min _).symm
  · rw [Nat.min_assoc, Nat.min_eq_right big]

private theorem smaller (x : Float) (most : Nat) (big : most ≤ 2 ^ 64 - 1) :
    min ((unpack .binary64 (bits x.toModel)).toInt 0 (most : Int)).toNat most = min (wholePart x.toModel.toBits).toNat most := by
  rw [toInt_is _ _ big, wholePart_is, ← wholeNat_min _ _ big]
  split
  · rename_i h; rw [show x.toModel.toBits = 0x7ff8000000000000 from (NaN_one _).1 h]; rfl
  · rfl

theorem toUInt32_way (x : Float) : x.toUInt32 = if 0xffffffff ≤ wholePart x.toModel.toBits then 0xffffffff else (wholePart x.toModel.toBits).toUInt32 := by
  refine UInt32.toNat_inj.1 ((BitVec.toNat_ofNatClamp).trans ((smaller x (2 ^ 32 - 1) (by decide)).trans ?_))
  generalize wholePart x.toModel.toBits = w
  split
  · rename_i h; have : 2 ^ 32 - 1 ≤ w.toNat := h; rw [Nat.min_eq_right this]; rfl
  · rename_i h; have : ¬ 2 ^ 32 - 1 ≤ w.toNat := h; rw [UInt64.toNat_toUInt32]; omega
theorem toUInt16_way (x : Float) : x.toUInt16 = if 0xffff ≤ wholePart x.toModel.toBits then 0xffff else (wholePart x.toModel.toBits).toUInt16 := by
  refine UInt16.toNat_inj.1 ((BitVec.toNat_ofNatClamp).trans ((smaller x (2 ^ 16 - 1) (by decide)).trans ?_))
  generalize wholePart x.toModel.toBits = w
  split
  · rename_i h; have : 2 ^ 16 - 1 ≤ w.toNat := h; rw [Nat.min_eq_right this]; rfl
  · rename_i h; have : ¬ 2 ^ 16 - 1 ≤ w.toNat := h; rw [UInt64.toNat_toUInt16]; omega
theorem toUInt8_way (x : Float) : x.toUInt8 = if 0xff ≤ wholePart x.toModel.toBits then 0xff else (wholePart x.toModel.toBits).toUInt8 := by
  refine UInt8.toNat_inj.1 ((BitVec.toNat_ofNatClamp).trans ((smaller x (2 ^ 8 - 1) (by decide)).trans ?_))
  generalize wholePart x.toModel.toBits = w
  split
  · rename_i h; have : 2 ^ 8 - 1 ≤ w.toNat := h; rw [Nat.min_eq_right this]; rfl
  · rename_i h; have : ¬ 2 ^ 8 - 1 ≤ w.toNat := h; rw [UInt64.toNat_toUInt8]; omega

/-! ## The smaller and the larger one -/

theorem unpack_zero (v : Word) (s : Sign) : unpack .binary64 v = .zero s ↔ v = match s with | .positive => 0#64 | .negative => 0x8000000000000000#64 := by
  constructor
  · intro h
    have back := pack_unpack v (fun n => by rw [(unpack_NaN v).2 n] at h; cases h)
    rw [h] at back; rw [← back]; cases s <;> decide
  · rintro rfl; cases s <;> rfl

private theorem same_model (f : Model) (h : f.toBits ≠ 0x7ff8000000000000) : Model.pack f.unpack = f := model_ext (pack_unpack _ (mt (NaN_one f).1 h))

private theorem zero_bits (f : Model) : (f.toBits = 0 ↔ f.unpack = .zero .positive) ∧ (f.toBits = 0x8000000000000000 ↔ f.unpack = .zero .negative) :=
  ⟨UInt64.toBitVec_inj.symm.trans (unpack_zero _ .positive).symm, UInt64.toBitVec_inj.symm.trans (unpack_zero _ .negative).symm⟩

private theorem none_bits (f : Model) : f.toBits = 0x7ff8000000000000 ↔ f.unpack = .notANumber := (NaN_one f).symm.trans (unpack_NaN _).symm

/-- One of two numbers, picked by looking at them. For Lean, that's one of the two without any change. -/
private theorem picked {f : UnpackedFloat → UnpackedFloat → UnpackedFloat} {a b : Model} {c : Model}
    (h : f a.unpack b.unpack = a.unpack ∧ c = a ∨ f a.unpack b.unpack = b.unpack ∧ c = b) : Model.pack (f a.unpack b.unpack) = c := by
  have same (g : Model) : Model.pack g.unpack = g := by
    refine model_ext ?_
    by_cases n : NaN (bits g)
    · show pack .binary64 (unpack .binary64 (bits g)) = _; rw [(unpack_NaN _).2 n, pack_nan, bits_NaN g n]
    · exact pack_unpack _ n
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h, same]

private theorem le_none (u : UnpackedFloat) : u.le .notANumber = false := by cases u <;> rfl
private theorem none_le (u : UnpackedFloat) : UnpackedFloat.le .notANumber u = false := rfl
private theorem push (p : Prop) [Decidable p] (c d : Model) : (if p then Float.ofModel c else Float.ofModel d) = Float.ofModel (if p then c else d) := by split <;> rfl

/-- -0 is smaller than 0, though they're the same for `==`. If one of the two isn't a number, neither is the answer. -/
theorem minimum_way (x y : Float) : x.minimum y =
    if x.toModel.toBits = 0x7ff8000000000000 then x
    else if x ≤ y then if x.toModel.toBits = 0 ∧ y.toModel.toBits = 0x8000000000000000 then y else x
    else y := by
  obtain ⟨a⟩ := x; obtain ⟨b⟩ := y
  have le : (Float.ofModel a ≤ Float.ofModel b) = (a.unpack.le b.unpack = true) := rfl
  simp only [le]
  show Float.ofModel (Model.pack (UnpackedFloat.minimum a.unpack b.unpack)) = _
  simp only [push]
  refine congrArg Float.ofModel (picked ?_)
  have n := none_bits a; have n' := none_bits b; have z := zero_bits a; have z' := zero_bits b
  clear le
  cases c : a.unpack.le b.unpack <;> cases u : a.unpack <;> cases v : b.unpack <;> rw [u] at c n z <;> rw [v] at c n' z' <;>
    first
    | (rename_i s t; cases s <;> cases t <;> simp_all [UnpackedFloat.minimum, UnpackedFloat.le, UnpackedFloat.compare, Ordering.isLE]; done)
    | (simp_all [UnpackedFloat.minimum, le_none, none_le]; done)

/-- The larger one, and 0 is larger than -0. -/
theorem maximum_way (x y : Float) : x.maximum y =
    if x.toModel.toBits = 0x7ff8000000000000 then x
    else if x ≤ y then if x.toModel.toBits = 0 ∧ y.toModel.toBits = 0x8000000000000000 then x else y
    else if y.toModel.toBits = 0x7ff8000000000000 then y else x := by
  obtain ⟨a⟩ := x; obtain ⟨b⟩ := y
  have le : (Float.ofModel a ≤ Float.ofModel b) = (a.unpack.le b.unpack = true) := rfl
  simp only [le]
  show Float.ofModel (Model.pack (UnpackedFloat.maximum a.unpack b.unpack)) = _
  simp only [push]
  refine congrArg Float.ofModel (picked ?_)
  have n := none_bits a; have n' := none_bits b; have z := zero_bits a; have z' := zero_bits b
  clear le
  cases c : a.unpack.le b.unpack <;> cases u : a.unpack <;> cases v : b.unpack <;> rw [u] at c n z <;> rw [v] at c n' z' <;>
    first
    | (rename_i s t; cases s <;> cases t <;> simp_all [UnpackedFloat.maximum, UnpackedFloat.le, UnpackedFloat.compare, Ordering.isLE]; done)
    | (simp_all [UnpackedFloat.maximum, le_none, none_le]; done)

/-- The same as `minimum`, but if only one of the two is a number, it's that one. -/
theorem minimumNumber_way (x y : Float) : x.minimumNumber y =
    if y.toModel.toBits = 0x7ff8000000000000 then x
    else if x ≤ y then if x.toModel.toBits = 0 ∧ y.toModel.toBits = 0x8000000000000000 then y else x
    else y := by
  obtain ⟨a⟩ := x; obtain ⟨b⟩ := y
  have le : (Float.ofModel a ≤ Float.ofModel b) = (a.unpack.le b.unpack = true) := rfl
  simp only [le]
  show Float.ofModel (Model.pack (UnpackedFloat.minimumNumber a.unpack b.unpack)) = _
  simp only [push]
  refine congrArg Float.ofModel (picked ?_)
  have n := none_bits a; have n' := none_bits b; have z := zero_bits a; have z' := zero_bits b
  clear le
  cases c : a.unpack.le b.unpack <;> cases u : a.unpack <;> cases v : b.unpack <;> rw [u] at c n z <;> rw [v] at c n' z' <;>
    first
    | (rename_i s t; cases s <;> cases t <;> simp_all [UnpackedFloat.minimumNumber, UnpackedFloat.le, UnpackedFloat.compare, Ordering.isLE]; done)
    | (simp_all [UnpackedFloat.minimumNumber, le_none, none_le]; done)

/-- The same as `maximum`, but if only one of the two is a number, it's that one. -/
theorem maximumNumber_way (x y : Float) : x.maximumNumber y =
    if x.toModel.toBits = 0x7ff8000000000000 then y
    else if x ≤ y then if x.toModel.toBits = 0 ∧ y.toModel.toBits = 0x8000000000000000 then x else y
    else x := by
  obtain ⟨a⟩ := x; obtain ⟨b⟩ := y
  have le : (Float.ofModel a ≤ Float.ofModel b) = (a.unpack.le b.unpack = true) := rfl
  simp only [le]
  show Float.ofModel (Model.pack (UnpackedFloat.maximumNumber a.unpack b.unpack)) = _
  simp only [push]
  refine congrArg Float.ofModel (picked ?_)
  have n := none_bits a; have n' := none_bits b; have z := zero_bits a; have z' := zero_bits b
  clear le
  cases c : a.unpack.le b.unpack <;> cases u : a.unpack <;> cases v : b.unpack <;> rw [u] at c n z <;> rw [v] at c n' z' <;>
    first
    | (rename_i s t; cases s <;> cases t <;> simp_all [UnpackedFloat.maximumNumber, UnpackedFloat.le, UnpackedFloat.compare, Ordering.isLE]; done)
    | (simp_all [UnpackedFloat.maximumNumber, le_none, none_le]; done)

/-! ## From a whole number -/

/-- A whole number as a number with a decimal point. The chip takes the 64 bits as one that can be below 0. -/
def fromSigned (w : UInt64) : Float := .ofModel (.ofInt w.toBitVec.toInt)

private theorem signed_is (w : UInt64) (n : Nat) (h : w.toNat = n) (small : n < 2 ^ 63) : fromSigned w = .ofModel (Model.ofNat n) := by
  have : w.toBitVec.toInt = n := by rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * w.toNat < _; omega)]; exact congrArg _ h
  unfold fromSigned; rw [this]; rfl

theorem fromUInt32_way (n : UInt32) : n.toFloat = fromSigned n.toUInt64 := (signed_is _ _ (UInt32.toNat_toUInt64 n) (by have := n.toNat_lt; omega)).symm
theorem fromUInt16_way (n : UInt16) : n.toFloat = fromSigned n.toUInt64 := (signed_is _ _ (UInt16.toNat_toUInt64 n) (by have := n.toNat_lt; omega)).symm
theorem fromUInt8_way (n : UInt8) : n.toFloat = fromSigned n.toUInt64 := (signed_is _ _ (UInt8.toNat_toUInt64 n) (by have := n.toNat_lt; omega)).symm

/-- After shifting, the last bit that fell off says if it's more than half, and the ones before it if it's exactly half. -/
theorem sticky (n m : Nat) : (ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> (n + 1)) = ⟨m >>> (n + 1), m.testBit n, m % 2 ^ n != 0⟩ := by
  show Nat.repeat ExtendedMantissa.shiftRightOne (n + 1) ⟨m, false, false⟩ = _
  induction n with
  | zero => simp [Nat.repeat, ExtendedMantissa.shiftRightOne, Nat.testBit, Nat.shiftRight_succ, Nat.mod_one, Nat.and_comm]
  | succ n ih =>
    show ExtendedMantissa.shiftRightOne (Nat.repeat _ (n + 1) _) = _
    rw [ih]
    show ExtendedMantissa.mk _ _ _ = _
    have a : (m >>> (n + 1)) / 2 = m >>> (n + 1 + 1) := (Nat.shiftRight_succ ..).symm
    have b : (m >>> (n + 1) % 2 != 0) = m.testBit (n + 1) := by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ (n + 1)) with h | h <;> rw [h] <;> rfl
    have c : (m.testBit n || (m % 2 ^ n != 0)) = (m % 2 ^ (n + 1) != 0) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
      have := Nat.pow_pos (n := n) (show 0 < 2 by decide)
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h]
      · simp
      · have : m % 2 ^ n + 2 ^ n * 1 ≠ 0 := by omega
        simp
    exact congr (congr (congrArg _ a) b) c

private theorem target {m : Nat} {e : Int} {l : Nat} (h : m.log2 = l) (o : 53 ≤ (l : Int) + 1 + e + 1074) : Format.binary64.targetExponent (Float.Model.totalExponent m e) = l + 1 + e - 53 := by
  show max (((m.log2 : Nat) : Int) + 1 + e - 53) (-1074) = _; rw [h]; omega

private theorem shifted {m : Nat} {e : Int} {l k : Nat} (h : m.log2 = l) (o : 53 ≤ (l : Int) + 1 + e + 1074) (hk : l = 52 + k) :
    shiftToTargetExponent .binary64 m e .exact = (ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> k, e + k) := by
  unfold shiftToTargetExponent shiftToExponent
  rw [target h o]
  dsimp only
  rw [show ((l : Int) + 1 + e - 53 - e).toNat = k from by omega]

private theorem two_steps {m : Nat} {e e₁ e₂ : Int} {em₁ em₂ : ExtendedMantissa} (h₁ : shiftToTargetExponent .binary64 m e .exact = (em₁, e₁))
    (h₂ : shiftToTargetExponent .binary64 em₁.roundedMantissa e₁ .exact = (em₂, e₂)) (pos : 0 < em₂.mantissa) (s : Sign) :
    roundWithAccuracy .binary64 s m e .exact = .finite s em₂.mantissa e₂ pos := by
  unfold roundWithAccuracy; rw [h₁]; dsimp only; rw [h₂]; dsimp only; rw [dite_eq_right (Nat.pos_iff_ne_zero.1 pos)]

/-- One of 2⁶³ or more has 11 bits too many, so those get rounded away. -/
theorem large_ofNat (n : Nat) (big : 2 ^ 63 ≤ n) (lt : n < 2 ^ 64) :
    (bits (Model.ofNat n)).toNat = 1085 * 2 ^ 52 + n / 2 ^ 11 + if 2 ^ 10 < n % 2 ^ 11 ∨ n % 2 ^ 11 = 2 ^ 10 ∧ n / 2 ^ 11 % 2 = 1 then 1 else 0 := by
  have log : n.log2 = 63 := (Nat.log2_eq_iff (by omega)).2 ⟨big, lt⟩
  show (pack .binary64 (normalize .binary64 (n : Int) 0 .positive)).toNat = _
  have pos : compare (n : Int) 0 = .gt := by rw [Int.compare_eq_gt]; omega
  unfold normalize; rw [pos]
  show (pack .binary64 (UnpackedFloat.round .binary64 .positive n 0)).toNat = _
  have first : UnpackedFloat.round .binary64 .positive n 0 = roundWithAccuracy .binary64 .positive n 0 .exact := by
    unfold UnpackedFloat.round decreaseExponent
    rw [target log (by decide)]; rfl
  have rounded : (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (10 + 1)).roundedMantissa =
      n / 2 ^ 11 + if 2 ^ 10 < n % 2 ^ 11 ∨ n % 2 ^ 11 = 2 ^ 10 ∧ n / 2 ^ 11 % 2 = 1 then 1 else 0 := by
    rw [sticky]
    have split' : n % 2 ^ 11 = n % 2 ^ 10 + 2 ^ 10 * (n / 2 ^ 10 % 2) := Nat.mod_pow_succ
    have bit : n.testBit 10 = decide (n / 2 ^ 10 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have q : n >>> (10 + 1) = n / 2 ^ 11 := Nat.shiftRight_eq_div_pow ..
    have low := Nat.mod_lt n (show 0 < 2 ^ 10 by decide)
    rw [q, bit]
    by_cases b : n / 2 ^ 10 % 2 = 1 <;> by_cases z : n % 2 ^ 10 = 0
    · simp only [b, z, decide_true, bne_self_eq_false]
      show n / 2 ^ 11 + n / 2 ^ 11 % 2 = _
      split <;> omega
    · simp only [b, decide_true, bne_iff_ne.2 z]
      show n / 2 ^ 11 + 1 = _
      rw [ite_eq_left (by omega)]
    · simp only [b, z, decide_false, bne_self_eq_false]
      show n / 2 ^ 11 = _
      rw [ite_eq_right (by omega)]; rfl
    · simp only [b, decide_false, bne_iff_ne.2 z]
      show n / 2 ^ 11 = _
      rw [ite_eq_right (by omega)]; rfl
  rw [first]
  generalize hr : (if 2 ^ 10 < n % 2 ^ 11 ∨ n % 2 ^ 11 = 2 ^ 10 ∧ n / 2 ^ 11 % 2 = 1 then 1 else 0) = r at rounded ⊢
  have r1 : r ≤ 1 := by rw [← hr]; split <;> decide
  have h₁ := shifted (e := 0) (k := 11) log (by decide) rfl
  by_cases over : n / 2 ^ 11 + r = 2 ^ 53
  · have l : (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (10 + 1)).roundedMantissa.log2 = 53 := by rw [rounded, over]; exact Nat.log2_two_pow
    have h₂ := shifted (e := 0 + (11 : Nat)) (k := 1) l (by decide) rfl
    have m₂ : (ExtendedMantissa.ofMantissaAndAccuracy (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (10 + 1)).roundedMantissa .exact >>> 1).mantissa = 2 ^ 52 := by
      rw [rounded, over]; rfl
    rw [two_steps h₁ h₂ (by rw [m₂]; decide)]
    simp only [m₂]
    show 1087 * 2 ^ 52 = _
    omega
  · have l : (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (10 + 1)).roundedMantissa.log2 = 52 := by rw [rounded]; exact (Nat.log2_eq_iff (by omega)).2 (by omega)
    have h₂ := shifted (e := 0 + (11 : Nat)) (k := 0) l (by decide) rfl
    have m₂ : (ExtendedMantissa.ofMantissaAndAccuracy (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> (10 + 1)).roundedMantissa .exact >>> 0).mantissa = n / 2 ^ 11 + r := rounded
    rw [two_steps h₁ h₂ (by rw [m₂]; omega)]
    simp only [m₂]
    have l' : (n / 2 ^ 11 + r).log2 = 52 := rounded ▸ l
    rw [pack_is, ite_eq_right (by decide), ite_eq_left (by rw [l'])]
    show (0#1 ++ BitVec.ofNat 11 1086 ++ BitVec.ofNat 52 (n / 2 ^ 11 + r)).toNat = _
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), BitVec.toNat_ofNat]
    show 1086 * 2 ^ 52 + _ = _
    omega

/-- What's too much goes away: up if it's more than half, and to the even one if it's exactly half. -/
abbrev roundsUp (n : UInt64) : Prop := 0x400 < n &&& 0x7ff ∨ n &&& 0x7ff = 0x400 ∧ n >>> 11 &&& 1 = 1

private theorem high (n : UInt64) : (n >>> 11).toNat = n.toNat / 2 ^ 11 := by rw [UInt64.toNat_shiftRight]; show n.toNat >>> 11 = _; rw [Nat.shiftRight_eq_div_pow]
private theorem up_is (n : UInt64) : roundsUp n ↔ 2 ^ 10 < n.toNat % 2 ^ 11 ∨ n.toNat % 2 ^ 11 = 2 ^ 10 ∧ n.toNat / 2 ^ 11 % 2 = 1 := by
  have low : (n &&& 0x7ff).toNat = n.toNat % 2 ^ 11 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 11
  have odd : (n >>> 11 &&& 1).toNat = n.toNat / 2 ^ 11 % 2 := by rw [UInt64.toNat_and, high]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  unfold roundsUp
  rw [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, ← UInt64.toNat_inj, low, odd]; rfl

private theorem a_number {w : UInt64} (h : w.toNat < 2 ^ 63) (h' : w.toNat ≤ 0x7ff0000000000000) (n : NaN w.toBitVec) : w.toBitVec = one := by
  have : (w.toBitVec &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2 ^ 63 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 63
  unfold NaN at n; rw [BitVec.lt_def, this] at n
  have : 0x7ff0000000000000 < w.toNat % 2 ^ 63 := n
  omega

/-- The bits, if `r` is what gets added at the end. For a number that rounds up to 2⁶⁴ this goes on right into the exponent, and that's what it should do. -/
private def together (n r : UInt64) : UInt64 := (0x43d0000000000000 : UInt64) + n >>> (11 : UInt64) + r
private theorem together_is (n r : UInt64) (h : r.toNat ≤ 1) : (together n r).toNat = 1085 * 2 ^ 52 + n.toNat / 2 ^ 11 + r.toNat := by
  have := n.toNat_lt
  unfold together
  rw [UInt64.toNat_add, UInt64.toNat_add, high]
  show ((1085 * 2 ^ 52 + n.toNat / 2 ^ 11) % 2 ^ 64 + r.toNat) % 2 ^ 64 = _
  omega
private theorem together_valid (n r : UInt64) (h : r.toNat ≤ 1) : NaN (together n r).toBitVec → (together n r).toBitVec = one := by
  have := together_is n r h; have := n.toNat_lt
  exact a_number (by omega) (by omega)

private theorem made_same {a b : UInt64} (e : a = b) (h h') : made a h = made b h' := by subst e; rfl

/-- A number from 2⁶³ on has eleven bits too many, and the chip would take it for one below 0. So this puts the bits together. -/
theorem fromUInt64_way (n : UInt64) : n.toFloat =
    if n < 0x8000000000000000 then fromSigned n
    else if 0x400 < n &&& 0x7ff ∨ n &&& 0x7ff = 0x400 ∧ n >>> 11 &&& 1 = 1 then made ((0x43d0000000000000 : UInt64) + n >>> (11 : UInt64) + 1) (together_valid n 1 (by decide))
    else made ((0x43d0000000000000 : UInt64) + n >>> (11 : UInt64)) (UInt64.add_zero (_ + _) ▸ together_valid n 0 (by decide)) := by
  have lt := n.toNat_lt
  have is (r : UInt64) (h : r.toNat ≤ 1) (big : 2 ^ 63 ≤ n.toNat) (e : (if 2 ^ 10 < n.toNat % 2 ^ 11 ∨ n.toNat % 2 ^ 11 = 2 ^ 10 ∧ n.toNat / 2 ^ 11 % 2 = 1 then 1 else 0) = r.toNat) :
      n.toFloat = made (together n r) (together_valid n r h) := by
    refine congrArg Float.ofModel (model_ext (BitVec.eq_of_toNat_eq ?_))
    show (bits (Model.ofNat n.toNat)).toNat = (together n r).toNat
    rw [large_ofNat _ big lt, e, together_is n r h]
  split
  · rename_i h; exact (signed_is n _ rfl (UInt64.lt_iff_toNat_lt.1 h)).symm
  · rename_i h
    have big : 2 ^ 63 ≤ n.toNat := Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k)
    split
    · rename_i up; exact is 1 (by decide) big (ite_eq_left ((up_is n).1 up))
    · rename_i up; exact (is 0 (by decide) big (ite_eq_right (mt (up_is n).2 up))).trans (made_same (UInt64.add_zero _) _ _)

/-! ## From a `Nat`

`Float.ofNat` looks different. It multiplies by a power of ten, because it's also what reads `1.5e10`, and here that power is 1. -/

private theorem log2_zeros (n j : Nat) (ne : n ≠ 0) : (n * 2 ^ j).log2 = n.log2 + j := by
  have pos := Nat.two_pow_pos j
  have := (Nat.log2_eq_iff ne).1 rfl
  refine (Nat.log2_eq_iff (Nat.mul_ne_zero ne (by omega))).2 ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ this.1
  · rw [show n.log2 + j + 1 = (n.log2 + 1) + j from by omega, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right this.2 pos

/-- With 53 zeros more at the end and an exponent that's 53 lower, it's the same number, and it gets rounded to the same one. -/
theorem round_zeros (n : Nat) (big : 2 ^ 53 ≤ n) (s : Sign) : roundWithAccuracy .binary64 s (n * 2 ^ 53) (-53) .exact = UnpackedFloat.round .binary64 s n 0 := by
  have ne : n ≠ 0 := by omega
  obtain ⟨k, log⟩ : ∃ k, n.log2 = 53 + k := ⟨n.log2 - 53, by have := (Nat.le_log2 ne).2 big; omega⟩
  have log' : (n * 2 ^ 53).log2 = 106 + k := by rw [log2_zeros n 53 ne, log]; omega
  have small : UnpackedFloat.round .binary64 s n 0 = roundWithAccuracy .binary64 s n 0 .exact := by
    unfold UnpackedFloat.round decreaseExponent; rw [target log (by omega)]
    simp only [show ((0 : Int) - ((53 + k : Nat) + 1 + 0 - 53)).toNat = 0 from by omega]; rfl
  have first : shiftToTargetExponent .binary64 (n * 2 ^ 53) (-53) .exact = shiftToTargetExponent .binary64 n 0 .exact := by
    unfold shiftToTargetExponent shiftToExponent
    rw [target log (by omega), target log' (by omega)]
    dsimp only
    rw [show ((106 + k : Nat) + 1 + -53 - 53 - -53 : Int).toNat = (k + 53) + 1 from by omega, show ((53 + k : Nat) + 1 + 0 - 53 - 0 : Int).toNat = k + 1 from by omega, sticky, sticky]
    have a : (n * 2 ^ 53) >>> (k + 53 + 1) = n >>> (k + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show k + 53 + 1 = (k + 1) + 53 from by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (by decide)]
    have b : (n * 2 ^ 53).testBit (k + 53) = n.testBit k := by rw [Nat.testBit_mul_two_pow]; simp
    have c : ((n * 2 ^ 53) % 2 ^ (k + 53) != 0) = (n % 2 ^ k != 0) := by
      rw [Nat.pow_add, Nat.mul_mod_mul_right]
      by_cases h : n % 2 ^ k = 0
      · rw [h]
      · rw [bne_iff_ne.2 h, bne_iff_ne.2 (Nat.mul_ne_zero h (by decide))]
    rw [a, b, c]
    exact Prod.ext rfl (by show (-53 : Int) + ((k + 53 + 1 : Nat) : Int) = 0 + ((k + 1 : Nat) : Int); omega)
  rw [small]
  unfold roundWithAccuracy
  rw [first]

/-- Lean multiplies a number below 2⁵³ by 1, and that's what this says too. -/
theorem ofNat_way (n : Nat) (lt : n < 2 ^ 64) : Float.ofNat n = if n < 0x20000000000000 then n.toUInt64.toFloat * 1 else n.toUInt64.toFloat := by
  have it : n.toUInt64.toFloat = .ofModel (Model.ofNat n) := by
    show Float.ofModel (Model.ofNat n.toUInt64.toNat) = _
    rw [show n.toUInt64.toNat = n from UInt64.toNat_ofNat_of_lt lt]
  show Float.ofScientific n false 0 = _
  unfold Float.ofScientific
  split
  · rename_i h; rw [ite_eq_left h.1]; exact congrArg (n.toUInt64.toFloat * ·) (by rfl)
  · rename_i h
    have big : 2 ^ 53 ≤ n := by omega
    rw [ite_eq_right (c := n < 0x20000000000000) (by omega), it]
    refine congrArg Float.ofModel ?_
    rw [ite_eq_right (by decide)]
    show Model.pack (UnpackedFloat.ofScientific .binary64 n 0) = Model.pack (normalize .binary64 (n : Int) 0 .positive)
    have pos : compare (n : Int) 0 = .gt := by rw [Int.compare_eq_gt]; omega
    unfold normalize; rw [pos]
    unfold UnpackedFloat.ofScientific
    rw [dite_eq_right (by omega), ite_eq_right (by decide), ite_eq_right (by show ¬ (0 : Int) < -(2048 + (n.log2 : Int)); omega), ite_eq_left (by decide)]
    show Model.pack (roundWithAccuracy .binary64 .positive ((n <<< 53) * 1) (-53) .exact) = Model.pack (UnpackedFloat.round .binary64 .positive n 0)
    rw [Nat.mul_one, Nat.shiftLeft_eq, round_zeros n big]

end LeanLean.Point
