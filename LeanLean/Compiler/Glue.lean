import LeanLean.Compiler.Middle

/-! # Layer 5: small steps for the command

The command in `Compile.lean` puts the proof for each function together out of these. Each one says what some part of the middle means, in the way that Lean
says it: that a sum of registers is `x + y`, or that comparing two registers answers `i < b.size`. Nobody has to read this file to know what the compiler promises.
Nothing in it is about a particular chip. -/

namespace LeanLean.Compile

variable {bits : Nat}

variable {xs : List Word} {gs : List (Got bits)} {a b : Num}

/-! ## Numbers -/

theorem arg_is (i : Nat) (w : Word) (h : xs[i]? = some w) : (Num.arg i).eval xs gs = w := by rw [Num.eval, h]; rfl
theorem word_is (k : Nat) (w : Word) (h : (gs[k]?.getD default).value = .word w) : (Num.got k).eval xs gs = w := by rw [Num.eval, h]; rfl
theorem byte_is (k : Nat) (v : UInt8) (h : (gs[k]?.getD default).value = .byte v.toBitVec) : (Num.got k).eval xs gs = v.toBitVec.setWidth 64 := by rw [Num.eval, h]; rfl
theorem lit_is (n : Nat) : (Num.lit n).eval xs gs = BitVec.ofNat 64 n := rfl

/-- What comes out of two numbers. The theorems below are this one, for each thing that a program can do with them. -/
theorem two_is {op : Op} {u v w : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) (is : op.eval u v = w) : (Num.two op a b).eval xs gs = w := by rw [Num.eval, ha, hb, is]

theorem add_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .add a b).eval xs gs = u + v := two_is ha hb rfl
theorem sub_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .sub a b).eval xs gs = u - v := two_is ha hb rfl
theorem mul_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .mul a b).eval xs gs = u * v := two_is ha hb rfl
theorem div_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .div a b).eval xs gs = u / v := two_is ha hb rfl
theorem mod_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .mod a b).eval xs gs = u % v := two_is ha hb rfl
theorem and_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .and a b).eval xs gs = u &&& v := two_is ha hb rfl
theorem or_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .or a b).eval xs gs = u ||| v := two_is ha hb rfl
theorem xor_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.two .xor a b).eval xs gs = u ^^^ v := two_is ha hb rfl
theorem not_is {u : Word} (ha : a.eval xs gs = u) : (Num.not a).eval xs gs = ~~~ u := by rw [Num.eval, ha]
theorem neg_is {u : Word} (ha : a.eval xs gs = u) : (Num.two .sub (.lit 0) a).eval xs gs = -u := two_is rfl ha (BitVec.zero_sub u)

/-! How far to move the bits. For a `UInt64` Lean takes only the lowest six bits of that, as the chip does. For a `BitVec` it takes all of it, so there it has to be below 64. -/

theorem shl_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Num.two .shl a b).eval xs gs = (u <<< v).toBitVec := two_is ha hb rfl
theorem shr_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Num.two .shr a b).eval xs gs = (u >>> v).toBitVec := two_is ha hb rfl

theorem far_is {n : Nat} (h : n < 64) : (BitVec.ofNat 64 n % 64 : Word).toNat = n := by
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : Word).toNat = 64 from rfl]; omega
theorem shl_is {u : Word} {n : Nat} (ha : a.eval xs gs = u) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n < 64) : (Num.two .shl a b).eval xs gs = u <<< n :=
  two_is ha hb (by rw [Op.eval, BitVec.shiftLeft_eq', far_is h])
theorem shr_is {u : Word} {n : Nat} (ha : a.eval xs gs = u) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n < 64) : (Num.two .shr a b).eval xs gs = u >>> n :=
  two_is ha hb (by rw [Op.eval, BitVec.ushiftRight_eq', far_is h])

/-! A `Nat` is a register as long as it's below 2⁶⁴. Adding and multiplying work anyway, because what doesn't fit is cut off on both sides. Dividing doesn't: there both numbers have to
fit. -/

theorem add_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.two .add a b).eval xs gs = BitVec.ofNat 64 (m + n) := two_is ha hb (BitVec.ofNat_add ..).symm
theorem sub_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n ≤ m) :
    (Num.two .sub a b).eval xs gs = BitVec.ofNat 64 (m - n) :=
  two_is ha hb (by apply BitVec.eq_of_toNat_eq; simp only [Op.eval, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
theorem mul_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.two .mul a b).eval xs gs = BitVec.ofNat 64 (m * n) := two_is ha hb (BitVec.ofNat_mul ..).symm
theorem div_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Num.two .div a b).eval xs gs = BitVec.ofNat 64 (m / n) :=
  two_is ha hb (by
    apply BitVec.eq_of_toNat_eq
    have := Nat.lt_of_le_of_lt (Nat.div_le_self m n) hm
    simp only [Op.eval, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt this])
theorem mod_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Num.two .mod a b).eval xs gs = BitVec.ofNat 64 (m % n) :=
  two_is ha hb (by
    apply BitVec.eq_of_toNat_eq
    have := Nat.lt_of_le_of_lt (Nat.mod_le m n) hm
    simp only [Op.eval, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt this])
theorem and_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.two .and a b).eval xs gs = BitVec.ofNat 64 (m &&& n) := two_is ha hb BitVec.ofNat_and.symm
theorem or_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.two .or a b).eval xs gs = BitVec.ofNat 64 (m ||| n) := two_is ha hb BitVec.ofNat_or.symm
theorem xor_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.two .xor a b).eval xs gs = BitVec.ofNat 64 (m ^^^ n) := two_is ha hb BitVec.ofNat_xor.symm
theorem shl_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n < 64) :
    (Num.two .shl a b).eval xs gs = BitVec.ofNat 64 (m <<< n) := by
  rw [shl_is ha hb h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
/-- A number that's too big for one instruction is made of two. -/
theorem lit_two (high low n : Nat) (is : high <<< 32 ||| low = n) : (Num.two .or (.two .shl (.lit high) (.lit 32)) (.lit low)).eval xs gs = BitVec.ofNat 64 n :=
  is ▸ or_nat (shl_nat (lit_is high) (lit_is 32) (by decide)) (lit_is low)
theorem shr_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n < 64) (hm : m < 2 ^ 64) :
    (Num.two .shr a b).eval xs gs = BitVec.ofNat 64 (m >>> n) := by
  rw [shr_is ha hb h]; apply BitVec.eq_of_toNat_eq
  have := Nat.lt_of_le_of_lt (Nat.shiftRight_le m n) hm
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt this]

/-- What's left over is below what was divided by, unless that was 0. -/
theorem rest_below (m n : Nat) : n = 0 ∨ m % n < n := (Nat.eq_zero_or_pos n).imp id (Nat.mod_lt m)

/-! Moving the bits further than there are any leaves 0. -/

theorem gone_nat {m n : Nat} (h : ¬ n < 64) (hm : m < 2 ^ 64) : m >>> n = 0 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
theorem gone_right {u : Word} {n : Nat} (h : ¬ n < 64) : u >>> n = 0 := BitVec.ushiftRight_eq_zero (by omega)
theorem gone_left {u : Word} {n : Nat} (h : ¬ n < 64) : u <<< n = 0 := BitVec.shiftLeft_eq_zero (by omega)
theorem nat_back {m k : Nat} (h : k ≤ m) (ha : a.eval xs gs = BitVec.ofNat 64 m) : a.eval xs gs = BitVec.ofNat 64 (m - k + k) := by
  rw [Nat.sub_add_cancel h, ha]
theorem bare_word {n : Nat} (small : n < 2 ^ 64) (h : a.eval xs gs = BitVec.ofNat 64 n) : a.eval xs gs = BitVec.ofFin ⟨n, small⟩ := by
  rw [h]; apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt small
theorem nat_of_word {w : Word} (h : a.eval xs gs = w) : a.eval xs gs = BitVec.ofNat 64 w.toNat := by rw [h]; simp
theorem nat_of_byte {v : UInt8} (h : a.eval xs gs = v.toBitVec.setWidth 64) : a.eval xs gs = BitVec.ofNat 64 v.toNat := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp

/-- Another way to write the same number. -/
theorem nat_as {n m : Nat} (is : n = m) (h : a.eval xs gs = BitVec.ofNat 64 m) : a.eval xs gs = BitVec.ofNat 64 n := is ▸ h

/-! Numbers of two and four bytes. A register has room for more, so what's on top gets cut off at the end: all the way up, and down again. With `k = 32`, that leaves the lowest 32 bits. -/

theorem short_cut {n k size : Nat} (h : a.eval xs gs = BitVec.ofNat 64 n) (is : 2 ^ (64 - k) = size) (hk : k < 64) :
    (Num.two .shr (.two .shl a (.lit k)) (.lit k)).eval xs gs = BitVec.ofNat 64 (n % size) := by
  subst is
  simp only [Num.eval, Op.eval, h]
  have e : (BitVec.ofNat 64 k % 64#64).toNat = k := by simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := 64) (by decide), Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  have e' : (BitVec.ofNat 64 k % 64).toNat = k := e
  rw [e']
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_mul_mod]
  have two : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have less : n % 2 ^ (64 - k) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [two, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos k), ← two, Nat.mod_eq_of_lt less]
/-- `x - y`, and if that's below 0, it goes on from the top. -/
theorem short_less {x y k size : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 x) (hb : b.eval xs gs = BitVec.ofNat 64 y) (is : 2 ^ (64 - k) = size) (hk : k < 64) (small : y ≤ size) :
    (Num.two .shr (.two .shl (.two .sub a b) (.lit k)) (.lit k)).eval xs gs = BitVec.ofNat 64 ((size - y + x) % size) := by
  have dvd : size ∣ 2 ^ 64 := is ▸ Nat.pow_dvd_pow 2 (by omega)
  have le : size ≤ 2 ^ 64 := Nat.le_of_dvd (by decide) dvd
  have h : (Num.two .sub a b).eval xs gs = BitVec.ofNat 64 (2 ^ 64 - y + x) := two_is ha hb (by
    apply BitVec.eq_of_toNat_eq; simp only [Op.eval, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [short_cut h is hk]; congr 1
  obtain ⟨c, hc⟩ := dvd
  have : 2 ^ 64 - y + x = size - y + x + size * (c - 1) := by
    have : 0 < c := Nat.pos_of_ne_zero fun h => by subst h; simp at hc
    have : size * c = size * (c - 1) + size := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [this, Nat.add_mul_mod_self_left]
theorem short_not {x k size : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 x) (is : 2 ^ (64 - k) = size) (hk : k < 64) (small : x < size) :
    (Num.two .shr (.two .shl (.not a) (.lit k)) (.lit k)).eval xs gs = BitVec.ofNat 64 (size - 1 - x) := by
  have dvd : size ∣ 2 ^ 64 := is ▸ Nat.pow_dvd_pow 2 (by omega)
  have le : size ≤ 2 ^ 64 := Nat.le_of_dvd (by decide) dvd
  have h : (Num.not a).eval xs gs = BitVec.ofNat 64 (2 ^ 64 - 1 - x) := by
    rw [not_is ha]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_not, BitVec.toNat_ofNat]; omega
  rw [short_cut h is hk]; congr 1
  obtain ⟨c, hc⟩ := dvd
  have : 2 ^ 64 - 1 - x = size - 1 - x + size * (c - 1) := by
    have : 0 < c := Nat.pos_of_ne_zero fun h => by subst h; simp at hc
    have : size * c = size * (c - 1) + size := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
/-! In a cell, such a number is two or four bytes. The code loads them one by one and puts them together, the lowest one first. -/

/-- **Math:** n mod 2ˢ⁺⁸ = (n mod 2ˢ) + (⌊n / 2ˢ⌋ mod 256) · 2ˢ

**English:** the lowest bytes of a number are in one register, and the next byte is in another one. Move that one up and lay it over the first, and there's one byte more of the number. -/
theorem next_byte {n s : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 (n % 2 ^ s)) (hb : b.eval xs gs = BitVec.ofNat 64 (n / 2 ^ s % 256)) (h : s < 64) :
    (Num.two .or a (.two .shl b (.lit s))).eval xs gs = BitVec.ofNat 64 (n % 2 ^ (s + 8)) := by
  rw [or_nat ha (shl_nat hb (lit_is s) h)]; congr 1
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s)), Nat.shiftLeft_eq, Nat.pow_add, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]
/-- What byte `j` of a number says, once it's in a register. -/
theorem byte_of_number {k n j : Nat} (h : (gs[k]?.getD default).value = .byte (UInt8.ofNat (n / 2 ^ j)).toBitVec) : (Num.got k).eval xs gs = BitVec.ofNat 64 (n / 2 ^ j % 256) := by
  rw [byte_is k _ h]; apply BitVec.eq_of_toNat_eq; simp
theorem first_byte {k n : Nat} (h : (gs[k]?.getD default).value = .byte (UInt8.ofNat (n / 2 ^ 0)).toBitVec) : (Num.got k).eval xs gs = BitVec.ofNat 64 (n % 2 ^ 8) := by
  rw [byte_of_number h, Nat.pow_zero, Nat.div_one]
/-- Those were all of its bytes. -/
theorem all_bytes {n s : Nat} (small : n < 2 ^ s) (h : a.eval xs gs = BitVec.ofNat 64 (n % 2 ^ s)) : a.eval xs gs = BitVec.ofNat 64 n := by rwa [Nat.mod_eq_of_lt small] at h

theorem u64_of_u32 {x : UInt32} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toUInt64.toBitVec := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp
theorem u64_of_u16 {x : UInt16} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toUInt64.toBitVec := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp
theorem low_of_u32 {x : UInt32} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.low xs gs = x.toUInt8.toBitVec := by
  rw [Num.low, h]; apply BitVec.eq_of_toNat_eq; simp
theorem low_of_u16 {x : UInt16} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.low xs gs = x.toUInt8.toBitVec := by
  rw [Num.low, h]; apply BitVec.eq_of_toNat_eq; simp

theorem char_small (c : Char) : c.toNat < 4294967296 := c.val.toNat_lt
theorem char_same {x y : Char} : x.toNat = y.toNat ↔ x = y := Char.toNat_inj
theorem char_below {x y : Char} : x.toNat < y.toNat ↔ x < y := (Char.lt_def.trans UInt32.lt_iff_toNat_lt).symm

/-! Bytes. What's in a register can be more than the byte, as long as only the lowest eight bits get used. `byte` cuts the rest off. -/

theorem cut_is {v : UInt8} (h : a.low xs gs = v.toBitVec) : (Num.byte a).eval xs gs = v.toBitVec.setWidth 64 := by rw [Num.eval]; exact congrArg _ h
theorem low_clean {v : UInt8} (h : a.eval xs gs = v.toBitVec.setWidth 64) : a.low xs gs = v.toBitVec := by rw [Num.low, h]; simp
theorem low_word {w : UInt64} (h : a.eval xs gs = w.toBitVec) : a.low xs gs = w.toUInt8.toBitVec := by rw [Num.low, h]; simp
theorem low_lit (n : Nat) (v : UInt8) (h : BitVec.ofNat 8 n = v.toBitVec) : (Num.lit n).low xs gs = v.toBitVec := by rw [Num.low, Num.eval, ← h]; simp
theorem low_add {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .add a b).low xs gs = (u + v).toBitVec := by
  rw [Num.low, Num.eval, Op.eval, BitVec.setWidth_add _ _ (by decide)]; exact congr (congrArg _ ha) hb
theorem low_sub {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .sub a b).low xs gs = (u - v).toBitVec := by
  refine Eq.trans ?_ (congr (congrArg _ ha) hb : a.low xs gs - b.low xs gs = _)
  apply BitVec.eq_of_toNat_eq
  simp only [Num.low, Num.eval, Op.eval, BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
theorem low_mul {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .mul a b).low xs gs = (u * v).toBitVec := by
  rw [Num.low, Num.eval, Op.eval, BitVec.setWidth_mul _ _ (by decide)]; exact congr (congrArg _ ha) hb
theorem low_and {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .and a b).low xs gs = (u &&& v).toBitVec := by
  rw [Num.low, Num.eval, Op.eval, BitVec.setWidth_and]; exact congr (congrArg _ ha) hb
theorem low_or {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .or a b).low xs gs = (u ||| v).toBitVec := by
  rw [Num.low, Num.eval, Op.eval, BitVec.setWidth_or]; exact congr (congrArg _ ha) hb
theorem low_xor {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.two .xor a b).low xs gs = (u ^^^ v).toBitVec := by
  rw [Num.low, Num.eval, Op.eval, BitVec.setWidth_xor]; exact congr (congrArg _ ha) hb
theorem low_not {u : UInt8} (ha : a.low xs gs = u.toBitVec) : (Num.not a).low xs gs = (~~~ u).toBitVec := by
  rw [Num.low, Num.eval, BitVec.setWidth_not (by decide)]; exact congrArg _ ha
theorem low_neg {u : UInt8} (ha : a.low xs gs = u.toBitVec) : (Num.two .sub (.lit 0) a).low xs gs = (-u).toBitVec :=
  (low_sub (u := 0) (low_lit 0 0 rfl) ha).trans (congrArg _ (UInt8.zero_sub u))

/-! Moving a `UInt8`'s bits: there, only the lowest three bits say how far. To the left, what falls out on top doesn't matter. To the right, there have to be zeros in front. -/

/-- The lowest three bits. -/
theorem three {v : UInt8} (hb : b.low xs gs = v.toBitVec) : (Num.two .and b (.lit 7)).eval xs gs = BitVec.ofNat 64 (v.toNat % 8) := by
  have e : (b.eval xs gs).toNat % 256 = v.toNat := by simpa [Num.low] using congrArg BitVec.toNat hb
  apply BitVec.eq_of_toNat_eq
  rw [Num.eval, Num.eval, Op.eval, BitVec.toNat_and, show (BitVec.ofNat 64 7).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]; omega
theorem three_lit (n : Nat) (v : UInt8) (h : v.toNat % 8 = n) : (Num.lit n).eval xs gs = BitVec.ofNat 64 (v.toNat % 8) := by rw [Num.eval, h]
theorem low_shl {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.eval xs gs = BitVec.ofNat 64 (v.toNat % 8)) : (Num.two .shl a b).low xs gs = (u <<< v).toBitVec := by
  have e : (a.eval xs gs).toNat % 256 = u.toNat := by simpa [Num.low] using congrArg BitVec.toNat ha
  rw [Num.low, shl_is rfl hb (by omega)]
  apply BitVec.eq_of_toNat_eq
  have : (u <<< v).toNat = u.toNat * 2 ^ (v.toNat % 8) % 256 := by rw [UInt8.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show (u <<< v).toBitVec.toNat = (u <<< v).toNat from rfl, this, ← e]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by decide, show (2 : Nat) ^ 8 = 256 by decide, Nat.mod_mul_right_mod, Nat.mod_mul_mod]
theorem shr_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = BitVec.ofNat 64 (v.toNat % 8)) :
    (Num.two .shr a b).eval xs gs = (u >>> v).toBitVec.setWidth 64 := by
  rw [shr_is ha hb (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_setWidth, show (u >>> v).toBitVec.toNat = (u >>> v).toNat from rfl, UInt8.toNat_shiftRight]
  have := Nat.lt_of_le_of_lt (Nat.shiftRight_le u.toNat (v.toNat % 8)) u.toNat_lt
  rw [show u.toBitVec.toNat = u.toNat from rfl, Nat.mod_eq_of_lt (Nat.lt_trans u.toNat_lt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))]

/-! If two bytes have zeros in front, so has what comes out of these. -/

theorem div_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .div a b).eval xs gs = (u / v).toBitVec.setWidth 64 := two_is ha hb (by
    apply BitVec.eq_of_toNat_eq
    have hu := u.toNat_lt; have hv := v.toNat_lt; have := Nat.lt_of_le_of_lt (Nat.div_le_self u.toNat v.toNat) hu
    simp only [Op.eval, BitVec.toNat_udiv, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, UInt8.toNat_div]
    rw [Nat.mod_eq_of_lt (show u.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))])
theorem mod_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .mod a b).eval xs gs = (u % v).toBitVec.setWidth 64 := two_is ha hb (by
    apply BitVec.eq_of_toNat_eq
    have hu := u.toNat_lt; have hv := v.toNat_lt; have := Nat.lt_of_le_of_lt (Nat.mod_le u.toNat v.toNat) hu
    simp only [Op.eval, BitVec.toNat_umod, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, UInt8.toNat_mod]
    rw [Nat.mod_eq_of_lt (show u.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))])
theorem and_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .and a b).eval xs gs = (u &&& v).toBitVec.setWidth 64 := two_is ha hb BitVec.setWidth_and.symm
theorem or_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .or a b).eval xs gs = (u ||| v).toBitVec.setWidth 64 := two_is ha hb BitVec.setWidth_or.symm
theorem xor_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .xor a b).eval xs gs = (u ^^^ v).toBitVec.setWidth 64 := two_is ha hb BitVec.setWidth_xor.symm

/-! Places in memory. -/

/-- If the code works out the number `w`, then that's the address that it ends up at. -/
theorem place_is {p : Place} {w : Word} {at_ : Address bits} (h : p.number xs gs = w) (is : w.setWidth bits = at_) : p.eval xs gs = at_ := by rw [Place.eval, h, is]

/-- If an address has 64 bits, it's the number itself. -/
theorem same_width {w : Word} (h : a.eval xs gs = w) : a.eval xs gs = w.setWidth 64 := by rw [h, BitVec.setWidth_eq]

/-! Several numbers. -/

theorem none_are : ([] : List Num).map (·.eval xs gs) = [] := rfl
theorem more_are {as : List Num} {w : Word} {ws : List Word} (h : a.eval xs gs = w) (rest : as.map (·.eval xs gs) = ws) :
    (a :: as).map (·.eval xs gs) = w :: ws := by rw [List.map_cons, h, rest]

/-! ## Choices -/

theorem same_word {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Cond.same a b).holds xs gs ↔ u = v := by rw [Cond.holds, ha, hb]

theorem same_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Cond.same a b).holds xs gs ↔ u = v :=
  (same_word ha hb).trans UInt64.toBitVec_inj
theorem below_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Cond.below a b).holds xs gs ↔ u < v := by
  rw [Cond.holds, ha, hb]; exact UInt64.lt_iff_toNat_lt.symm

theorem same_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Cond.same a b).holds xs gs ↔ u = v := by
  refine (same_word ha hb).trans ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (BitVec.setWidth 8) h
  simpa [UInt8.toBitVec_inj] using this
theorem below_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Cond.below a b).holds xs gs ↔ u < v := by
  rw [Cond.holds, ha, hb, UInt8.lt_iff_toNat_lt]; simp

theorem same_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Cond.same a b).holds xs gs ↔ m = n := by
  refine (same_word ha hb).trans ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega
theorem below_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Cond.below a b).holds xs gs ↔ m < n := by
  rw [Cond.holds, ha, hb]; simp only [BitVec.toNat_ofNat]; omega

/-- A `Bool` is 1 or 0. So asking for it is asking whether it isn't 0. -/
theorem is_no {v : Bool} (h : a.eval xs gs = if v then 1 else 0) : (Cond.same a (.lit 0)).holds xs gs ↔ ¬ v = true := by
  rw [Cond.holds, h]; cases v <;> simp [Num.eval]

theorem yes_is : (Num.lit 1).eval xs gs = if true then 1 else 0 := rfl
theorem no_is : (Num.lit 0).eval xs gs = if false then 1 else 0 := rfl

/-! What a question says about the code: the first answer, or the second one. `flip` is for questions that the machine asks the other way around. -/

theorem goes_yes {c : Cond} {p : Prop} (is : c.holds xs gs ↔ p) (h : p) : c.holds xs gs := is.2 h
theorem goes_no {c : Cond} {p : Prop} (is : c.holds xs gs ↔ p) (h : ¬ p) : ¬ c.holds xs gs := fun h' => h (is.1 h')
theorem flip_yes {c : Cond} {p : Prop} (is : c.holds xs gs ↔ ¬ p) (h : p) : ¬ c.holds xs gs := fun h' => is.1 h' h
theorem flip_no {c : Cond} {p : Prop} (is : c.holds xs gs ↔ ¬ p) (h : ¬ p) : c.holds xs gs := is.2 h

/-! ## Steps -/

theorem load_does {g : Nat} {p : Place} {w : Address bits} {v : Byte} (hp : p.eval xs gs = w) (hv : (gs[g]?.getD default).value = .byte v) :
    (Step.load p).act xs gs g = .got w v := by rw [Step.act, hp, hv]; rfl
theorem store_does {g : Nat} {p : Place} {w : Address bits} {v : Byte} (hp : p.eval xs gs = w) (hv : a.low xs gs = v) :
    (Step.store p a).act xs gs g = .put w v := by rw [Step.act, hp, hv]
theorem loadWord_does {g : Nat} {p : Place} {w : Address bits} {v : Word} (hp : p.eval xs gs = w) (hv : (gs[g]?.getD default).value = .word v) :
    (Step.loadWord p).act xs gs g = .gotWord w v := by rw [Step.act, hp, hv]; rfl
theorem storeWord_does {g : Nat} {p : Place} {w : Address bits} {v : Word} (hp : p.eval xs gs = w) (hv : a.eval xs gs = v) :
    (Step.storeWord p a).act xs gs g = .putWord w v := by rw [Step.act, hp, hv]
theorem call_does {g : Nat} {f : Option Nat} {args : List Num} {kept info : Nat} (got : Got bits) (h : gs[info]?.getD default = got) :
    (Step.call f args kept info).act xs gs g = .called got.gave got.lent got.back := by rw [Step.act, h]

theorem note_does {g : Nat} : (Step.note a).act xs gs g = .called .empty [] .empty := rfl

theorem nothing_more (g : Nat) : acts xs gs g [] = [] := rfl
/-- Forgetting something isn't an act, and putting it away isn't one either. Every other step is. -/
def _root_.LeanLean.Compile.Step.isAct : Step → Bool
  | .forget _ | .save .. => false
  | _ => true
theorem and_then {g : Nat} {s : Step} {ss : List Step} {act : Act bits} {as : List (Act bits)} (is : s.isAct = true) (h : s.act xs gs g = act) (rest : acts xs gs (s.after g) ss = as) :
    acts xs gs g (s :: ss) = act :: as := by
  rw [acts, h, rest]
  · rintro keep rfl; cases is
  · rintro k at_ rfl; cases is
theorem and_forget {g : Nat} {keep : List Nat} {ss : List Step} {as : List (Act bits)} (rest : acts xs gs g ss = as) : acts xs gs g (.forget keep :: ss) = as := rest

theorem and_save {g k at_ : Nat} {ss : List Step} {as : List (Act bits)} (rest : acts xs gs g ss = as) : acts xs gs g (.save k at_ :: ss) = as := rest

theorem Gets.save {T : Target bits} {whole : Entry} {fns : List Fn} {g k at_ : Nat} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.save k at_ :: ss) := rest
theorem Gets.forget {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {keep : List Nat} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.forget keep :: ss) := rest
theorem Gets.nil {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} : Gets T whole fns xs gs g [] := trivial
theorem Gets.load {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step} (v : Byte)
    (is : (gs[g]?.getD default).value = .byte v) (rest : Gets T whole fns xs gs (g + 1) ss) : Gets T whole fns xs gs g (.load p :: ss) := ⟨⟨v, is⟩, rest⟩
theorem Gets.store {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.store p a :: ss) := rest
theorem Gets.loadWord {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step} (w : Word)
    (is : (gs[g]?.getD default).value = .word w) (rest : Gets T whole fns xs gs (g + 1) ss) : Gets T whole fns xs gs g (.loadWord p :: ss) := ⟨⟨w, is⟩, rest⟩
theorem Gets.storeWord {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.storeWord p a :: ss) := rest
theorem Gets.note {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {ss : List Step} (w : Word) (is : (gs[g]?.getD default).value = .word w)
    (same : a.eval xs gs = w) (rest : Gets T whole fns xs gs (g + 1) ss) : Gets T whole fns xs gs g (.note a :: ss) := ⟨same ▸ is, rest⟩
theorem Gets.call {T : Target bits} {whole : Entry} {fns : List Fn} {g : Nat} {f : Option Nat} {args : List Num} {kept info : Nat} {ss : List Step}
    (answers : Answers T (codeOf whole fns f) (isFar fns f) (args.map (·.eval xs gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept)
    (rest : Gets T whole fns xs gs (g + kept) ss) : Gets T whole fns xs gs g (.call f args kept info :: ss) := ⟨answers, rest⟩

/-- What a function answers is what its promise says. -/
theorem Answers.of_works {T : Target bits} {code : Entry} {far : Prop} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [i : Passed α bits] [j : Passed β bits]
    (x : α) (y : β) (w : Works T code x y info.stack far) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code far args got second info kept :=
  ⟨α, β, i, j, x, y, w, words.symm, answer, more, gave, lent, back⟩

/-! ## Memory that comes with several arguments -/

theorem only_first {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) {c : Piece bits} (h : Passed.memory x = c) (rest : (Passed.memory y : Piece bits) = .empty) :
    Passed.memory (x, y) = c := by
  show (Passed.memory x).join (Passed.memory y) = c
  rw [h, rest]; funext a; simp [Piece.join, Piece.empty]
theorem not_first {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) {c : Piece bits} (h : (Passed.memory x : Piece bits) = .empty) (rest : Passed.memory y = c) :
    Passed.memory (x, y) = c := by
  show (Passed.memory x).join (Passed.memory y) = c
  rw [h, rest]; funext a; simp [Piece.join, Piece.empty]

/-- If one of the two has no memory, they share none. -/
theorem apart_none {a b : Piece bits} (h : a = .empty) : a.Apart b := fun _ => .inl (by rw [h]; rfl)
theorem apart_none' {a b : Piece bits} (h : b = .empty) : a.Apart b := fun _ => .inr (by rw [h]; rfl)

theorem same_piece {a b : Piece bits} (h : a = b) : (Erased.mk a).out = (Erased.mk b).out := by rw [h]
/-! ## Several pieces at once -/

theorem join_none {a b : Piece bits} (h : b = .empty) : a.join b = a := by rw [h]; funext x; simp [Piece.join, Piece.empty]
theorem none_join {a b : Piece bits} (h : a = .empty) : a.join b = b := by rw [h]; funext x; simp [Piece.join, Piece.empty]
theorem both_none {a b : Piece bits} (h : a = .empty) (h' : b = .empty) : a.join b = .empty := by rw [h, h']; funext x; simp [Piece.join, Piece.empty]

/-- Two pieces came as one. Cut the first one out, and what's left is the second one. -/
theorem first_part {a b : Piece bits} : (Erased.mk a).out.PartOf (Erased.mk (a.join b)).out := by
  intro x v h; rw [Erased.out_mk] at h ⊢; simp [Piece.join, h]
theorem second_rest {a b : Piece bits} (h : a.Apart b) : (Erased.mk ((Erased.mk (a.join b)).out.without (Erased.mk a).out)).out = (Erased.mk b).out := by
  simp only [Erased.out_mk]
  funext x; rcases h x with h | h <;> cases h' : a x <;> simp_all [Piece.without, Piece.join]
theorem joined {a b : Piece bits} : (Erased.mk ((Erased.mk a).out.join (Erased.mk b).out)).out = (Erased.mk (a.join b)).out := by simp only [Erased.out_mk]

theorem apart_from {a b c : Piece bits} (h : a.Apart b) (h' : a.Apart c) : a.Apart (b.join c) := fun x => (h x).elim .inl fun hb => (h' x).elim .inl fun hc => .inr (by simp [Piece.join, hb, hc])
theorem apart_from' {a b c : Piece bits} (h : a.Apart c) (h' : b.Apart c) : (a.join b).Apart c := (apart_from h.symm h'.symm).symm

theorem is_out {a b : Piece bits} (h : a = b) : a = (Erased.mk b).out := by rw [h, Erased.out_mk]
theorem on_loan {ls : List (Piece bits)} (i : Nat) {l : Piece bits} (h : ls[i]? = some l) : (Erased.mk l).out ∈ ls := by
  rw [Erased.out_mk]; exact List.mem_of_getElem? h

/-! ## Choices in the Lean function

What a Lean function does is worked out one step at a time, and most steps are true by definition. A choice isn't: it takes the answer to the question. -/

/-- The code comes back with `y`, and `y` is the function's answer. -/
theorem Works.answers {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {bytes : Entry} {x : α} {y y' : β} {n : Nat} {far : Prop} (h : y = y')
    (w : Works T bytes x y' n far) : Works T bytes x y n far := h ▸ w

/-- Are these the same bytes? It goes through them one by one, so that Lean's proof checker can do it for very long code too. -/
def sameBytes : List Byte → List Byte → Bool
  | [], [] => true
  | a :: as, b :: bs => bif Nat.beq a.toNat b.toNat then sameBytes as bs else false
  | _, _ => false
theorem sameBytes_eq : ∀ {a b : List Byte}, sameBytes a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    rw [sameBytes] at h
    cases e : Nat.beq a.toNat b.toNat with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; rw [BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e), sameBytes_eq h]

theorem whole_answers {β : Type} [Passed β bits] {y y' : β} (h : y = y') (w : Passed.whole bits y') : Passed.whole bits y := h ▸ w

theorem ite_yes (c : Prop) (d : Decidable c) {α : Sort _} (x y : α) (h : c) : @ite α c d x y = x := ite_eq_left h
theorem ite_no (c : Prop) (d : Decidable c) {α : Sort _} (x y : α) (h : ¬ c) : @ite α c d x y = y := ite_eq_right h
theorem dite_yes (c : Prop) (d : Decidable c) {α : Sort _} (x : c → α) (y : ¬ c → α) (h : c) : @dite α c d x y = x h := dite_eq_left h
theorem dite_no (c : Prop) (d : Decidable c) {α : Sort _} (x : c → α) (y : ¬ c → α) (h : ¬ c) : @dite α c d x y = y h := dite_eq_right h
theorem ndrec_same {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : b = a) : @Eq.ndrec_symm α a (fun _ => β) m b h = m := by cases h; rfl
theorem ndrec_same' {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : a = b) : @Eq.ndrec α a (fun _ => β) m b h = m := by cases h; rfl
theorem rec_same {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : a = b) : @Eq.rec α a (fun _ _ => β) m b h = m := by cases h; rfl
theorem before_it {n : Nat} (h : ¬ n = 0) : n = (n - 1) + 1 := by omega
theorem not_true {b : Bool} (h : ¬ b = true) : b = false := by simpa using h
theorem not_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]
theorem and_yes {a b : Bool} (h : a = true) (h' : b = true) : (a && b) = true := by rw [h, h']; rfl
theorem back_to {α : Sort _} {p : α → Prop} {a b : α} (h : a = b) (there : p b) : p a := h ▸ there
theorem ite_by {α : Sort _} (p : Prop) (d : Decidable p) (a b : α) : @ite α p d a b = @ite α (@decide p d = true) (instDecidableEqBool _ true) a b := by
  by_cases h : p <;> simp [h]
theorem dite_by {α : Sort _} (p : Prop) (d : Decidable p) (a : p → α) (b : ¬p → α) : @dite α p d a b =
    @dite α (@decide p d = true) (instDecidableEqBool _ true) (fun h => a (of_decide_eq_true h)) (fun h => b (fun hp => h (decide_eq_true hp))) := by
  by_cases h : p <;> simp [h]
theorem decide_dite {q p : Prop} (d : Decidable p) (a : p → Decidable q) (b : ¬p → Decidable q) :
    @decide q (@dite _ p d a b) = @dite Bool p d (fun h => @decide q (a h)) (fun h => @decide q (b h)) := by
  by_cases h : p <;> simp [h]
theorem decide_ite {q p : Prop} (d : Decidable p) (a b : Decidable q) : @decide q (@ite _ p d a b) = @ite Bool p d (@decide q a) (@decide q b) := by
  by_cases h : p <;> simp [h]
theorem decide_back {p q : Prop} (h : p = q) (a : Decidable p) (b : Decidable q) : @decide q b = @decide p a := by subst h; exact congrArg (@decide p) (Subsingleton.elim b a)
theorem by_deciding {α : Sort _} {p : Prop} (d : Decidable p) (f : Decidable p → α) : f d = @dite α p d (fun h => f (.isTrue h)) (fun h => f (.isFalse h)) :=
  match d with | .isTrue _ => rfl | .isFalse _ => rfl
theorem reflects_yes {p : Prop} {b : Bool} (h : b.Reflects p) (yes : b = true) : p := by subst yes; exact h
theorem reflects_no {p : Prop} {b : Bool} (h : b.Reflects p) (no : b = false) : ¬p := by subst no; exact h
theorem and_go {a b : Bool} (h : a = true) : (a && b) = b := by rw [h]; rfl
theorem or_go {a b : Bool} (h : a = false) : (a || b) = b := by rw [h]; rfl
theorem and_no {a b : Bool} (h : a = false) : (a && b) = false := by rw [h]; rfl
theorem and_no' {a b : Bool} (h : b = false) : (a && b) = false := by rw [h]; cases a <;> rfl
theorem or_yes {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_yes' {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl
theorem or_no {a b : Bool} (h : a = false) (h' : b = false) : (a || b) = false := by rw [h, h']; rfl
theorem bang_yes {a : Bool} (h : a = false) : (!a) = true := by rw [h]; rfl
theorem bang_no {a : Bool} (h : a = true) : (!a) = false := by rw [h]; rfl
theorem two_pow (n : Nat) : 2 ^ n = 1 <<< n := (Nat.one_shiftLeft n).symm
theorem ble_yes {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h
theorem ble_no {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')
theorem beq_yes {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b
theorem beq_no {a b : Nat} (h : ¬ a = b) : Nat.beq a b = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
theorem cond_yes {α : Sort _} {b : Bool} (x y : α) (h : b = true) : cond b x y = x := by rw [h]; rfl
theorem cond_no {α : Sort _} {b : Bool} (x y : α) (h : b = false) : cond b x y = y := by rw [h]; rfl
theorem and_no_left {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun h' => h h'.1
theorem and_no_right {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun h' => h h'.2
theorem or_neither {p q : Prop} (h : ¬ p) (h' : ¬ q) : ¬ (p ∨ q) := (·.elim h h')
theorem no_items.{u} {α : Type u} (xs : Array α) : (xs = #[]) = (xs.size = 0) := propext Array.size_eq_zero_iff.symm
theorem no_items'.{u} {α : Type u} (xs : Array α) : (#[] = xs) = (xs.size = 0) := propext ⟨fun h => h ▸ rfl, fun h => (Array.eq_empty_of_size_eq_zero h).symm⟩
theorem swap_yes {a b : Prop} (h : a = b) (h' : b) : a := h ▸ h'
theorem swap_no {a b : Prop} (h : a = b) (h' : ¬ b) : ¬ a := h ▸ h'
theorem same_bool {a b : Bool} (h : a = true) : (a = b) = (b = true) := by subst h; exact propext eq_comm
theorem same_bool' {a b : Bool} (h : a = false) : (a = b) = ¬ b = true := by subst h; cases b <;> simp
theorem no_less {n m : Nat} (h : ¬ m ≤ n) : n - m = 0 := by omega

theorem low_nat {xs : List Word} {gs : List (Got bits)} {a : Num} {n : Nat} (h : a.eval xs gs = BitVec.ofNat 64 n) : a.low xs gs = (UInt8.ofNat n).toBitVec := by
  rw [Num.low, h]; apply BitVec.eq_of_toNat_eq; simp

/-! ## One way through a tree -/

/-- Follow the tree for these answers: the questions and the steps on the way, how many things it got by then, and where that ends. -/
def Tree.follow : Tree → List Bool → Nat → List Cond × List Step × Nat × Tree
  | .step s rest, as, g => let (cs, ss, e) := rest.follow as (s.after g); (cs, s :: ss, e)
  | .choose c yes no, a :: as, g => let (cs, e) := if a then yes.follow as g else no.follow as g; (c :: cs, e)
  | t, _, g => ([], [], g, t)

/-- **English:** these are the right answers to these questions. -/
def Agree (xs : List Word) (gs : List (Got bits)) : List Cond → List Bool → Prop
  | c :: cs, a :: as => (if a then c.holds xs gs else ¬ c.holds xs gs) ∧ Agree xs gs cs as
  | _, _ => True

theorem agree_nil : Agree xs gs [] [] := trivial
theorem agree_yes {c : Cond} {cs : List Cond} {as : List Bool} (h : c.holds xs gs) (rest : Agree xs gs cs as) : Agree xs gs (c :: cs) (true :: as) := ⟨h, rest⟩
theorem agree_no {c : Cond} {cs : List Cond} {as : List Bool} (h : ¬ c.holds xs gs) (rest : Agree xs gs cs as) : Agree xs gs (c :: cs) (false :: as) := ⟨h, rest⟩

theorem Takes.follow {xs : List Word} {gs : List (Got bits)} (t : Tree) (as : List Bool) (g : Nat) (right : Agree xs gs (t.follow as g).1 as) :
    Takes xs gs g t (t.follow as g).2.1 (t.follow as g).2.2.1 (t.follow as g).2.2.2 := by
  induction t generalizing as g with
  | step s rest ih => exact .step (ih as _ right)
  | choose c yes no ihy ihn =>
    cases as with
    | nil => exact .here
    | cons a as =>
      cases a with
      | true => exact .yes right.1 (ihy as g right.2)
      | false => exact .no right.1 (ihn as g right.2)
  | done | again => exact .here

theorem Takes.of {xs : List Word} {gs : List (Got bits)} (t : Tree) (as : List Bool) {cs : List Cond} {ss : List Step} {g : Nat} {e : Tree}
    (is : t.follow as 0 = (cs, ss, g, e)) (right : Agree xs gs cs as) : Takes xs gs 0 t ss g e := by
  have := Takes.follow (xs := xs) (gs := gs) t as 0 (by rw [is]; exact right)
  rwa [is] at this

theorem on_loan' {ls : List (Piece bits)} (i : Nat) {l : Piece bits} {c : Erased (Piece bits)} (h : ls[i]? = some l) (is : c.out = l) : c.out ∈ ls := by
  rw [is]; exact List.mem_of_getElem? h

theorem loans_none {ls : List (Piece bits)} : ∀ l ∈ ([] : List (Piece bits)), l ∈ ls := nofun
theorem loans_more {ls looks : List (Piece bits)} {l : Piece bits} (i : Nat) (h : ls[i]? = some l) (rest : ∀ k ∈ looks, k ∈ ls) : ∀ k ∈ l :: looks, k ∈ ls := by
  intro k hk; rcases List.mem_cons.1 hk with rfl | hk
  · exact List.mem_of_getElem? h
  · exact rest k hk

/-! ## Calls -/

/-- What the function got as number `k`. -/
abbrev gotAt (gs : List (Got bits)) (k : Nat) : Got bits := gs[k]?.getD default
theorem only_one (ws : List Word) (second : Got bits) : 2 ≤ 1 → ws[1]? = some second.value.full := fun h => absurd h (by decide)
theorem none_kept (ws : List Word) (i : Nat) (k : Nat) (got : Got bits) : k + 1 ≤ 0 → ws[i]? = some got.value.full := fun h => absurd h (Nat.not_succ_le_zero k)

/-- What several arguments are made of is what each of them is made of, one after the other. -/
theorem words_pair {α β : Type} [Passed α bits] [Passed β bits] {x : α} {y : β} {a b : List Word} (h : a = Passed.words bits x) (h' : b = Passed.words bits y) :
    a ++ b = Passed.words bits (x, y) := h ▸ h' ▸ rfl

/-- A function that somebody proved by itself. All of it comes after the caller. -/
theorem Answers.of_returns {T : Target bits} {code : List Byte} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (r : Returns T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code (true = true) args got second info kept :=
  .of_works x y (far := true = true) ⟨fun place back s e out => (Works.of_returns r).runs place back s e fun _ => out rfl, r.yours, r.over⟩
    words answer more gave lent back

/-- A function that this compiler made. It can be anywhere in the code. -/
theorem Answers.of_from {T : Target bits} {code : Entry} {far : Prop} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (r : ComesFrom T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code far args got second info kept :=
  .of_works x y (far := far) ⟨fun place back s e _ => r.works.runs place back s e nofun, r.works.yours, r.works.over⟩ words answer more gave lent back

/-- For a function that calls itself, the promise is the one about something smaller. It's the same for functions that call each other. -/
theorem Answers.of_self {T : Target bits} {code : Entry} {far : Prop} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (w : Works T code x y info.stack False) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code far args got second info kept :=
  .of_works x y (far := far) ⟨fun place back s e _ => w.runs place back s e nofun, w.yours, w.over⟩ words answer more gave lent back

/-- What comes back is part of what was handed over. The others in the same call had no memory to hand over. -/
theorem yours_too {α : Type} [Passed α bits] {x : α} {gave back : Piece bits} (h : Passed.memory x = gave) (yours : ∀ a, back.Has a → (Passed.memory x).Has a) :
    ∀ a, back.Has a → gave.Has a := h ▸ yours

theorem keeps_too {α : Type} [Passed α bits] {x : α} {gave back : Piece bits} (h : Passed.memory x = gave) (keeps : ∀ a, (Passed.memory x).Has a → back.Has a) :
    ∀ a, gave.Has a → back.Has a := h ▸ keeps

/-- Two ways to say where a function starts. -/
theorem Works.moved {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {a b : Nat} {x : α} {y : β} {n : Nat} {far : Prop} (h : a = b)
    (w : Works T ⟨code, b⟩ x y n far) : Works T ⟨code, a⟩ x y n far := h ▸ w

/-- What the command proves about a function: the code works, and maybe also that nothing gets lost in registers, and that no box gets lost. -/
structure Does (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : Entry) (x : α) (y : β) (n : Nat) (W K : Prop) : Prop where
  works : Works T code x y n False
  whole : W
  keeps : K

/-! ## Functions that call themselves -/

/-- **Math:** if P(k) follows from P(j) for all j < k, then P(k) holds for every k

**English:** if something is true for a number whenever it's true for all smaller ones, then it's true for every number. For a function that calls itself, this says that its promise holds for
everything that can come in. The promise says that the code comes back, so the loop always ends.

**Goal:** Lean's functions call themselves all the time. For each of them, this is the step from one turn to all turns.

**If:**
- `h`: if it's true for all smaller numbers, it's true for `k`.

**Proof:** something that gets smaller with each turn. Lean wants that anyway before it takes a function that calls itself: it finds it alone, or you say it with `termination_by`. Suppose that the
promise holds for everything smaller than some `x`. On a way through the function that ends with an answer, there's nothing left to do. On a way that starts over, `x'` is smaller. So the promise holds
for `x'`, and by `Pieces.Way.again`, it does for `x`. That's `h`.
- `Nat.strongRecOn`: so it holds for every size.
  Why: it holds for 0, because nothing is smaller. So it holds for 1, then for 2, and so on. Lean has this rule for all numbers at once.
  Math: `(∀ k, (∀ j, j < k → P j) → P k) → ∀ k, P k` is (for every k: if P(j) for all j < k, then P(k)) ⇒ P(k) for every k

Each function with a loop has the promise for everything that can come in. If it calls itself before the end and not as the last thing, each call needs some stack. Then the same sum also says how
much: so many boxes for each step that the size can go down. -/
theorem climb (P : Nat → Prop) (h : ∀ k, (∀ j, j < k → P j) → P k) (k : Nat) : P k := Nat.strongRecOn k h

/-- The stack for one call deeper. `f` is what one call takes, and `b` is what it takes when it doesn't call itself again. -/
theorem deeper {f b m m' : Nat} (h : m' < m) : f + (f * m' + b) ≤ f * m + b := by
  have : f * (m' + 1) ≤ f * m := Nat.mul_le_mul_left f h
  rw [Nat.mul_add] at this; omega
theorem not_deeper {f b m m' : Nat} (h : m' < m) : f * m' + b ≤ f * m + b := Nat.le_trans (Nat.le_add_left ..) (deeper h)

end LeanLean.Compile
