import Tests.X86.Fresh
import Tests.X86.FreshMore

/-! What a claim about a function that makes new functions looks like, and one with nothing left open. -/

namespace Tests.Fresh
open LeanLean Compile LeanLean.X86

/-! ## The claims -/

theorem adders_compiled (lib : Lib linux leanCounts) (ks : List Nat) (desk w home : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made ks) :: others)) (kept : adders.making.kept lib home) (small : 64 * ks.length + 240 < 2 ^ 31) :
    MakesAnywhere lib.on adders.code leanCounts desk (desk, w, home, P) (adders ks) others P (adders.room ks) (64 * ks.length + 240) :=
  adders.compiled lib ks desk w home others P h kept small

/-! ## The code for the new ones -/

/-- All the code that gets handed around here is the one for `(·.wrappingAdd k)`, and it lies at `base`. A call of such a function needs 16 boxes of new memory at most. -/
abbrev here (base : Word) : Lib linux leanCounts where
  text := shiftEach.making.block
  base := base
  room _ _ _ := 16


/-! ## Its code is there, and it keeps the promise -/

theorem small_room : ∀ (e x : UInt64) (a : Nat), shiftEach.making_new_1.room (a, e) ⟨x⟩ ≤ 16 := fun e x a => by
  rw [shiftEach.making_new_1.room]; exact Nat.le_refl _

theorem long : shiftEach.making.block.length = 3702 := by decide +kernel

theorem there (base : Word) : (here base).on.Has shiftEach.making.block base := by
  have := Target.Has.of (T := (here base).on) (onLinux.with ⟨rfl, rfl⟩ base shiftEach.making.block) (code := shiftEach.making.block) (k := 0) ⟨[], [], (List.append_nil _).symm, rfl⟩ (Nat.dvd_zero _)
  rw [show (here base).on.base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at this; exact this

theorem back (base : Word) : base + 3702#64 - 0#64 - 3702#64 = base := by rw [BitVec.sub_zero, BitVec.add_sub_cancel]

/-- **Math:** if base < 2⁶³, then the code of the new function ends at base + 3702, and it's kept there

**English:** the text is only that code. `promise` is what `compile_def` proves about it. -/
theorem kept (base : Word) (low : base.toNat < 2 ^ 63) : shiftEach.making.kept (here base) (base + 3702) := by
  have k : (here base).Kept shiftEach.making_new_1.code shiftEach.new_1 base := shiftEach.making_new_1.promise (here base) base (there base)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq rfl) (show 2 * base.toNat + 1 < 2 ^ 64 by omega)) (fun e x spare _ => Nat.le_trans (Nat.min_le_left _ _) (small_room e x _))
  exact (congrArg ((here base).Kept shiftEach.making_new_1.code shiftEach.new_1) (back base)).mpr k

/-! ## How much memory it needs -/

theorem room_callAll (lib : Lib linux leanCounts) (r : ∀ (f : UInt64 → UInt64) x s, lib.room f x s = 16) (x : UInt64) (fs : List (UInt64 → UInt64)) (s : Word) (enough : 1280 + 256 * fs.length ≤ s.toNat) :
    shiftEach.making_callAll.room lib x fs s = 56 * fs.length := by
  induction fs generalizing s with
  | nil => exact shiftEach.making_callAll.room.does lib x [] s
  | cons f fs ih =>
    rw [List.length_cons] at enough
    have many : 1280 ≤ s.toNat := Nat.le_trans (Nat.le_add_right ..) enough
    have less : (s - 256).toNat = s.toNat - 256 := spend_toNat (spare := s) (h := many)
    rw [shiftEach.making_callAll.room.does]
    simp only [ih _ (show 1280 + 256 * fs.length ≤ (s - 256).toNat by rw [less]; exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact enough)), r, List.length_cons]
    rw [dite_eq_left many, Nat.mul_succ]
    clear ih less enough many r
    omega

theorem room_shifts (ks : List UInt64) : shiftEach.making_shifts.room ks = 48 * ks.length := by
  induction ks with
  | nil => exact shiftEach.making_shifts.room.does []
  | cons k ks ih => rw [shiftEach.making_shifts.room.does]; simp only [ih, List.length_cons]; omega

/-! ## All together -/

theorem shifts_length (ks : List UInt64) : (shifts ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [shifts, List.length_cons, ih, List.length_cons]

theorem shiftEach_is (x : UInt64) (ks : List UInt64) : shiftEach x ks = ks.map x.wrappingAdd := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [shiftEach, shifts, callAll, ← shiftEach, ih, List.map_cons]

/-- **Math:** let base < 2⁶³, n = |ks| and 1536 + 256n ≤ s < 2³¹. If w stands for ks in a pool P where everything is right, and the note says s, then with the code of the new function at base, the code of `shiftEach` always comes back from
(x, w) with [(x + k) mod 2⁶⁴ : k ∈ ks], or with 0 if fewer than 104n boxes in a row were free. It needs s boxes of stack.

**English:** it makes one new function for each number, and then it calls them all. Afterwards they're all cleaned up again. Nothing in this claim is unknown any more: the two pieces of code are all that there is. -/
theorem shiftEach_alone (base : Word) (low : base.toNat < 2 ^ 63) (x : UInt64) (ks : List UInt64) (desk w s : Word) (enough : 1536 + 256 * ks.length ≤ s.toNat) (small : s.toNat < 2 ^ 31)
    (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made ks) :: .note s :: others)) :
    MakesAnywhere (linux.with base shiftEach.making.block) shiftEach.code leanCounts desk (desk, x, w, base + 3702, P) (ks.map x.wrappingAdd) (.note s :: others) P (104 * ks.length) s.toNat := by
  have c := shiftEach.compiled (here base) x ks desk w (base + 3702) s others P h small (kept base low) (by omega)
  have r : shiftEach.room (here base) x ks s = 104 * ks.length := by
    have less : (s - 256).toNat = s.toNat - 256 := spend_toNat (spare := s) (h := by omega)
    rw [shiftEach.room, room_shifts, dite_eq_left (show 1280 ≤ s.toNat by omega), room_callAll _ (fun _ _ _ => rfl) _ _ _ (by rw [shifts_length]; omega), shifts_length]; omega
  rw [shiftEach_is, r, show max (64 + (64 * ks.length + 240)) (max 208 s.toNat) = s.toNat by omega] at c
  exact c

/-! ## What's refused -/

def double (xs : List UInt64) : List UInt64 := match xs with
  | [] => []
  | x :: xs => x.wrappingAdd x :: double xs
def later (k : UInt64) : Option (List UInt64 → List UInt64) := some fun xs => k :: double xs
/--
error: So far a new function has to get by with 1024 boxes of the stack for itself, no matter what it gets, and this one needs more:
  fun x => c.snd :: double x.get
-/
#guard_msgs in
compile_def later

def sameLetter (c : Char) : Option (Char → Bool) := some fun d => c == d
/--
error: So far I can only compare numbers, and this compares values:
  x_1.snd = x_2.get
-/
#guard_msgs in
compile_def sameLetter

def inNew (k : Nat) : New (List (Nat → Nat)) := make [fun x => x + k]
/--
error: So far a function in `New` can't get another function or make one, unless it's clear from the start which one.
-/
#guard_msgs in
compile_def inNew

end Tests.Fresh
