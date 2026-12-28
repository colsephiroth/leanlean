import Tests.X86.Handed

/-! What a claim about a function that gets another one looks like, and that it can be used: here's a function that's really there, as a cell and some code, and it gets handed over. -/

namespace Tests.Handed
open LeanLean Compile LeanLean.X86 Tests.Values

/-! ## The claims -/

theorem twice_compiled (lib : Lib linux leanCounts) (f : List UInt64 → List UInt64) (xs : List UInt64) (desk w v spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made f) :: .value v (made xs) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    MakesAnywhere lib.on twice.code leanCounts desk (desk, w, v, P) (f (f xs)) (.note spare :: others) P (twice.room lib f xs spare) (max 192 spare.toNat) :=
  twice.compiled lib f xs desk w v spare others P h small

/-- **Math:** if s ≥ 1280, then with room(f, xs, s − 256) + room(f, f(xs), s − 256) boxes that nobody has ever used, it's sure to work

**English:** each of the two calls gets what's left of the stack after `twice` took 256 boxes off for itself. -/
theorem twice_room (lib : Lib linux leanCounts) (f : List UInt64 → List UInt64) (xs : List UInt64) (spare : Word) (enough : 1280 ≤ spare.toNat) :
    twice.room lib f xs spare = lib.room f xs (spare - 256) + lib.room f (f xs) (spare - 256) := dite_eq_left enough

/-! ## A function to hand over -/

/-- All the code that gets handed around here is the one for `(x :: ·)`, and it lies at `base`. A call of such a function needs 24 boxes of new memory at most. -/
abbrev here (base : Word) : Lib linux leanCounts where
  text := inFront.code
  base := base
  room _ _ _ := 24
  other _ := .other

/-- **Math:** if base < 2⁶³, then a word that stands for (base, x, none) stands for the function xs ↦ x :: xs too

**English:** the cell has the address of the code in front, and `x` behind it. That's all it takes: the claim about the code is what `inFront.compiled` says. -/
theorem stands (base : Word) (x : UInt64) {desk w : Word} {c : Piece 64} {R : List Holder} (small : base.toNat < 2 ^ 63) (h : Fine leanCounts desk c (.value w (made ((base.toNat, x, none) : Remembers)) :: R)) :
    let _ := here base; Fine leanCounts desk c (.value w (made (x :: · : List UInt64 → List UInt64)) :: R) := by
  intro lib
  have K := onLinux.with ⟨rfl, rfl⟩ base inFront.code
  refine h.closed (i := 0) (a := base) (code := inFront.code) ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq rfl) (show 2 * base.toNat + 1 < 2 ^ 64 by omega), ?_, fun desk xs v spare others P enough h => ?_⟩
  · have := Target.Has.of (T := lib.on) K (code := inFront.code) (k := 0) ⟨[], [], (List.append_nil _).symm, rfl⟩ (Nat.dvd_zero _)
    rwa [show lib.on.base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at this
  · obtain ⟨r, comes, gives⟩ := inFront.compiled lib (base.toNat, x, none) xs desk w v (.note spare :: others) P h
    have deep : 256 ≤ spare.toNat := Nat.le_trans (by decide) enough.least
    exact ⟨r, comes.more K deep enough.small, gives.1.deeper deep, gives.2⟩

/-- **Math:** if base < 2⁶³, w stands for (base, x, none) and v for xs, and the note says 1280, then with the code of `inFront` at base, the code of `twice` always comes back from (w, v) with x :: x :: xs, or with 0 if there were fewer
than 48 boxes that nobody had ever used. It needs 1280 boxes of stack.

**English:** nothing in this claim is unknown any more. `twice` never heard of `inFront`, and it gets the right answer out of it. -/
theorem twice_in_front (base : Word) (low : base.toNat < 2 ^ 63) (x : UInt64) (xs : List UInt64) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made ((base.toNat, x, none) : Remembers)) :: .value v (made xs) :: .note 1280 :: others)) :
    MakesAnywhere (linux.with base inFront.code) twice.code leanCounts desk (desk, w, v, P) (x :: x :: xs) (.note 1280 :: others) P 48 1280 :=
  twice.compiled (here base) (x :: ·) xs desk w v 1280 others P (stands base x low h) (by decide)

end Tests.Handed
