import Tests.X86.Acting

/-! What a claim about a function looks like that gets handed another one with a state, and that it can be used: here's a function that's really there, as a cell and some code, and it gets handed over. -/

namespace Tests.Acting
open LeanLean Compile LeanLean.X86
open ST.Internal (Void)

variable {f : Nat → Doing IO.RealWorld Nat} {r : IO.Ref Nat} {S S' T : LeanLean.Store} {n x y : Nat}

/-! ## The claim about `feed` -/

/-- **Math:** let w stand for f and v for r, let S be what's in the references, and let the note say s < 2³¹. If the steps of `feed` lead from S to S′ with the answer y, then the code always comes back with y, and then S′ is what's in the
references. Or it comes back with 0. That happens only if there were fewer than room(feed, f, r, S, s) boxes that nobody had ever used, and then what's in the references is what some of those steps wrote.

**English:** `f` can be anything that somebody wants to do with a number and with references, and nobody knows it until the program runs. What it writes is a part of the claim. -/
theorem feed_compiled (lib : Lib linux leanCounts) (world : Void IO.RealWorld) (desk w v spare : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made f) :: .value v (made r) :: .store S.made :: .note spare :: others)) (does : (feed.does f r).on S = some (y, S')) (small : spare.toNat < 2 ^ 31) :
    MakesOnAnywhere lib.on feed.code leanCounts desk (desk, w, v, P) (ST.Out.mk y world : ST.Out IO.RealWorld Nat) S' (feed.does f r) S (.note spare :: others) P (feed.room lib f r S world spare) (max 208 spare.toNat) :=
  feed.compiled lib f r S world desk w v spare others P h y S' does small

/-- What `feed` does, written down by the compiler: it reads `r`, and then it does whatever `f` does. -/
theorem feed_does : feed.does f r = .read r fun n => f n := rfl

/-- And that's `feed` itself, if `f` is what it says. -/
example (g : Nat → BaseIO Nat) (is : ∀ x, (f x).real = g x) : (feed.does f r).real = feed g r := feed.does_is g f is r

/-- **Math:** if S(r) = n, and f(n) leads from S to S′ with the answer y, then so does feed(f, r) -/
theorem feed_says (is : S.get? r = some n) (h : (f n).on S = some (y, S')) : (feed.does f r).on S = some (y, S') := by
  simp only [feed_does, Doing.on, is, Option.bind_some, h]

/-- **Math:** if S(r) = n and s ≥ 1280, then room(feed, f, r, S, s) = room(f(n), S, s − 256)

**English:** `feed` makes nothing itself. All that it can need is what the call needs, with what's left of the stack after `feed` took 256 boxes off for itself. -/
theorem feed_room (lib : Lib linux leanCounts) (is : S.get? r = some n) (world : Void IO.RealWorld) (spare : Word) (enough : 1280 ≤ spare.toNat) :
    feed.room lib f r S world spare = lib.roomOn (made n) (f n) S (spare - 256) := (Store.room_read is _).trans (dite_eq_left enough)

/-! ## A function to hand over -/

/-- All the code that gets handed around here is the one of `bump`, and it lies at `base`. -/
abbrev here (base : Word) : Lib linux leanCounts where
  text := bump.code
  base := base
  room _ _ _ := 0
  other _ := .other

/-- What `bump` does, written down by the compiler. -/
theorem bump_does {c : Remembers Nat} : bump.does c x = .read c.2.1 fun old => .write c.2.1 (old + x) fun _ => .done old := rfl

/-- **Math:** if base < 2⁶³, then a word that stands for (base, r, none) stands for what bump does with r too

**English:** the cell has the address of the code in front, and the reference behind it. That's all it takes: the claim about the code is what `bump.compiled` says. -/
theorem stands (base : Word) {desk w : Word} {c : Piece 64} {R : List Holder} (small : base.toNat < 2 ^ 63) (h : LeanLean.Fine leanCounts desk c (.value w (made ((base.toNat, r, none) : Remembers Nat)) :: R)) :
    let _ := here base; LeanLean.Fine leanCounts desk c (.value w (made (bump.does (base.toNat, r, none))) :: R) := by
  intro lib
  have K := onLinux.with ⟨rfl, rfl⟩ base bump.code
  refine h.closed_on (i := 0) (a := base) (code := bump.code) ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq rfl) (show 2 * base.toNat + 1 < 2 ^ 64 by omega), ?_, fun desk x y S S' v spare others P enough does h => ?_⟩
  · have := Target.Has.of (T := lib.on) K (code := bump.code) (k := 0) ⟨[], [], (List.append_nil _).symm, rfl⟩ (Nat.dvd_zero _)
    rwa [show lib.on.base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at this
  · obtain ⟨world⟩ : Nonempty (Void IO.RealWorld) := inferInstance
    obtain ⟨r, comes, gives, keeps⟩ := bump.compiled lib (base.toNat, _, none) x S world desk w v (.note spare :: others) P h y S' does
    have deep : 496 ≤ spare.toNat := Nat.le_trans (by decide) enough.least
    exact ⟨r, comes.more K deep enough.small, (gives.anyway (Nat.min_le_right ..)).deeper deep, keeps⟩

/-- **Math:** say base < 2⁶³, w stands for (base, r, none) and v for r, S(r) = n, and the note says 1280. With the code of `bump` at base, the code of `feed` always comes back from (w, v) with n, and then S[r ↦ n + n] is what's in the
references. Or it comes back with 0. It needs 1280 boxes of stack.

**English:** nothing in this claim is unknown any more. `feed` never heard of `bump`. It only reads the reference, and still its claim says that there's twice as much in it afterwards. -/
theorem feed_bump (base : Word) (low : base.toNat < 2 ^ 63) (is : S.get? r = some n) (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made ((base.toNat, r, none) : Remembers Nat)) :: .value v (made r) :: .store S.made :: .note 1280 :: others)) :
    MakesOnAnywhere (linux.with base bump.code) feed.code leanCounts desk (desk, w, v, P) (ST.Out.mk n world : ST.Out IO.RealWorld Nat) (S.put r (n + n)) (feed.does (bump.does (base.toNat, r, none)) r) S (.note 1280 :: others) P (2 ^ 64) 1280 := by
  have does : (feed.does (bump.does (base.toNat, r, none)) r).on S = some (n, S.put r (n + n)) := feed_says is (by simp only [bump_does, Doing.on, is, Option.bind_some])
  have := feed_compiled (here base) world desk w v 1280 others P (stands base low h) does (by decide)
  rwa [feed_room (here base) is world 1280 (by decide)] at this

end Tests.Acting
