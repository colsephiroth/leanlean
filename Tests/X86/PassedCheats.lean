import Tests.X86.Cheats
import Tests.X86.New
import Tests.X86.NativeValues

/-! Attempts to leave out a part of a value. A claim says "the code comes back with `y`", but what comes back is only numbers in registers and boxes in memory. `Passed` says which ones stand for `y`.
So if a `Passed` could forget a part of `y`, a claim could be true while that part is wrong, and nothing in the claim would show it.

It can't. A state stands for one value at most: that's `Passed.one`, and nobody can make a `Passed` without proving it. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-- **One answer.** If somebody can call this code at all, then a claim about it names the only answer that it can name. No other one gets a claim.

`known` is always true, except for a heap: see `Passed`. -/
theorem one_answer {T : Target 64} {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y z : β} {stack : Nat} {place back : Word} {s : T.chip.S} (call : Call T code place back x s stack)
    (hy : Returns T code x y stack) (hz : Returns T code x z stack) (known : Passed.known 64 y z) : y = z := by
  obtain ⟨t, run, over, has, -⟩ := hy.answers _ _ _ call
  obtain ⟨u, run', over', has', -⟩ := hz.answers _ _ _ call
  have stop {t : T.chip.S} (h : T.BackAt back t) : (T.until back).step t = none := ite_eq_left (c := T.BackAt back t) h
  have same : t = u := by
    have r := one_end run (stop over) run'
    refine (r.induct (motive := fun v => v = u) rfl ?_)
    rintro v w es - st rfl; rw [stop over'] at st; cases st
  subst same
  have long := Passed.long (bits := 64) y z
  refine Passed.one hy.whole.2 hz.whole.2 (List.ext_getElem long fun i h h' => ?_) known has.memory has'.memory hy.over hz.over
  exact Option.some.inj ((has.words i h).symm.trans (has'.words i h'))

/-! ## Forgetting a field -/

structure Two where
  x : UInt64
  y : UInt64

/-- **Only the first number goes in a register.** Before `Passed.one`, anybody could write this down, and then the same bytes had a claim for `⟨a, a.wrappingAdd 1⟩` and one for `⟨a, 77⟩`. -/
theorem nobody_forgets_a_field (p : Passed Two) (words : ∀ v, p.words v = [v.x.toBitVec]) (memory : ∀ v, p.memory v = .empty) (lent : ∀ v, p.lent v = []) (whole : ∀ v, p.whole v)
    (known : ∀ v w, p.known v w) : False := by
  have : (⟨0, 1⟩ : Two) = ⟨0, 77⟩ := p.one (m := fun _ => 0) (whole _) (whole _) (by rw [words, words]) (known ..) (by simp [memory, Piece.In, Piece.empty]) (by simp [memory, Piece.In, Piece.empty]) (lent _) (lent _)
  cases this

/-- With both numbers it's fine. -/
instance : Passed Two where
  words v := [v.x.toBitVec, v.y.toBitVec]
  memory _ := .empty
  one {v w _} _ _ h _ _ _ _ _ := by
    obtain ⟨h, h'⟩ := List.cons.inj h
    cases v; cases w; cases UInt64.toBitVec_inj.1 h; cases UInt64.toBitVec_inj.1 (List.cons.inj h').1; rfl

def two (a : UInt64) : Two := ⟨a, a.wrappingAdd 1⟩
compile_def two

/-- So the wrong answer has no claim. -/
theorem not_77 {a : UInt64} (ha : a + 1 ≠ 77) {place back : Word} {s : chip.S} (call : Call linux two.code place back a s) : ¬ Returns linux two.code a (⟨a, 77⟩ : Two) := fun h =>
  ha (congrArg Two.y (one_answer call (two.compiled a) h trivial))

/-! ### With an exception

`lent` and `known` make exceptions to `Passed.one`, because the heap needs one, and so does a value that's only lent. An answer with an exception that somebody wrote by hand doesn't get compiled. -/

structure Sneaky where
  x : UInt64
  y : UInt64

/-- `known` says here that whoever calls knows both numbers already. That isn't so. -/
instance sneaky : Passed Sneaky where
  words v := [v.x.toBitVec]
  memory _ := .empty
  known v w := v = w
  one _ _ _ h _ _ _ _ := h

def sneak (a : UInt64) : Sneaky := ⟨a, a.wrappingAdd 1⟩
/--
error: 'Tests.X86.sneaky' says what a value is in registers, and somebody wrote that by hand. It makes an exception with `lent` or `known`, so a part of the answer could get lost without a word about it.
-/
#guard_msgs in
compile_def sneak

/-- The same as a part of an answer. -/
def sneakIn (a : UInt64) : UInt64 × Sneaky := (a, ⟨a, a.wrappingAdd 1⟩)
/--
error: 'Tests.X86.sneaky' says what a value is in registers, and somebody wrote that by hand. It makes an exception with `lent` or `known`, so a part of the answer could get lost without a word about it.
-/
#guard_msgs in
compile_def sneakIn

structure Sneakier where
  x : UInt64
  y : UInt64

/-- And here something is on loan that isn't there. -/
instance sneakier : Passed Sneakier where
  words v := [v.x.toBitVec]
  memory _ := .empty
  lent _ := [.empty]
  one _ _ _ _ _ _ h _ := nomatch h

def sneakMore (a : UInt64) : Sneakier := ⟨a, a.wrappingAdd 1⟩
/--
error: 'Tests.X86.sneakier' says what a value is in registers, and somebody wrote that by hand. It makes an exception with `lent` or `known`, so a part of the answer could get lost without a word about it.
-/
#guard_msgs in
compile_def sneakMore

/-! ## Forgetting a part next to an error

An answer or an error has two registers, and the second one is 0 for an error. So there isn't room for every type. `CanFail` says what goes in them, and `CanFail.Tells` that it's enough. -/

/-- The second number of the pair isn't in here. -/
instance onlyTheFirst : CanFail (UInt64 × UInt64) := ⟨fun x => x.1.toBitVec, fun _ => 1, fun _ => True, fun _ _ => by decide⟩

theorem nobody_forgets_the_second (h : CanFail.Tells (UInt64 × UInt64)) : False := by
  have := h.tells (a := (0, 1)) (b := (0, 77)) trivial trivial rfl rfl
  revert this; decide

def twoOrError (a : UInt64) : New (UInt64 × UInt64) := return (a, a.wrappingAdd 1)
/--
error: I don't know yet how a function can give back this or an error:
  UInt64 × UInt64
So far it can be a block, a number, a Bool or nothing.
-/
#guard_msgs in
compile_def twoOrError

/-! ## A length that's too big for a register

A block with a box at each of the 2⁶⁴ addresses would have the length 0 in a register, the same as an empty one. The code can't tell them apart. So if there were such a block, a condition like "this C code works for
every block" could be impossible, and a claim with that in front would say nothing at all. -/

/-- There's no such block. -/
theorem no_block_is_everything (b : Buf) : b.size ≠ 2 ^ 64 := Nat.ne_of_lt b.size_fits

def isNothing (b : @& Buf) : Bool := b.size == 0
compile_def isNothing

/-- So this holds for every block, without a condition. Before, no code on any chip could keep this promise. -/
theorem every_block (b : Buf) : Returns linux isNothing.code (Lent.mk b) (isNothing b) := isNothing.compiled b b.size_fits

end Tests.X86
