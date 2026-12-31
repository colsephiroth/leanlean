import Tests.X86.Steps
import Tests.X86.LoopCheats

/-! What the claims say about loops that count in bigger steps, and wrong code for one, which doesn't get past the promise. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** for every n, the code always comes back from n with evens(n), or with 0 if there were fewer than room(evens, n) boxes that nobody had ever used

**English:** this is the whole claim. `n` can be any number that's there in memory, also one that's too big for a register. -/
theorem evens_compiled (n : Nat) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) :
    Makes linux evens.code leanCounts desk (desk, w, P) (evens n) others P (evens.room n) 544 := evens.compiled n desk w others P h
example : evens 7 = [6, 4, 2, 0] ∧ evens 8 = [6, 4, 2, 0] ∧ evens 0 = [] := by decide +kernel
example : inSteps 5 20 6 (by decide) = #[5, 11, 17] ∧ eachThird #[1, 2, 3, 4, 5, 6, 7] = #[1, 4, 7] := by decide +kernel

/-! ## What it says no to -/

/-- In `IO`, a loop has no proof for its body yet, whatever its step is. -/
def writeEach (r : IO.Ref (List Nat)) (xs : Array Nat) : BaseIO Unit := do
  for h : i in [0:xs.size:2] do r.modify (xs[i] :: ·)
/-- error: So far a loop in `IO`, or in anything else than a plain `Id.run do`, can't use that `i` is in the range. Ask for it inside of the loop, with `if h : i < n`. -/
#guard_msgs in
compile_def writeEach

end Tests.Making

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-- **Math:** for all a, n, s < 2⁶⁴ with s > 0, the code always comes back from (a, n, s) with a + (a + s) + … mod 2⁶⁴

**English:** nobody has to promise that `n + s` fits in a register. -/
theorem sumInSteps_compiled (a n s : Nat) (pos : 0 < s) (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) (hs : s < 2 ^ 64) :
    Returns linux sumInSteps.code (a, n, s) (sumInSteps a n s pos) 56 := sumInSteps.compiled a n s pos ha hn hs

/-! ## A step past the end

The next number after the last one can be too big for a register, and then it starts again at 0. So the loop has to ask first if there's room for one more step. -/

def CountsSteps (code : List Byte) : Prop := ∀ (n s : Nat) (pos : 0 < s), n < 2 ^ 64 → s < 2 ^ 64 → Returns linux code (n, s) (howManySteps n s pos) 56
theorem howManySteps_counts : CountsSteps howManySteps.code := howManySteps.compiled

/-- The way that many people would write it: add the step, and ask if that's still below the end. It's right as long as nothing gets too big. -/
def stepsAndLooks : List Byte := assemble [
    .num rax 0, .num rcx 0,
    .cmp rcx rdi, .jae 17, .num rdx 1, .add rax rdx, .add rcx rsi, .jmp (-26), .ret]
def trySteps (n s : Nat) : chip.S := callWith stepsAndLooks (BitVec.ofNat 64 n) (BitVec.ofNat 64 s)
example : (runs 200 (trySteps 20 6)).1.pc = 100 ∧ (runs 200 (trySteps 20 6)).1.r rax = 4 := by decide +kernel

theorem is_a_call_with_steps (code : List Byte) (short : code.length ≤ 100) (n s stack : Nat) (small : stack ≤ 150) :
    Call linux code 0 100 (n, s) (callWith code (BitVec.ofNat 64 n) (BitVec.ofNat 64 s)) stack := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right short _ _, fun _ h => absurd rfl h, outside_code short, fun a h => ?_, fun _ _ => trivial, trivial⟩
  · match i, hi with | 0, _ | 1, _ => rfl
  · have h := (onLinux.free (x := (n, s)) (show 2 ≤ 6 by decide)).1 h
    have h : 0 < depth 300 a ∧ depth 300 a ≤ stack := by
      have := (row_depth (sp := 300) (a := a) (Nat.le_refl stack) (by omega)).1 h; omega
    refine ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), fun h' => ?_, fun h => h rfl⟩
    · have h' : (a - 0).toNat < code.length := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
    · have h' : (a - 300).toNat < 8 := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-- Here two turns are right: the second number is 10540996613548315209, and there's no room for another step after that. But twice that number is 2635249153387078802 on the chip, and that's below the end. So this one goes on, and
stops after seven. -/
theorem steps_and_looks : ¬ CountsSteps stepsAndLooks := by
  intro keeps
  let s := trySteps 18446744073709551615 10540996613548315209
  have call : Call linux stepsAndLooks 0 100 (18446744073709551615, 10540996613548315209) s 56 := is_a_call_with_steps _ (by decide) _ _ 56 (by decide)
  obtain ⟨t, run, back, has, -⟩ := (keeps 18446744073709551615 10540996613548315209 (by decide) (by decide) (by decide)).answers _ _ _ call
  have stop : (linux.until 100).step (runs 200 s) = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs 200 s := by
    refine ((one_end (runFor_reaches 200 _) stop run).induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  have two : howManySteps 18446744073709551615 10540996613548315209 (by decide) = 2 := by decide +kernel
  rw [two] at has
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this
  exact absurd this (by decide +kernel)

end Tests.X86
