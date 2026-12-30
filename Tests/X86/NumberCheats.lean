import Tests.X86.Numbers
import Tests.X86.LoopCheats

/-! Wrong code for functions that multiply, divide, and work with bits. None of it gets past the promise. Most of it is right nearly always, and that's what makes it dangerous.

As before, "not `Returns`" means that nobody can prove it, whatever they try. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## A way to try code out -/

/-- Is it back at the caller, with this answer, and with the stack and `rbx` as they should be? -/
def Answers (v : Word) (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = v ∧ t.1.r rsp = 308 ∧ t.1.r rbx = 0
instance (v : Word) (t : chip.S) : Decidable (Answers v t) := by unfold Answers; infer_instance

/-- If the code stops somewhere, and that isn't the right answer, then it breaks the promise. It also stops if it comes to an instruction that has no meaning. -/
theorem caught_on {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {s : chip.S} {v : Word} (keeps : Returns linux code x y) (n : Nat) (call : Call linux code 0 100 x s)
    (sp : s.1.r rsp = 300) (rbx_ : s.1.r rbx = 0) (long : 0 < (Passed.words 64 y).length) (gives : (Passed.words 64 y)[0] = v)
    (stop : ((linux.until 100).step (runs n s)).isNone) (wrong : ¬ Answers v (runs n s)) : False := by
  obtain ⟨t, run, back, has, -, kept⟩ := keeps.answers _ _ _ call
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n s := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, (Option.some.inj (has.words 0 long)).trans gives, by rw [kept.1, sp]; rfl, (kept.2 rbx (by decide)).trans rbx_⟩)

/-- For a function on two machine numbers. -/
def Does (f : UInt64 → UInt64 → UInt64) (code : List Byte) : Prop := ∀ x y, Returns linux code (x, y) (f x y)
theorem caught_on_two {f : UInt64 → UInt64 → UInt64} {code : List Byte} (x y : UInt64) (n : Nat) (short : code.length ≤ 100)
    (stop : ((linux.until 100).step (runs n (tryTwo code x y))).isNone) (wrong : ¬ Answers (f x y).toBitVec (runs n (tryTwo code x y))) : ¬ Does f code := fun keeps =>
  caught_on (keeps x y) n (is_a_call_with_two code short x y) rfl rfl Nat.one_pos rfl stop wrong

/-- This way to try things out lets the right code through. -/
example : Answers 3 (runs 20 (tryTwo area.code 3 1)) ∧ Answers 35 (runs 20 (tryTwo area.code 7 5)) := by decide +kernel

/-! ## Division -/

/-- It divides, and that's all. The chip stops the program if the second number is 0, and Lean says that the answer is 0. -/
def forgetsAboutZero : List Byte := assemble [.mov rax rdi, .num rdx 0, .div rsi, .ret]
example : Answers 3 (runs 9 (tryTwo forgetsAboutZero 17 5)) := by decide +kernel
theorem forgets_about_zero : ¬ Does (· / ·) forgetsAboutZero := caught_on_two 17 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It divides by 1 instead of 0, so nothing stops. But then it says that 17 / 0 is 17. -/
def dividesByOne : List Byte := assemble [.mov rax rdi, .num r8 1, .num rdx 0, .cmp rsi rdx, .movne r8 rsi, .div r8, .ret]
example : Answers 3 (runs 9 (tryTwo dividesByOne 17 5)) := by decide +kernel
theorem divides_by_one : ¬ Does (· / ·) dividesByOne := caught_on_two 17 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- The same bytes with `rdx` at the end. In Lean, 17 % 0 is 17, and this says 0. -/
def leavesNothing : List Byte := assemble [.mov rax rdi, .num r8 1, .num rdx 0, .cmp rsi rdx, .movne r8 rsi, .div r8, .mov rax rdx, .ret]
example : Answers 2 (runs 9 (tryTwo leavesNothing 17 5)) := by decide +kernel
theorem leaves_nothing : ¬ Does (· % ·) leavesNothing := caught_on_two 17 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It gives back what's left over, and not what comes out. -/
theorem gives_the_other_one : ¬ Does (· / ·) (assemble [.mov rax rdi, .num rdx 0, .div rsi, .mov rax rdx, .ret]) :=
  caught_on_two 17 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- `div` takes `rdx` as the front half of the number. This code forgets to put a 0 there, so it's right only if the caller happens to have left one. -/
def forgetsTheFront : List Byte := assemble [.mov rax rdi, .num rcx 10, .div rcx, .ret]
example : Answers 1 (runs 9 (tryTwo forgetsTheFront 17 5)) := by decide +kernel
theorem forgets_the_front : ¬ Does (fun x _ => x / 10) forgetsTheFront := by
  intro keeps
  -- The same call, but with a 1 in `rdx`.
  let s : chip.S := ((tryTwo forgetsTheFront 17 5).1.set rdx 1, (tryTwo forgetsTheFront 17 5).2)
  have call : Call linux forgetsTheFront 0 100 ((17 : UInt64), (5 : UInt64)) s := by
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right (by decide) 17 5, fun _ h => absurd rfl h, outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ | 1, _ => rfl
  exact caught_on (v := 1) (keeps 17 5) 9 call rfl rfl Nat.one_pos rfl (by decide +kernel) (by decide +kernel)

/-! ## Numbers inside of an instruction -/

/-- The 32 bits in the instruction are 2³¹, but the chip takes that for a number with a sign, so it takes 2³¹ away. -/
theorem forgets_the_sign : ¬ Does (fun x _ => x + 2147483648) (assemble [.mov rax rdi, .addNum rax 0x80000000, .ret]) :=
  caught_on_two 5 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- To keep the lowest four bytes, 2³² - 1 looks like the right mask. The chip puts 1s in front of it, so everything stays. That's right for all small numbers. -/
def keepsEverything : List Byte := assemble [.mov rax rdi, .andNum rax 0xffffffff, .ret]
example : Answers 5 (runs 9 (tryTwo keepsEverything 5 0)) := by decide +kernel
theorem keeps_everything : ¬ Does (fun x _ => x &&& 0xffffffff) keepsEverything := caught_on_two 0x100000005 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- Moving bits to the right divides by a power of two. By 3 places it's 8, and not 3. -/
theorem divides_by_eight : ¬ Does (fun x _ => x / 3) (assemble [.mov rax rdi, .shrNum rax 3, .ret]) :=
  caught_on_two 9 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Flags -/

/-- The answer is right, and it doesn't matter if the last jump jumps: the next instruction is the same one. But Intel doesn't say what `imul` leaves in that flag. So nobody can say what
this code does, and it gets stuck there. -/
def asksNobody : List Byte := assemble [.mov rax rdi, .mul rax rsi, .jne 0, .ret]
example : (runs 9 (tryTwo asksNobody 7 5)).1.r rax = 35 ∧ (runs 9 (tryTwo asksNobody 7 5)).1.flags.zero = none := by decide +kernel
theorem asks_nobody : ¬ Does (· * ·) asksNobody := caught_on_two 7 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Bits -/

/-- How far to go has to be in `rcx`, and this puts it in `rdx`. -/
theorem goes_by_the_wrong_register : ¬ Does (· <<< ·) (assemble [.mov rax rdi, .mov rdx rsi, .shl rax, .ret]) :=
  caught_on_two 1 3 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- For a `UInt64`, this is just what Lean says: 64 places are the same as none. For a `Nat` it's wrong, because there nothing is left after 64 places. -/
def movesAroundInCircles : List Byte := assemble [.mov rax rdi, .mov rcx rsi, .shr rax, .ret]
example : Answers (1 >>> (64 : UInt64) : UInt64).toBitVec (runs 9 (tryTwo movesAroundInCircles 1 64)) := by decide +kernel
theorem moves_around_in_circles : ¬ ∀ (a n : Nat), a < 2 ^ 64 → n < 2 ^ 64 → Returns linux movesAroundInCircles (a, n) (a >>> n) := by
  intro keeps
  have call : Call linux movesAroundInCircles 0 100 ((1 : Nat), (64 : Nat)) (tryTwo movesAroundInCircles 1 64) := by
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right (by decide) _ _, fun _ h => absurd rfl h, outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ | 1, _ => rfl
  exact caught_on (v := 0) (keeps 1 64 (by decide) (by decide)) 9 call rfl rfl Nat.one_pos rfl (by decide +kernel) (by decide +kernel)

/-- For two bytes, 16 · 16 is 0. This code says 256, which isn't a byte at all. -/
def forgetsToWrap : List Byte := assemble [.mov rax rdi, .mul rax rsi, .ret]
theorem forgets_to_wrap : ¬ ∀ a b : UInt8, Returns linux forgetsToWrap (a, b) (a * b) := by
  intro keeps
  have call : Call linux forgetsToWrap 0 100 ((16 : UInt8), (16 : UInt8)) (tryTwo forgetsToWrap 16 16) := by
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right (by decide) _ _, fun _ h => absurd rfl h, outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ | 1, _ => rfl
  exact caught_on (v := 0) (keeps 16 16) 9 call rfl rfl Nat.one_pos rfl (by decide +kernel) (by decide +kernel)

/-- It has the two sides the wrong way around: bits from `y` where the mask has a 1. -/
theorem blends_the_wrong_way : ¬ Does (fun mask x => blend mask x 0) (assemble [.mov rax rdi, .not rax, .and rax rsi, .ret]) :=
  caught_on_two 5 7 9 (by decide) (by decide +kernel) (by decide +kernel)

end Tests.X86
