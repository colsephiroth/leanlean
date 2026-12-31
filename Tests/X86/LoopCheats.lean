import Tests.X86.Choices
import Tests.X86.Cheats

/-! Wrong and harmful code for functions with several arguments, with choices and with loops. None of it gets past the promise.

As before, "not `Returns`" means that nobody can prove it, whatever they try. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## A way to try code out -/

/-- What `larger.code` has: it finds the larger one of any two numbers. -/
def FindsTheLarger (code : List Byte) : Prop := ∀ x y, Returns linux code (x, y) (larger x y)
theorem larger_finds_it : FindsTheLarger larger.code := larger_compiled

/-- One way to call the code with two numbers. -/
def tryTwo (code : List Byte) (x y : UInt64) : chip.S := callWith code x.toBitVec y.toBitVec

theorem is_a_call_with_two (code : List Byte) (short : code.length ≤ 100) (x y : UInt64) : Call linux code 0 100 (x, y) (tryTwo code x y) := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right short _ _, fun _ h => absurd rfl h, outside_code short, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  match i, hi with | 0, _ | 1, _ => rfl

/-- What should be there in the end. -/
def IsLarger (x y : UInt64) (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = (larger x y).toBitVec ∧ t.1.r rsp = 308 ∧ t.1.r rbx = 0
instance (x y : UInt64) (t : chip.S) : Decidable (IsLarger x y t) := by unfold IsLarger; infer_instance

/-- If the code stops in a state that doesn't look right, for any two numbers, then it breaks the promise. -/
theorem caught_with_two {code : List Byte} (x y : UInt64) (n : Nat) (short : code.length ≤ 100)
    (stop : ((linux.until 100).step (runs n (tryTwo code x y))).isNone) (wrong : ¬ IsLarger x y (runs n (tryTwo code x y))) : ¬ FindsTheLarger code := by
  intro keeps
  obtain ⟨t, run, back, has, -, kept⟩ := (keeps x y).answers _ _ _ (is_a_call_with_two code short x y)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryTwo code x y) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1)), kept.1, kept.2 rbx (by decide)⟩)

example : IsLarger 3 5 (runs 9 (tryTwo larger.code 3 5)) ∧ IsLarger 5 3 (runs 9 (tryTwo larger.code 5 3)) := by decide +kernel

/-! ## Several arguments and choices -/

/-- It gives back the first number, whatever the second one is. That's right half of the time. -/
def alwaysTheFirst : List Byte := assemble [.mov rax rdi, .ret]
example : IsLarger 5 3 (runs 9 (tryTwo alwaysTheFirst 5 3)) := by decide +kernel
theorem always_the_first : ¬ FindsTheLarger alwaysTheFirst := caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- The two sides are the wrong way around. That's right if both numbers are the same. -/
def takesTheOtherSide : List Byte := assemble [.cmp rdi rsi, .jae 4, .mov rax rdi, .ret, .mov rax rsi, .ret]
example : IsLarger 4 4 (runs 9 (tryTwo takesTheOtherSide 4 4)) := by decide +kernel
theorem takes_the_other_side : ¬ FindsTheLarger takesTheOtherSide := caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It looks for the second number in `rdx`. That's where Windows puts it, and not Linux. -/
theorem looks_in_the_wrong_register : ¬ FindsTheLarger (assemble [.cmp rdi rdx, .jae 4, .mov rax rdx, .ret, .mov rax rdi, .ret]) :=
  caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It never compares. The jump goes by whatever the caller compared last, and nobody promised what that was. -/
theorem goes_by_an_old_answer : ¬ FindsTheLarger (assemble [.jae 4, .mov rax rsi, .ret, .mov rax rdi, .ret]) :=
  caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- One byte too far, and it's in the middle of an instruction. -/
theorem jumps_too_far : ¬ FindsTheLarger (assemble [.cmp rdi rsi, .jae 5, .mov rax rsi, .ret, .mov rax rdi, .ret]) :=
  caught_with_two 5 3 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- The answer is right, and then it jumps straight to the caller. So the address to go back to is still on the stack. -/
def jumpsHome : List Byte := assemble [.cmp rdi rsi, .jae 4, .mov rax rsi, .ret, .mov rax rdi, .jmp 79]
example : (runs 9 (tryTwo jumpsHome 5 3)).1.pc = 100 ∧ (runs 9 (tryTwo jumpsHome 5 3)).1.r rax = 5 := by decide +kernel
theorem jumps_home : ¬ FindsTheLarger jumpsHome := caught_with_two 5 3 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Code that never comes back

The promise says that it comes back, for every argument. So code that goes around in circles forever breaks it, even if everything that it does on the way is right. -/

/-- If something is true at the start, and stays true with every step, and says that the core isn't at 100, then it never gets there. -/
theorem never_gets_home {s : chip.S} (Always : chip.S → Prop) (start : Always s) (away : ∀ t, Always t → t.1.pc ≠ 100)
    (stays : ∀ t i, Always t → here t.1 t.2 = some i → Always (t.1.exec t.2 i)) {t : chip.S} (run : (linux.until 100).Reaches s t) : ¬ linux.BackAt 100 t := by
  refine fun back => away t (run.induct (h := linux.until 100) (motive := Always) start ?_) back
  intro u v es _ st h
  have st := (ite_eq_right (c := linux.BackAt 100 u) (away u h)).symm.trans st
  obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
  cases e; exact stays u i h is

/-- What `here` finds, if `pc` and the bytes there are known. -/
theorem only_this {c : Core} {m : Mem 64} {i : Instr} (is : here c m = some i) (p : Word) (at_ : c.pc = p) (j : Instr)
    (known : Instr.decode (fun k => m (p + BitVec.ofNat 64 k)) = some j) : i = j :=
  Option.some.inj ((Option.filter_eq_some_iff.1 is).1.symm.trans (at_ ▸ known))

/-- It jumps to itself. -/
theorem goes_around_forever : ¬ FindsTheLarger (assemble [.jmp (-5)]) := by
  intro keeps
  let s := tryTwo (assemble [.jmp (-5)]) 3 5
  obtain ⟨t, run, back, -⟩ := (keeps 3 5).answers _ _ _ (is_a_call_with_two (assemble [.jmp (-5)]) (by decide) 3 5)
  refine never_gets_home (s := s) (fun t => t.1.pc = 0 ∧ t.2 = s.2) ⟨rfl, rfl⟩ (fun t h => by rw [h.1]; decide) ?_ run back
  rintro ⟨c, m⟩ i ⟨pc, rfl⟩ is
  have pc : c.pc = 0 := pc
  cases only_this (m := s.2) is 0 pc (.jmp (-5)) (by decide +kernel)
  exact ⟨show c.pc + _ + _ = 0 by rw [pc]; decide, rfl⟩

/-- `gcd` without its first two lines. That's right for nearly all numbers. If one of them is 0, then it takes 0 away from the other one, and nothing gets smaller. Lean wouldn't
accept this as a function, because there's no proof that it ends. -/
def forgetsTheZero : List Byte := assemble [
    .cmp rdi rsi, .jne 4, .mov rax rdi, .ret,
    .cmp rdi rsi, .jae 8, .sub rsi rdi, .jmp (-30),
    .sub rdi rsi, .jmp (-38)]
def tryGcd (a b : Nat) : chip.S := tryTwo forgetsTheZero (.ofNatWrapping a) (.ofNatWrapping b)
example : (runs 200 (tryGcd 12 18)).1.pc = 100 ∧ (runs 200 (tryGcd 12 18)).1.r rax = 6 := by decide +kernel

theorem forgets_the_zero : ¬ ∀ (a b : Nat), a < 2 ^ 64 → b < 2 ^ 64 → Returns linux forgetsTheZero (a, b) (Nat.gcd a b) := by
  intro keeps
  let s := tryGcd 0 1
  have call : Call linux forgetsTheZero 0 100 (0, 1) s := by
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right (by decide) _ _, fun _ h => absurd rfl h, outside_code (by decide),
      fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ | 1, _ => rfl
  obtain ⟨t, run, back, -⟩ := (keeps 0 1 (by decide) (by decide)).answers _ _ _ call
  refine never_gets_home (s := s) (fun t => t.2 = s.2 ∧ t.1.r rdi = 0 ∧ t.1.r rsi = 1 ∧
      (t.1.pc = 0 ∨ t.1.pc = 3 ∧ t.1.flags.zero = some false ∨ t.1.pc = 13 ∨ t.1.pc = 16 ∧ t.1.flags.carry = some true ∨ t.1.pc = 22 ∨ t.1.pc = 25))
    ⟨rfl, rfl, rfl, .inl rfl⟩ (fun t h => ?_) ?_ run back
  · rcases h.2.2.2 with h | ⟨h, -⟩ | h | ⟨h, -⟩ | h | h <;> rw [h] <;> decide
  rintro ⟨⟨r, pc, flags, wrote⟩, m⟩ i ⟨rfl, a, b, at_⟩ is
  replace a : r rdi = 0 := a
  replace b : r rsi = 1 := b
  rcases at_ with h | ⟨h, z⟩ | h | ⟨h, z⟩ | h | h <;> cases h
  · cases only_this (m := s.2) is 0 rfl (.cmp rdi rsi) (by decide +kernel)
    exact ⟨rfl, a, b, .inr (.inl ⟨rfl, by show (Flags.ofSub (r rdi) (r rsi)).zero = some false; rw [a, b]; decide⟩)⟩
  · cases only_this (m := s.2) is 3 rfl (.jne 4) (by decide +kernel)
    have z : flags.zero = some false := z
    refine ⟨rfl, ?_⟩
    simp only [Core.exec, z]
    exact ⟨a, b, .inr (.inr (.inl rfl))⟩
  · cases only_this (m := s.2) is 13 rfl (.cmp rdi rsi) (by decide +kernel)
    exact ⟨rfl, a, b, .inr (.inr (.inr (.inl ⟨rfl, by show (Flags.ofSub (r rdi) (r rsi)).carry = some true; rw [a, b]; decide⟩)))⟩
  · cases only_this (m := s.2) is 16 rfl (.jae 8) (by decide +kernel)
    have z : flags.carry = some true := z
    refine ⟨rfl, ?_⟩
    simp only [Core.exec, z]
    exact ⟨a, b, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · cases only_this (m := s.2) is 22 rfl (.sub rsi rdi) (by decide +kernel)
    refine ⟨rfl, (set_other (d := rsi) (q := rdi) _ (r rsi - r rdi) (by decide)).trans a, ?_, .inr (.inr (.inr (.inr (.inr rfl))))⟩
    show (if rsi = rsi then r rsi - r rdi else r rsi) = 1; rw [a, b]; decide
  · cases only_this (m := s.2) is 25 rfl (.jmp (-30)) (by decide +kernel)
    exact ⟨rfl, a, b, .inl (by show (25 : Word) + BitVec.ofNat 64 5 + (-30 : BitVec 32).signExtend 64 = 0; decide)⟩

/-! ## Loops that are off by one -/

/-- What `total.code` has, for a block of two bytes at 200, a 1 and a 2. -/
def AddsUp (code : List Byte) : Prop := ∀ (b : Buf) (sum : UInt64) (i : Nat), i < 2 ^ 64 → b.size < 2 ^ 64 → Returns linux code (Lent.mk b, sum, i) (total b sum i)
theorem total_adds_up : AddsUp total.code := total_compiled

theorem is_a_call_to_add (code : List Byte) (short : code.length ≤ 100) : ∃ b : Buf, b.size = 2 ∧ b.address = 200 ∧ total b 0 0 = 3 ∧
    Call linux code 0 100 (Lent.mk b, (0 : UInt64), 0) (tryOut code) := by
  obtain ⟨b, size, address, one, two, in_, -⟩ := small_block 200 1 2
  have b0 : b[0]'(by omega) = 1 := (Buf.getElem_eq b 0 _).trans (one (by omega))
  have b1 : b[1]'(by omega) = 2 := (Buf.getElem_eq b 1 _).trans (two (by omega))
  refine ⟨b, size, address, ?_, testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, ?_⟩, slip_is_right short _ _, fun _ h => absurd rfl h, outside_code short,
    fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  · rw [total, dite_eq_left (by omega), total, dite_eq_left (by omega), total, dite_eq_right (by omega)]; rw [b0, b1]; decide
  · match i, hi with
    | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
    | 1, _ => exact congrArg some address.symm
    | 2, _ | 3, _ => rfl
  · exact Lent.in_.2 (in_ _ rfl rfl)

/-- The loop, with `more` in front of the question if it goes on. -/
def loop (more after : List Instr) (jae : BitVec 32) (back : BitVec 32) : List Byte := assemble <|
  more ++ [.cmp rcx rdi, .jae jae] ++ after ++ [.jmp back, .mov rax rdx, .ret]
def readHere : List Instr := [.mov rax rsi, .add rax rcx, .load rax rax 0]
def addAndGoOn : List Instr := [.add rdx rax, .num rax 1, .add rcx rax]

/-- The right one. It's not what the compiler makes, but it could be. -/
def goodLoop : List Byte := loop [] (readHere ++ addAndGoOn) 31 (-40)
example : (runs 40 (tryOut goodLoop)).1.pc = 100 ∧ (runs 40 (tryOut goodLoop)).1.r rax = 3 := by decide +kernel

/-- It reads a byte first, and asks after that if there is one. So it also looks at the byte after the block, and then it forgets that. The answer is right. But that byte belongs
to somebody else, who could be writing it just then. -/
def looksFirst : List Byte := loop readHere addAndGoOn 17 (-40)
example : (runs 40 (tryOut looksFirst)).1.pc = 100 ∧ (runs 40 (tryOut looksFirst)).1.r rax = 3 := by decide +kernel
theorem looks_first : ¬ AddsUp looksFirst := by
  intro keeps
  obtain ⟨b, size, address, -, call⟩ := is_a_call_to_add looksFirst (by decide)
  obtain ⟨own, safe⟩ := (keeps b 0 0 (by decide) (by omega)).safe _ _ _ call
  have run := runFor_reaches (h := linux.until 100) 20 (tryOut looksFirst)
  have goes : ((linux.until 100).step (runs 20 (tryOut looksFirst))).isSome := by decide +kernel
  rcases (safe.blind _ run).1 202 goes ⟨.load rax rax 0, by decide +kernel, .inr (by decide +kernel : (202 : Word) = 202 + 0)⟩ with h | h | h | h
  · exact (safe.owns_only run _ h).elim (·.elim (fun h => h rfl) no_stack) id
  · exact absurd (show row _ _ _ from h) (by unfold row; decide)
  · obtain ⟨_, h, h'⟩ := h
    cases List.mem_singleton.1 h
    rw [Piece.Has, Buf.memory_at, address] at h'
    exact h' (dite_eq_right (by rw [size]; decide))
  · exact absurd (show row 300 8 202 from h) (by unfold row; decide)

/-- It stops one byte too early, so it never adds the last one. -/
def stopsEarly : List Byte := loop [.num rax 1, .add rcx rax] ([.num rax 1, .sub rcx rax] ++ readHere ++ addAndGoOn) 40 (-58)
example : (runs 40 (tryOut stopsEarly)).1.pc = 100 ∧ (runs 40 (tryOut stopsEarly)).1.r rax = 1 := by decide +kernel
theorem stops_early : ¬ AddsUp stopsEarly := by
  intro keeps
  obtain ⟨b, size, -, sum, call⟩ := is_a_call_to_add stopsEarly (by decide)
  obtain ⟨t, run, back, has, -⟩ := (keeps b 0 0 (by decide) (by omega)).answers _ _ _ call
  have stop : (linux.until 100).step (runs 40 (tryOut stopsEarly)) = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs 40 (tryOut stopsEarly) := by
    refine ((one_end (runFor_reaches 40 _) stop run).induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  rw [sum] at has
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this
  exact absurd this (by decide +kernel)

/-- What `fill.code` has. -/
def Fills (code : List Byte) : Prop := ∀ (b : Buf) (i : Nat) (v : UInt8), i < 2 ^ 64 → b.size < 2 ^ 64 → Returns linux code (b, i, v) (fill b i v)
theorem fill_fills : Fills fill.code := fill_compiled

/-- **The classic mistake.** The loop asks if `i` is at most the length, and not if it's below it. So it writes one byte too many, past the end of the block. That's how a lot of real
programs got broken into. -/
def fillsTooMuch : List Byte := assemble [
    .cmp rdi rdx, .jae 7, .mov rax rdi, .mov rdx rsi, .ret,
    .mov rax rsi, .add rax rdx, .store rax 0 rcx, .num rax 1, .add rdx rax, .jmp (-43)]
theorem fills_too_much : ¬ Fills fillsTooMuch := by
  intro keeps
  obtain ⟨b, size, address, -, -, in_, boxes⟩ := small_block 200 1 2
  have call : Call linux fillsTooMuch 0 100 (b, 0, (0 : UInt8)) (tryOut fillsTooMuch) := by
    have mine (a : Word) (h : (Passed.memory (b, (0 : Nat), (0 : UInt8))).Has a) : (a - 200).toNat < 2 :=
      (boxes a).1 (by rw [only_first b ((0 : Nat), (0 : UInt8)) rfl (only_first _ _ rfl rfl)] at h; exact h)
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, ?_, nofun⟩, slip_is_right (by decide) _ _, fun a ha =>
      ⟨apart_from_code (by decide) (mine a ha), (fun ⟨_, h, _⟩ => nomatch h), fun slip => ?_⟩, outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    · match i, hi with
      | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
      | 1, _ => exact congrArg some address.symm
      | 2, _ | 3, _ => rfl
    · rw [only_first b ((0 : Nat), (0 : UInt8)) rfl (only_first _ _ rfl rfl)]; exact in_ _ rfl rfl
    · have ha := mine a ha
      have slip : (a - 300).toNat < 8 := slip
      rw [BitVec.toNat_sub] at ha slip; simp at ha slip; omega
  obtain ⟨own, safe⟩ := (keeps b 0 0 (by decide) (by omega)).safe _ _ _ call
  have goes : ((linux.until 100).step (runs 20 (tryOut fillsTooMuch))).isSome := by decide +kernel
  have writes : chip.writes (runs 20 (tryOut fillsTooMuch)) 202 := writes_at (.store rax 0 rcx) (by decide +kernel) (by decide +kernel)
  rcases safe.never_writes (runFor_reaches 20 _) goes 202 writes with (h | h) | h
  · rw [only_first b ((0 : Nat), (0 : UInt8)) rfl (only_first _ _ rfl rfl)] at h
    exact absurd ((boxes 202).1 h) (by decide)
  · exact no_stack h
  · exact h

/-! ## Functions that call themselves, and say too little about the stack

`sumTo.code` is right, and the claim says 32 boxes for each call. This is the same code with a claim of 24. -/

def SumsWith (each : Nat) (code : List Byte) : Prop := ∀ n < 1000, Returns linux code n (sumTo n) (each * n)
theorem sumTo_with_32 : SumsWith 32 sumTo.code := fun n h => sumTo_compiled n (by omega) (by omega)

theorem is_a_call_to_sum (code : List Byte) (short : code.length ≤ 100) (n stack : Nat) (small : stack ≤ 150) :
    Call linux code 0 100 n (callWith code (BitVec.ofNat 64 n) 0) stack := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right short _ 0, fun _ h => absurd rfl h, outside_code short, fun a h => ?_, fun _ _ => trivial, trivial⟩
  · match i, hi with | 0, _ => rfl
  · have h := (onLinux.free (x := n) (show 1 ≤ 6 by decide)).1 h
    have h : 0 < depth 300 a ∧ depth 300 a ≤ stack := by
      have := (row_depth (sp := 300) (a := a) (Nat.le_refl stack) (by omega)).1 h; omega
    refine ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), fun h' => ?_, fun h => h rfl⟩
    · have h' : (a - 0).toNat < code.length := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
    · have h' : (a - 300).toNat < 8 := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-- A call with 3, and where it is after 26 steps. -/
def sumThree : chip.S := callWith sumTo.code (BitVec.ofNat 64 3) 0
def threeDeep : chip.S := runs 26 sumThree

/-- Three calls deep, it puts an address at 204. That's the 96th box. -/
theorem goes_96_deep : (linux.until 100).Reaches sumThree threeDeep ∧ ((linux.until 100).step threeDeep).isSome ∧ chip.writes threeDeep 204 :=
  ⟨runFor_reaches 26 _, by decide +kernel, writes_at (.call (-44)) (by decide +kernel) (by decide +kernel)⟩

/-- So a claim of anything less is false. -/
theorem needs_96 (stack : Nat) (less : stack < 96) : ¬ Returns linux sumTo.code 3 (sumTo 3) stack := by
  intro keeps
  have call : Call linux sumTo.code 0 100 3 sumThree stack := is_a_call_to_sum sumTo.code (by decide) 3 stack (by omega)
  obtain ⟨own, safe⟩ := keeps.safe _ _ _ call
  have ⟨run, goes, writes⟩ := goes_96_deep
  rcases safe.never_writes run goes 204 writes with (h | h) | h
  · exact h rfl
  · have h := (onLinux.free (x := (3 : Nat)) (show 1 ≤ 6 by decide)).1 h
    have h : (204 - (300 - BitVec.ofNat 64 stack) : Word).toNat < stack := h
    simp [BitVec.toNat_sub] at h; omega
  · exact h

/-- 24 boxes for each call isn't enough. -/
theorem says_too_little_each_time : ¬ SumsWith 24 sumTo.code := fun keeps => needs_96 72 (by decide) (keeps 3 (by decide))

/-- And a fixed number doesn't work, because each call inside goes a bit deeper. That's why the claim has the argument in it. -/
theorem no_fixed_number : ¬ ∀ n < 1000, Returns linux sumTo.code n (sumTo n) 64 := fun keeps => needs_96 64 (by decide) (keeps 3 (by decide))

/-- The same function, but it doesn't keep `n` while it calls itself. The inner call puts its own number in that register, so the sum comes out wrong. -/
def forgetsItsNumber : List Byte := assemble [
    .num rcx 0, .cmp rdi rcx, .jne 7, .num rax 0, .ret,
    .push rdi, .num rcx 1, .sub rdi rcx, .call (-38), .pop rcx, .add rax rdi, .ret]
theorem forgets_its_number : ¬ SumsWith 32 forgetsItsNumber := by
  intro keeps
  obtain ⟨t, run, back, has, -⟩ := (keeps 2 (by decide)).answers _ _ _ (is_a_call_to_sum forgetsItsNumber (by decide) 2 64 (by decide))
  let s := runs 60 (callWith forgetsItsNumber 2 0)
  have stop : (linux.until 100).step s = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = s := by
    refine ((one_end (runFor_reaches 60 _) stop run).induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this
  exact absurd this (by decide +kernel)

end Tests.X86
