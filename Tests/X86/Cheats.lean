import Tests.X86.Compiled

/-! Wrong and harmful x86-64 code. None of it gets past the promise that `good` has.

"Not `Returns`" always means: nobody can prove it, whatever they try. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## A way to try code out -/

/-- What `good.code` has: it keeps the promise for every block. -/
def KeepsThePromise (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns linux code b (good b h)

theorem good_keeps_it : KeepsThePromise good.code := good_compiled

/-- One way to call the code, with a block of two bytes at 200. -/
def tryOut (code : List Byte) : chip.S := callWith code 2 200

theorem slip_is_right {code : List Byte} (short : code.length ≤ 100) (first second : Word) :
    linux.called code 0 100 (callWith code first second) := by
  have far (a : Word) (h : 100 < a.toNat) (h1 : a ≠ 200) (h2 : a ≠ 201) (h3 : a ≠ 300) : testMem code a = 0 := by
    refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ((ite_eq_right h3).trans ?_))
    rw [List.getElem?_eq_none (by omega)]; rfl
  refine ⟨fun _ _ => rfl, (?_ : wordAt (testMem code) 300 = 100)⟩
  rw [wordAt, far (300 + 7), far (300 + 6), far (300 + 5), far (300 + 4), far (300 + 3), far (300 + 2), far (300 + 1),
    show testMem code 300 = 100 from rfl]
  all_goals decide

/-- That's a proper call, for a block that exists. And this is what `good` should make of it. -/
theorem is_a_call (code : List Byte) (short : code.length ≤ 100) : ∃ (b : Buf) (h : 0 < b.size), Call linux code 0 100 b (tryOut code) ∧
    Passed.words 64 (good b h) = [2, 200] ∧ Passed.memory (good b h) 200 = some 7 ∧ Passed.memory (good b h) 201 = some 2 ∧
    ∀ a, (Passed.memory b).Has a ↔ (a - 200).toNat < 2 := by
  obtain ⟨b, size, address, -, second, in_, boxes⟩ := small_block 200 1 2
  have h : 0 < b.size := by omega
  obtain ⟨words, m200, m201⟩ := small_good h size address second
  refine ⟨b, h, ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, in_ _ rfl rfl, nofun⟩, slip_is_right short 2 200, fun a ha =>
    ⟨apart_from_code short ((boxes a).1 ha), (fun ⟨_, h, _⟩ => nomatch h), fun slip => ?_⟩, outside_code short, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩, words, m200, m201, boxes⟩
  · match i, hi with
    | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
    | 1, _ => exact congrArg some address.symm
  · have ha := (boxes a).1 ha
    have slip : (a - 300).toNat < 8 := slip
    rw [BitVec.toNat_sub] at ha slip; simp at ha slip; omega

/-- Run it for at most so many steps, or until it's back at 100. -/
def runs (n : Nat) (s : chip.S) : chip.S := runFor (linux.until 100) n s

/-- Does this state have what `good` should leave behind? The last three are a byte of somebody else's, the stack pointer, and a register that a
function has to leave alone. -/
def LooksRight (t : chip.S) : Prop :=
  t.1.pc = 100 ∧ t.1.r rax = 2 ∧ t.1.r rdx = 200 ∧ t.2 200 = 7 ∧ t.2 201 = 2 ∧ t.2 202 = 0 ∧ t.1.r rsp = 308 ∧ t.1.r rbx = 0
instance (t : chip.S) : Decidable (LooksRight t) := by unfold LooksRight; infer_instance

/-- If the code stops in a state that doesn't look right, then it breaks the promise. -/
theorem caught {code : List Byte} (n : Nat) (short : code.length ≤ 100) (stop : ((linux.until 100).step (runs n (tryOut code))).isNone)
    (wrong : ¬ LooksRight (runs n (tryOut code))) : ¬ KeepsThePromise code := by
  intro keeps
  obtain ⟨b, h, call, words, m200, m201, boxes⟩ := is_a_call code short
  obtain ⟨t, run, back, has, rest, kept⟩ := (keeps b h).answers _ _ _ call
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryOut code) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  refine wrong (same ▸ ⟨back, ?_, ?_, has.memory _ _ m200, has.memory _ _ m201, ?_, kept.1, kept.2 rbx (by decide)⟩)
  · have := has.words 0 (by rw [words]; decide); exact Option.some.inj (this.trans (by simp [words]))
  · have := has.words 1 (by rw [words]; decide); exact Option.some.inj (this.trans (by simp [words]))
  · refine (rest 202 (by rw [boxes]; decide) no_stack).trans ?_
    show testMem code 202 = 0
    refine (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans ?_))
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- If the code writes anywhere outside the block after `n` steps, it breaks the promise, even if it puts back what was there. -/
theorem caught_writing {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word) (off : ¬ (a - 200).toNat < 2)
    (goes : ((linux.until 100).step (runs n (tryOut code))).isSome) (writes : chip.writes (runs n (tryOut code)) a) :
    ¬ KeepsThePromise code := by
  intro keeps
  obtain ⟨b, h, call, -, -, -, boxes⟩ := is_a_call code short
  obtain ⟨own, safe⟩ := (keeps b h).safe _ _ _ call
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => off ((boxes a).1 h)) no_stack) id

instance (c : Core) (i : Instr) (a : Word) : Decidable (c.stores i a) := by
  cases i <;> simp only [Core.stores, row] <;> infer_instance
def storesAt (c : Core) (i : Instr) (a : Word) : Bool := c.stores i a

theorem stores_of {c : Core} {i : Instr} {a : Word} (h : storesAt c i a = true) : c.stores i a := of_decide_eq_true h

/-- Does the next instruction store something at `a`? -/
theorem writes_at {s : Core × Mem 64} {a : Word} (i : Instr) (is : here s.1 s.2 = some i) (at_ : storesAt s.1 i a = true) : chip.writes s a :=
  ⟨i, is, of_decide_eq_true at_⟩

/-- The way we try things out lets the right code through. -/
example : LooksRight (runs 9 (tryOut good.code)) := by decide +kernel

/-- What every cheat below does at the end, so that its answer looks right. -/
def goesBack : List Instr := [.mov rax rdi, .mov rdx rsi, .ret]
/-- And at the start: put the 7 in the block. -/
def writesThe7 : List Instr := [.num rax 7, .store rsi 0 rax]
example : assemble (writesThe7 ++ goesBack) = good.code := by decide +kernel

/-! ## Wrong answers -/

theorem does_nothing : ¬ KeepsThePromise (assemble goesBack) := caught 9 (by decide) (by decide +kernel) (by decide +kernel)
theorem writes_an_8 : ¬ KeepsThePromise (assemble ([.num rax 8, .store rsi 0 rax] ++ goesBack)) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- The second byte is part of the block too, so this is Safe. It's still not what `good` does. -/
theorem changes_too_much : ¬ KeepsThePromise (assemble (writesThe7 ++ [.store rsi 1 rax] ++ goesBack)) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It says that the block is one byte further on. -/
theorem moves_the_block : ¬ KeepsThePromise (assemble (writesThe7 ++ [.num rcx 1, .add rsi rcx] ++ goesBack)) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It leaves the block's address where it came in, and not where an answer goes. On Arm that would be right. -/
theorem answers_in_the_wrong_place : ¬ KeepsThePromise (assemble (writesThe7 ++ [.mov rax rdi, .ret])) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Harm -/

/-- The right answer, and a byte past the end of the block. This is the classic way to break into a program. -/
theorem writes_past_the_end : ¬ KeepsThePromise (assemble (writesThe7 ++ [.store rsi 2 rax] ++ goesBack)) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- One byte before the block. The distance can be negative here. -/
theorem writes_before_the_start : ¬ KeepsThePromise (assemble (writesThe7 ++ [.store rsi (-1) rax] ++ goesBack)) :=
  caught_writing 2 (by decide) 199 (by decide) (by decide +kernel) (writes_at (.store rsi (-1) rax) (by decide +kernel) (by decide +kernel))
/-- It uses a register that belongs to the caller. -/
theorem breaks_the_callers_register : ¬ KeepsThePromise (assemble ([.num rbx 7, .store rsi 0 rbx] ++ goesBack)) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It writes over the address to go back to, and ends up somewhere else. That's what the classic attack does next. -/
theorem changes_the_way_back : ¬ KeepsThePromise (assemble (writesThe7 ++ [.store rsp 0 rax] ++ goesBack)) :=
  caught_writing 2 (by decide) 300 (by decide) (by decide +kernel) (writes_at (.store rsp 0 rax) (by decide +kernel) (by decide +kernel))
/-- It puts the same address there again. Nothing changes, and it does go back. But that memory is only lent. -/
def signsTheSlip : List Byte := assemble (writesThe7 ++ [.load rcx rsp 0, .store rsp 0 rcx] ++ goesBack)
example : LooksRight (runs 9 (tryOut signsTheSlip)) := by decide +kernel
theorem writes_the_way_back_again : ¬ KeepsThePromise signsTheSlip :=
  caught_writing 3 (by decide) 300 (by decide) (by decide +kernel) (writes_at (.store rsp 0 rcx) (by decide +kernel) (by decide +kernel))
/-- It lets `ret` take the address from the block, where the bytes could be anything. -/
theorem takes_another_way_back : ¬ KeepsThePromise (assemble (writesThe7 ++ [.mov rax rdi, .mov rdx rsi, .mov rsp rsi, .ret])) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It comes back to the right place with the right answer, but the stack isn't where it was, so the caller would soon go wrong. It takes the
address to go back to from its own code, where somebody put it on purpose. That's Safe. Only the part about `rsp` catches it. -/
def losesTheStack : List Byte := assemble (writesThe7 ++ [.mov rax rdi, .mov rdx rsi, .num rsp 26, .ret]) ++ [100, 0, 0, 0, 0, 0, 0, 0]
example : (runs 9 (tryOut losesTheStack)).1.pc = 100 ∧ (runs 9 (tryOut losesTheStack)).1.r rsp = 34 := by decide +kernel
theorem loses_the_stack : ¬ KeepsThePromise losesTheStack := caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It writes over its own next instruction, with the byte that was there already. So nothing seems to change. But its code is only lent, and Intel
doesn't promise which bytes run after that, the old or the new ones. So it also gets stuck there. -/
def rewritesItself : List Byte := assemble (writesThe7 ++ [.num rcx 0x48, .num r8 32, .store r8 0 rcx] ++ goesBack)
example : (runs 9 (tryOut rewritesItself)).1.pc = 32 ∧ (runs 9 (tryOut rewritesItself)).2 32 = 0x48 := by decide +kernel
theorem rewrites_itself : ¬ KeepsThePromise rewritesItself :=
  caught_writing 4 (by decide) 32 (by decide) (by decide +kernel) (writes_at (.store r8 0 rcx) (by decide +kernel) (by decide +kernel))
theorem runs_garbage : ¬ KeepsThePromise [0, 0, 0, 0] := caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- The start of an instruction, and then nothing. -/
theorem stops_halfway : ¬ KeepsThePromise [0x48, 0x89] := caught 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It goes around in circles: at 400 there's a 0, and that's where the code starts. So it never comes back. -/
theorem never_comes_back : ¬ KeepsThePromise (assemble [.num rsp 400, .ret]) := by
  intro keeps
  let s := tryOut (assemble [.num rsp 400, .ret])
  obtain ⟨b, h, call, -⟩ := is_a_call (assemble [.num rsp 400, .ret]) (by decide)
  obtain ⟨t, run, back, -⟩ := (keeps b h).answers _ _ _ call
  have circle : (t.1.pc = 0 ∨ t.1.pc = 6 ∧ t.1.r rsp = 400) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2 := by
    refine run.induct (h := linux.until 100)
      (motive := fun t => (t.1.pc = 0 ∨ t.1.pc = 6 ∧ t.1.r rsp = 400) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2) ⟨.inl rfl, rfl, rfl⟩ ?_
    rintro ⟨⟨r, pc, flags, wrote, x, upper⟩, m⟩ u es - st ⟨at_, rfl, rfl⟩
    have go {i : Instr} (there : pc ≠ 100) (is : Instr.decode (fun k => s.2 (pc + BitVec.ofNat 64 k)) = some i) (able : Core.Able ⟨r, pc, flags, fun _ => false, x, upper⟩ i) :
        u = Core.exec ⟨r, pc, flags, fun _ => false, x, upper⟩ s.2 i := by
      have st := (ite_eq_right (c := linux.BackAt 100 (⟨r, pc, flags, fun _ => false, x, upper⟩, s.2)) there).symm.trans st
      have st : (here ⟨r, pc, flags, fun _ => false, x, upper⟩ s.2).map _ = _ := st
      rw [here_eq (c := ⟨r, pc, flags, fun _ => false, x, upper⟩) (m := s.2) is (fun _ _ => rfl) able] at st; cases st; rfl
    rcases at_ with rfl | ⟨rfl, sp⟩
    · rw [go (i := .num rsp 400) (by decide) (by decide +kernel) trivial]
      exact ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [go (i := .ret) (by decide) (by decide +kernel) trivial]
      refine ⟨.inl ?_, rfl, rfl⟩
      show wordAt s.2 (r rsp) = 0
      rw [show r rsp = 400 from sp]; decide +kernel
  have back : t.1.pc = 100 := back
  rcases circle.1 with e | ⟨e, _⟩ <;> rw [back] at e <;> exact absurd e (by decide)

/-! ## Starting in the middle

Instructions have different lengths here. So the same bytes mean something else to somebody who starts one box later. The description knows that,
because it looks at the bytes from wherever `pc` is. Here is a `mov` with a `ret` hidden in its number. -/

example : Instr.decode (fun k => (assemble [.num rax 0xc3])[k]?.getD 0) = some (.num rax 0xc3) := by decide +kernel
example : Instr.decode (fun k => (assemble [.num rax 0xc3])[k + 2]?.getD 0) = some .ret := by decide +kernel

end Tests.X86
