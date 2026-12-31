import LeanLean.Compiler.Chip
import LeanLean.Compiler.Ledger
import LeanLean.Compiler.Middle

/-! # Layer 5: from the middle to machine code, with the proof

This is the compiler for every chip with registers. A chip says how it puts a number in a register, adds, loads, compares, jumps and so on, and proves of each of those few instructions
that it does that (`Numbers` and `Pieces`). Everything else is here, once for all of them: which registers a function uses for what, how a sum is worked out, how steps follow each
other, and where the two ways after a question are. So is the proof.

`X86/Code.lean` and `Arm/Code.lean` fill in the two structures. -/

namespace LeanLean.Compile

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

variable {T : Target 64}

/-! ## Numbers -/

/-- **English:** what a chip can do with numbers, and with one byte or eight in memory. `d` is always the register that the answer goes to.

- `param i`: the register that the argument's number `i` comes in.
- `work n d`: number `d` of the registers to work in, if the first `n` numbers of the argument stay where they are.
- `rank n q`: 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`.
- `Own q`: a function may use this register for itself.
- `num`, `move`, `low`, `not`: put a number there, or a copy of a register, its lowest byte, or all its bits the other way around.
- `fixed op v d a`: put what comes out of `a` and the number `v` in `d`, with `v` inside of the instructions. Not every number fits there, so there may be no such way.
- `limits.inside op v`: is there such a way?
- `two op sure n d t a b`: put what comes out of `a` and `b` in `work n d`. The registers from `work n t` on are free. `sure` says that `b` isn't 0.
- `load`, `store`, `loadWord`, `storeWord`: one byte or eight, at the address in a register plus a number.
- `loadSp d j`, `storeSp j q`: the eight boxes in place `j` on the stack, seen from the stack pointer.
- `down k`, `up k`: move the stack pointer by `k` times eight boxes.
- `level`: what the stack pointer has to be for that, like a multiple of 16. -/
structure Numbers extends Chip where
  limits    : Limits
  param     : Nat → Reg
  work      : Nat → Nat → Reg
  rank      : Nat → Reg → Nat
  Own       : Reg → Prop
  num       : Reg → Nat → List Instr
  move      : Reg → Reg → List Instr
  low       : Reg → Reg → List Instr
  not       : Reg → Reg → List Instr
  fixed     : Op → Nat → Option (Reg → Reg → List Instr)
  two       : Op → Bool → Nat → Nat → Nat → Reg → Reg → List Instr
  load      : Reg → Reg → Nat → Instr
  store     : Reg → Nat → Reg → Instr
  loadWord  : Reg → Reg → Nat → Instr
  storeWord : Reg → Nat → Reg → Instr
  loadSp    : Reg → Nat → Instr
  storeSp   : Nat → Reg → Instr
  down      : Nat → Instr
  up        : Nat → Instr
  level     : Word → Prop
  rank_work  : ∀ n ≤ limits.args, ∀ d < limits.room n, rank n (work n d) = d + 1
  rank_param : ∀ n ≤ limits.args, ∀ i < n, rank n (param i) = 0
  work_own   : ∀ n ≤ limits.args, ∀ d < limits.room n, Own (work n d)
  param_own  : ∀ i < limits.args, Own (param i)
  param_ne   : ∀ i < limits.args, ∀ j < limits.args, i ≠ j → param i ≠ param j
  number_le  : limits.number ≤ 2 ^ 64
  num_right  : ∀ {d v}, Own d → v < limits.number → ∀ s, toChip.Makes (num d v) s d (BitVec.ofNat 64 v)
  move_right : ∀ {d a}, Own d → ∀ s, toChip.Makes (move d a) s d (r s.1 a)
  low_right  : ∀ {d a}, Own d → ∀ s, toChip.Makes (low d a) s d (((r s.1 a).setWidth 8).setWidth 64)
  not_right  : ∀ {d a}, Own d → ∀ s, toChip.Makes (not d a) s d (~~~ r s.1 a)
  fixed_right : ∀ {op v f}, fixed op v = some f → v < limits.number → ∀ {d a}, Own d → Own a → ∀ s, toChip.Makes (f d a) s d (op.eval (r s.1 a) (BitVec.ofNat 64 v))
  inside_right : ∀ {op v}, limits.inside op v = true → (fixed op v).isSome = true
  two_right  : ∀ {op sure n d t a b}, n ≤ limits.args → d < t → t ≤ d + 2 → t + limits.extra op sure ≤ limits.room n → Own a → rank n a ≤ d + 1 → Own b → rank n b ≤ t →
    b ≠ work n d → ∀ s, (sure = true → r s.1 b ≠ 0) → toChip.Calm s (two op sure n d t a b) ∧
      r (toChip.run s (two op sure n d t a b)).1 (work n d) = op.eval (r s.1 a) (r s.1 b) ∧ ∀ q, rank n q ≤ d → r (toChip.run s (two op sure n d t a b)).1 q = r s.1 q
  load_right : ∀ {d b i}, Own d → Own b → i < limits.offset → toChip.Plain (load d b i) ∧ (∀ c a, ¬ stores c (load d b i) a) ∧
    (∀ c a, loads c (load d b i) a ↔ a = r c b + BitVec.ofNat 64 i) ∧
    ∀ c m, r (exec c m (load d b i)).1 d = (m (r c b + BitVec.ofNat 64 i)).setWidth 64 ∧ ∀ q, q ≠ d → r (exec c m (load d b i)).1 q = r c q
  store_right : ∀ {b i v}, Own b → i < limits.offset → toChip.Plain (store b i v) ∧ (∀ c a, ¬ loads c (store b i v) a) ∧
    (∀ c a, stores c (store b i v) a ↔ a = r c b + BitVec.ofNat 64 i) ∧
    ∀ c m, (∀ q, r (exec c m (store b i v)).1 q = r c q) ∧ (exec c m (store b i v)).2 = fun a => if a = r c b + BitVec.ofNat 64 i then (r c v).setWidth 8 else m a
  loadWord_right : ∀ {d b i}, Own d → Own b → limits.wide i = true → toChip.Plain (loadWord d b i) ∧ (∀ c a, ¬ stores c (loadWord d b i) a) ∧
    (∀ c a, loads c (loadWord d b i) a ↔ row (r c b + BitVec.ofNat 64 i) 8 a) ∧
    ∀ c m, r (exec c m (loadWord d b i)).1 d = wordAt m (r c b + BitVec.ofNat 64 i) ∧ ∀ q, q ≠ d → r (exec c m (loadWord d b i)).1 q = r c q
  storeWord_right : ∀ {b i v}, Own b → limits.wide i = true → toChip.Plain (storeWord b i v) ∧ (∀ c a, ¬ loads c (storeWord b i v) a) ∧
    (∀ c a, stores c (storeWord b i v) a ↔ row (r c b + BitVec.ofNat 64 i) 8 a) ∧
    ∀ c m, (∀ q, r (exec c m (storeWord b i v)).1 q = r c q) ∧ (exec c m (storeWord b i v)).2 = putWord m (r c b + BitVec.ofNat 64 i) (r c v)
  loadSp_right : ∀ {d j c}, Own d → j < 512 → level (sp c) → able c (loadSp d j) ∧ (∀ a, ¬ stores c (loadSp d j) a) ∧
    (∀ a, loads c (loadSp d j) a → row (sp c + BitVec.ofNat 64 (8 * j)) 8 a) ∧
    ∀ m, pc (exec c m (loadSp d j)).1 = pc c + BitVec.ofNat 64 (bytes (loadSp d j)).length ∧ sp (exec c m (loadSp d j)).1 = sp c ∧
      r (exec c m (loadSp d j)).1 d = wordAt m (sp c + BitVec.ofNat 64 (8 * j)) ∧ ∀ q, q ≠ d → r (exec c m (loadSp d j)).1 q = r c q
  storeSp_right : ∀ {j q c}, j < 512 → level (sp c) → able c (storeSp j q) ∧ (∀ a, ¬ loads c (storeSp j q) a) ∧
    (∀ a, stores c (storeSp j q) a → row (sp c + BitVec.ofNat 64 (8 * j)) 8 a) ∧
    ∀ m, pc (exec c m (storeSp j q)).1 = pc c + BitVec.ofNat 64 (bytes (storeSp j q)).length ∧ sp (exec c m (storeSp j q)).1 = sp c ∧
      (∀ p, r (exec c m (storeSp j q)).1 p = r c p) ∧ (exec c m (storeSp j q)).2 = putWord m (sp c + BitVec.ofNat 64 (8 * j)) (r c q)
  down_right : ∀ {k c}, k < 512 → able c (down k) ∧ (∀ a, ¬ loads c (down k) a) ∧ (∀ a, ¬ stores c (down k) a) ∧
    ∀ m, pc (exec c m (down k)).1 = pc c + BitVec.ofNat 64 (bytes (down k)).length ∧ sp (exec c m (down k)).1 = sp c - BitVec.ofNat 64 (8 * k) ∧
      ∀ q, Own q ∨ q ∈ theirs → r (exec c m (down k)).1 q = r c q
  up_right : ∀ {k c}, k < 512 → able c (up k) ∧ (∀ a, ¬ loads c (up k) a) ∧ (∀ a, ¬ stores c (up k) a) ∧
    ∀ m, pc (exec c m (up k)).1 = pc c + BitVec.ofNat 64 (bytes (up k)).length ∧ sp (exec c m (up k)).1 = sp c + BitVec.ofNat 64 (8 * k) ∧
      ∀ q, Own q ∨ q ∈ theirs → r (exec c m (up k)).1 q = r c q
  own_theirs : ∀ {q}, Own q → q ∉ theirs

namespace Numbers
variable (N : Numbers)

/-- The register that ends up with the number, if `work n d` is the first free one. The first `n` numbers of the argument stay where they are, and thing `k` that the
function got on the way is in `work n k`. -/
def reg (n : Nat) : Num → Nat → N.Reg
  | .arg i, d => if i < N.limits.args then N.param i else N.work n d
  | .got k, _ => N.work n k
  | _, d => N.work n d

/-- The way to do this with a number that goes inside of the instructions, if there is one. -/
def brief (op : Op) : Num → Option (N.Reg → N.Reg → List N.Instr)
  | .lit v => N.fixed op v
  | _ => none

/-- The code that works the number out, using the registers from `work n d` on. `z` is how many eights the stack pointer is below the first place on the stack that has something for this function. -/
def code (z n : Nat) : Num → Nat → List N.Instr
  | .arg i, d => if i < N.limits.args then [] else [N.loadSp (N.work n d) (z + (i - N.limits.args))]
  | .got _, _ => []
  | .lit v, d => N.num (N.work n d) v
  | .two op a b, d =>
    match N.brief op b with
    | some f => code z n a d ++ f (N.work n d) (N.reg n a d)
    | none => code z n a d ++ code z n b (d + 1) ++ N.two op b.sure n d (d + 1 + b.takes N.limits) (N.reg n a d) (N.reg n b (d + 1))
  | .byte a, d => code z n a d ++ N.low (N.work n d) (N.reg n a d)
  | .not a, d => code z n a d ++ N.not (N.work n d) (N.reg n a d)

/-- The numbers of the argument are where they belong: the first `n` in their registers, and `w` places on the stack from `base` on have the numbers from `limits.args` on in `ys`. -/
structure Has (n w : Nat) (base : Word) (ys : List Word) (s : N.Core × Mem 64) : Prop where
  regs : ∀ i < n, N.r s.1 (N.param i) = ys[i]?.getD 0
  put  : ∀ j < w, wordAt s.2 (base + BitVec.ofNat 64 (8 * j)) = ys[N.limits.args + j]?.getD 0

/-- The first `g` things that it got are in the registers to work in. -/
def HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : N.Core) : Prop := ∀ k < g, N.r c (N.work n k) = (gs[k]?.getD default).value.full

variable {N}

theorem brief_right {op : Op} {b : Num} {f : N.Reg → N.Reg → List N.Instr} (h : N.brief op b = some f) (small : ∀ v, b = .lit v → v < N.limits.number) {d a : N.Reg}
    (own : N.Own d) (own' : N.Own a) (xs : List Word) (gs : List (Got 64)) (s : N.Core × Mem 64) : N.Makes (f d a) s d (op.eval (N.r s.1 a) (b.eval xs gs)) := by
  cases b with
  | lit v => exact N.fixed_right h (small v rfl) own own' s
  | _ => cases h

/-- A number that's written in the code is small enough either way, whether it goes inside of the instructions or in a register. And if there's no way to put it inside, it has one. -/
theorem second_ok {op : Op} {b : Num} {n w g room k : Nat} (ok : b.goesInside N.limits op = true ∨ b.ok N.limits n w g room = true ∧ k ≤ room + 1) :
    (∀ v, b = .lit v → v < N.limits.number) ∧ (N.brief op b = none → b.ok N.limits n w g room = true ∧ k ≤ room + 1) := by
  rcases ok with ok | ok
  · cases b with
    | lit v =>
      simp only [Num.goesInside, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨fun _ e => by cases e; exact ok.1, fun none => ?_⟩
      have := N.inside_right ok.2
      rw [brief] at none; rw [none] at this; cases this
    | _ => cases ok
  · refine ⟨fun v e => ?_, fun _ => ok⟩
    subst e
    have := ok.1
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1

/-- It's only about the first registers, and about those places on the stack. -/
theorem Has.same {n w : Nat} {base : Word} {ys : List Word} {s s' : N.Core × Mem 64} (has : N.Has n w base ys s) (regs : ∀ i < n, N.r s'.1 (N.param i) = N.r s.1 (N.param i))
    (mem : ∀ a, row base (8 * w) a → s'.2 a = s.2 a) : N.Has n w base ys s' :=
  ⟨fun i hi => (regs i hi).trans (has.regs i hi), fun j hj => (wordAt_same fun a ha => mem a (by
    have := a.isLt; have := base.isLt
    simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢; omega)).trans (has.put j hj)⟩
/-- What stays the same below `d` keeps the argument and everything it got. -/
theorem Has.keep {n w : Nat} {base : Word} {ys : List Word} (few : n ≤ N.limits.args) {s s' : N.Core × Mem 64} {d : Nat} (has : N.Has n w base ys s) (mem : s'.2 = s.2)
    (same : ∀ q, N.rank n q ≤ d → N.r s'.1 q = N.r s.1 q) : N.Has n w base ys s' :=
  ⟨fun i hi => (same _ (by rw [N.rank_param _ few i hi]; omega)).trans (has.regs i hi), fun j hj => by rw [mem]; exact has.put j hj⟩
theorem HasGot.keep {n : Nat} (few : n ≤ N.limits.args) {gs : List (Got 64)} {g d : Nat} (le : g ≤ N.limits.room n) (le' : g ≤ d) {c c' : N.Core} (got : N.HasGot n gs g c)
    (same : ∀ q, N.rank n q ≤ d → N.r c' q = N.r c q) : N.HasGot n gs g c' :=
  fun k hk => (same _ (by rw [N.rank_work n few k (by omega)]; omega)).trans (got k hk)

theorem rank_ne {n d : Nat} (few : n ≤ N.limits.args) (hd : d < N.limits.room n) {q : N.Reg} (hq : N.rank n q ≤ d) : q ≠ N.work n d := by
  rintro rfl; rw [N.rank_work n few d hd] at hq; omega

/-- The register that a number ends up in, seen from the next free one. -/
theorem reg_rank {n w g d room : Nat} (few : n ≤ N.limits.args) (le : g ≤ N.limits.room n) (_ : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (e : Num)
    (ok : e.ok N.limits n w g room = true) : N.Own (N.reg n e d) ∧ (N.rank n (N.reg n e d) ≤ g ∨ (N.rank n (N.reg n e d) = d + 1 ∧ 1 ≤ room)) := by
  cases e with
  | arg i =>
    simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : i < N.limits.args
    · have : i < n := by omega
      rw [reg, ite_eq_left h]
      exact ⟨N.param_own i h, .inl (by rw [N.rank_param n few i this]; omega)⟩
    · have := hi (by omega)
      rw [reg, ite_eq_right h]
      exact ⟨N.work_own n few d (by omega), .inr ⟨N.rank_work n few d (by omega), by omega⟩⟩
  | got k => have : k < g := by simpa [Num.ok] using ok
             exact ⟨N.work_own n few k (by omega), .inl (by rw [reg, N.rank_work n few k (by omega)]; omega)⟩
  | _ =>
    have : 1 ≤ room := by simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok; omega
    have := hi this; exact ⟨N.work_own n few d (by omega), .inr ⟨by rw [reg, N.rank_work n few d (by omega)]; all_goals nofun, by omega⟩⟩

/-- A number that's in a register already doesn't take a new one. -/
theorem reg_takes {n w g d room : Nat} (few : n ≤ N.limits.args) (le : g ≤ N.limits.room n) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (e : Num)
    (ok : e.ok N.limits n w g room = true) : N.rank n (N.reg n e d) ≤ d + e.takes N.limits := by
  cases e with
  | arg i =>
    simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : i < N.limits.args
    · rw [reg, ite_eq_left h, N.rank_param _ few i (by omega)]; omega
    · have := hi (by omega)
      rw [reg, ite_eq_right h, N.rank_work _ few d (by omega), Num.takes, ite_eq_right h]; omega
  | got j => have : j < g := by simpa [Num.ok] using ok
             rw [reg, N.rank_work _ few j (by omega)]; omega
  | _ => rcases (N.reg_rank few le lo hi _ ok).2 with h | h <;> simp only [Num.takes] <;> omega

/-- The code for a number works it out, stores nothing, and touches only its own registers.

**Math:** the code for e puts the value of e in its register, stores nothing, and keeps every register in front of d. The only boxes that it looks at are the w places on the stack from base on.

**English:** the code for a sum like `(a + 5) * b` leaves the right number in the right register, on every chip. It changes no memory, and it doesn't disturb any number that's still needed. All that it may look at is
what the function has on the stack.

**Goal:** all code that the compiler writes works out numbers: the place to load from, what to store, what to compare. This says once, for all chips, that those numbers are the right ones.

**If:**
- `few`: the first `n` numbers of the argument are in registers, and there are that many registers for them.
- `far`, `at_`, `level`: what the function has on the stack begins at `base`. That's a place that the chip can load from, and it isn't too far from the stack pointer.
- `le`, `lo`: the numbers that the function got before are in registers of their own, all in front of `d`.
- `hi`: if the sum needs registers to work in, there are enough from `d` on.
- `ok`: the chip can do each operation in the sum, and the registers are enough for it.
- `has`: what came in is in its registers, or on the stack.
- `got`: what the function got before is in its registers too.

**Proof:** a chip that says, for each single operation, which instructions do it, and that proves that they do. This proof doesn't know which chip it is.
- `Compile.Num`: go by how the sum is put together.
  Why: it's a number that's there already, a constant, or something made of smaller sums. So if it's right for the smaller ones, we only need to look at one operation.
- `rk`, `one`: everything before that is still there.
  Why: each piece only touches registers from its own place on. The proof keeps count of that for each of them.
- `arg`: a number that came in needs no code if it's in a register, and otherwise the code gets it from the stack.
  Why: `has` says where it is.
  - `i < N.limits.args`: it's one of the first few, so it's in its register, and no code runs.
    Why: the compiler checked that this register still holds it, and that check is in `ok`.
  - `¬i < N.limits.args`: it's on the stack, and one instruction puts it in the next free register.
    Why: the chip has the proof that this instruction gets what's in that place. The place is one of those that the function may look at, and `ok` says that a register is free.
- `got`: the same goes for a number that the function got before.
  Why: it's in its register too.
  - `hk`: the function has really got that one by now.
    Why: the compiler checked it, and that check is in `ok`.
  - `part 1`: no code runs, so it touches no memory.
    Why: the code is empty.
  - `part 3`: the register isn't one of those further on.
    Why: what the function got has places in front of `d`.
- `lit`: a constant takes one small step.
  Why: the chip has the proof that its instructions put that number there.
  - `hd`: there's a register for it.
    Why: `ok` says that at least one is free.
  - `end`: the chip puts the constant there.
    Why: that's one of the small steps that each chip proves.
- `two`: do the first of the two smaller sums, then the second one, and then the one operation with both results.
  Why: the second one only uses registers further on. So the result of the first one stays where it is. The chip has the proof that its instructions give what `Op.eval` says, and that's what Lean
  says. If the second number is a constant that fits in the instruction, it goes right in there.
  - `okb, r1, oka`, `small, okb`: both smaller sums are fine too.
    Why: the check that the compiler did goes through all of the sum, so it went through these two.
  - `hd`, `hd'`: there's a register for the result.
    Why: `ok` asks for one more than the smaller sums need.
  - `h_1`: if the second one is a small constant, it goes right into the instruction.
    Why: the chip has a proof for those instructions, `brief_right`.
  - `h_2`: otherwise it gets a register of its own.
    Why: that one is further on than the result of the first sum. So the first result is still there when the operation needs it.
- `byte`: to keep only the lowest byte of a sum, do the sum first and then cut the rest off.
  Why: the chip has a proof for that one instruction.
  - `hd`: there's a register for it.
    Why: the sum needs at least one, and the result can go there.
  - `q, v, k`: the sum and the cut, one after the other, do the right thing.
    Why: it's true for the smaller sum, and the chip has the proof for the rest.
  - `part 3`: the result is where it should be.
    Why: it goes in the register at `d`, and nothing went further on for good.
- `not`: to turn all bits of a sum around, do the sum first, and then turn them.
  Why: it goes the same way, with another instruction at the end.
  - `hd`: there's a register for it.
    Why: the sum needs at least one, and the result can go there.
  - `q, v, k`: the sum and the instruction that turns the bits do the right thing.
    Why: it's true for the smaller sum, and the chip has the proof for the rest.
  - `part 3`: the result is where it should be.
    Why: it goes in the register at `d`.

That's one of the shared proofs. Loading, storing, choosing and calling go the same way: the chip proves one small step, and all the rest is proved once. What the instructions really do is our
description of each chip, and that's not proved. -/
theorem code_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ N.limits.args) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : N.Core × Mem 64)
    (far : z + w ≤ 512) (at_ : N.sp s.1 + BitVec.ofNat 64 (8 * z) = base) (level : N.level (N.sp s.1)) (le : g ≤ N.limits.room n) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (ok : e.ok N.limits n w g room = true)
    (has : N.Has n w base xs s) (got : N.HasGot n gs g s.1) :
    N.Peeks (row base (8 * w)) s (N.code z n e d) ∧ N.r (N.run s (N.code z n e d)).1 (N.reg n e d) = e.eval xs gs ∧ N.rank n (N.reg n e d) ≤ d + 1 ∧
      ∀ q, N.rank n q ≤ d → N.r (N.run s (N.code z n e d)).1 q = N.r s.1 q := by
  have rk {d room : Nat} (e : Num) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (ok : e.ok N.limits n w g room = true) :=
    (reg_rank few le lo hi e ok).2
  -- One more thing with a number.
  have one {a : Num} {d : Nat} (s : N.Core × Mem 64) (hd : d < N.limits.room n) {is : List N.Instr} {v₀ : Word}
      (iha : N.Peeks (row base (8 * w)) s (N.code z n a d) ∧ N.r (N.run s (N.code z n a d)).1 (N.reg n a d) = a.eval xs gs ∧ N.rank n (N.reg n a d) ≤ d + 1 ∧
        ∀ q, N.rank n q ≤ d → N.r (N.run s (N.code z n a d)).1 q = N.r s.1 q)
      (last : ∀ u : N.Core × Mem 64, N.r u.1 (N.reg n a d) = a.eval xs gs → N.Makes is u (N.work n d) v₀) :
      N.Peeks (row base (8 * w)) s (N.code z n a d ++ is) ∧ N.r (N.run s (N.code z n a d ++ is)).1 (N.work n d) = v₀ ∧
        ∀ q, N.rank n q ≤ d → N.r (N.run s (N.code z n a d ++ is)).1 q = N.r s.1 q := by
    obtain ⟨q, v, -, k⟩ := iha
    obtain ⟨q', v', k'⟩ := last _ v
    refine ⟨q.append q'.peeks, ?_, fun q hq => ?_⟩
    · rw [Chip.run_append]; exact v'
    · rw [Chip.run_append]; exact (k' q (rank_ne few hd hq)).trans (k q hq)
  induction e generalizing d room s with
  | arg i =>
    simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : i < N.limits.args
    · have hn : i < n := by omega
      rw [code, reg, ite_eq_left h, ite_eq_left h]
      exact ⟨Chip.calm_nil.peeks, has.regs i hn, by rw [N.rank_param _ few i hn]; omega, fun _ _ => rfl⟩
    · have hd : d < N.limits.room n := by have := hi (by omega); omega
      obtain ⟨able, none_, looks, does⟩ := N.loadSp_right (d := N.work n d) (j := z + (i - N.limits.args)) (N.work_own _ few d hd) (by omega) level
      obtain ⟨pc, sp, v, k⟩ := does s.2
      rw [code, reg, ite_eq_right h, ite_eq_right h]
      rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, at_] at looks v
      refine ⟨⟨⟨⟨⟨able, pc⟩, trivial⟩, sp, fun q hq => k q fun e => N.own_theirs (N.work_own _ few d hd) (e ▸ hq)⟩, fun a l => ?_, fun a l => l.elim (none_ a) id⟩, ?_,
        by rw [N.rank_work _ few d hd]; exact Nat.le_refl _, fun q hq => k q (rank_ne few hd hq)⟩
      · have l := looks a (l.elim id False.elim)
        have := a.isLt; have := base.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at l ⊢; omega
      · refine v.trans ((has.put _ (by omega)).trans ?_)
        rw [Num.eval, show N.limits.args + (i - N.limits.args) = i by omega]
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    exact ⟨Chip.calm_nil.peeks, got k hk, by rw [reg, N.rank_work _ few k (by omega)]; omega, fun _ _ => rfl⟩
  | lit v =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd : d < N.limits.room n := by have := hi (by omega); omega
    obtain ⟨q, v, k⟩ := N.num_right (N.work_own _ few d hd) ok.1 s
    exact ⟨q.peeks, v, by rw [reg, N.rank_work _ few d hd]; exact Nat.le_refl _; all_goals nofun, fun q hq => k q (rank_ne few hd hq)⟩
  | two op a b iha ihb =>
    simp only [Num.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨r1, oka⟩, okb⟩ := ok
    obtain ⟨small, okb⟩ := N.second_ok (k := 1 + b.takes N.limits + N.limits.extra op b.sure) (okb.imp_right fun h => ⟨h.1, by omega⟩)
    have hd := hi (by omega)
    have hd' : d < N.limits.room n := by omega
    rw [code]; split
    · next f h =>
      obtain ⟨q, v, k⟩ := one s hd' (iha d room s at_ level lo hi oka has got) (is := f (N.work n d) (N.reg n a d)) (v₀ := (Num.two op a b).eval xs gs)
        fun u va => by rw [Num.eval, ← va]; exact brief_right h small (N.work_own _ few d hd') (reg_rank few le lo hi a oka).1 xs gs u
      exact ⟨q, v, by rw [reg, N.rank_work _ few d hd']; exact Nat.le_refl _; all_goals nofun, k⟩
    obtain ⟨okb, enough⟩ := okb (by assumption)
    obtain ⟨qa, va, ra, ka⟩ := iha d room s at_ level lo hi oka has got
    obtain ⟨qb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (N.run s (N.code z n a d)) (by rw [qa.sp]; exact at_) (by rw [qa.sp]; exact level) (by omega) (by omega) okb (has.keep few qa.mem ka) (got.keep few le lo ka)
    have rkb := rk b (d := d + 1) (by omega) (by omega) okb
    -- The register of `b` isn't the one that the answer goes to.
    have ne : N.reg n b (d + 1) ≠ N.work n d := by
      intro e
      have e := congrArg (N.rank n) e
      rw [N.rank_work _ few d hd'] at e
      rcases rkb with h | h <;> omega
    have rb' := N.reg_takes few le (Nat.le_succ_of_le lo) (by omega) b okb
    let u := N.run (N.run s (N.code z n a d)) (N.code z n b (d + 1))
    obtain ⟨ql, vl, kl⟩ := N.two_right (op := op) (sure := b.sure) (t := d + 1 + b.takes N.limits) few (by omega) (by have := b.takes_le N.limits; omega) (by omega) (reg_rank few le lo hi a oka).1 ra
      (reg_rank few le (by omega) (by omega) b okb).1 rb' ne u (fun h => by rw [vb]; exact Num.sure_right h)
    refine ⟨(qa.append qb).append (by rw [Chip.run_append]; exact ql.peeks), ?_, by rw [reg, N.rank_work _ few d hd']; exact Nat.le_refl _; all_goals nofun, fun q hq => ?_⟩
    · rw [Chip.run_append, Chip.run_append]
      exact vl.trans (by rw [Num.eval, vb, kb _ ra, va])
    · rw [Chip.run_append, Chip.run_append]
      exact (kl q hq).trans ((kb q (by omega)).trans (ka q hq))
  | byte a iha =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := hi (by omega)
    obtain ⟨q, v, k⟩ := one s (by omega) (iha d room s at_ level lo hi ok.2 has got) (is := N.low (N.work n d) (N.reg n a d)) (v₀ := (Num.byte a).eval xs gs)
      fun u va => by rw [Num.eval, ← va]; exact N.low_right (N.work_own _ few d (by omega)) u
    exact ⟨q, v, by rw [reg, N.rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, k⟩
  | not a iha =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := hi (by omega)
    obtain ⟨q, v, k⟩ := one s (by omega) (iha d room s at_ level lo hi ok.2 has got) (is := N.not (N.work n d) (N.reg n a d)) (v₀ := (Num.not a).eval xs gs)
      fun u va => by rw [Num.eval, ← va]; exact N.not_right (N.work_own _ few d (by omega)) u
    exact ⟨q, v, by rw [reg, N.rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, k⟩

end Numbers

/-! ## Everything else that a chip has to bring -/

/-- **English:** does the answer fit in the registers? An answer that's only memory has no numbers. With two numbers, both are worked out before one of them goes where it belongs. -/
def answerOk (L : Limits) (n w g : Nat) : List Num → Bool
  | [a] => a.ok L n w g (L.room n - g)
  | [a, .arg 1] => a.ok L n w g (L.room n - g) && 1 < n
  | [a, .lit v] => a.ok L n w g (L.room n - g) && v < L.number
  | [a, b] => g < L.room n && a.ok L n w g (L.room n - g - 1) && b.ok L n w g (L.room n - g - 1)
  | [] => true
  | _ => false

/-- **English:** what happens around a call, on some chip, and that it's right. `sp` is where the stack pointer was before all of it.

- `before n g args`: put away what has to survive the call, for a function with the first `n` numbers of its argument in registers that got `g` things so far. Then work out `args`, and put them where the other
  function looks for them: the first ones in registers, and the others on the stack.
- `behind n g args kept`: put what the other function answered in the next free registers, and get everything back.
- `down`: how far that moves the stack pointer. `over`: how many boxes below that it uses on the way. `hold`: how far down the things go that have to survive. Below those are the numbers that go on the stack, and the other
  function may write over them.
- `Saved n g m sp c`: what has to survive is in memory `m`, the way it was in the registers of `c`. -/
structure Around (N : Numbers) (R : Calls N.toChip) where
  before : Nat → Nat → List Num → List N.Instr
  behind : Nat → Nat → List Num → Nat → List N.Instr
  down   : Nat → Nat → List Num → Nat
  over   : Nat → Nat → List Num → Nat
  hold   : Nat → Nat → Nat
  Saved  : Nat → Nat → Mem 64 → Word → N.Core → Prop
  level_is : ∀ {v}, R.level v → N.level v
  down_even : ∀ {n g args}, n ≤ N.limits.args → g < N.limits.room n → args.length ≤ mostArgs → (down n g args + R.slip) % 16 = 0
  down_hold : ∀ {n g args}, n ≤ N.limits.args → g < N.limits.room n → args.length ≤ mostArgs → hold n g + 8 * (args.length - N.limits.args) ≤ down n g args
  down_small : ∀ {n g args}, n ≤ N.limits.args → g < N.limits.room n → args.length ≤ mostArgs → down n g args + over n g args ≤ 4096
  saved_same : ∀ {n g m m' sp c}, n ≤ N.limits.args → g < N.limits.room n → Saved n g m sp c →
    (∀ a, 0 < depth sp a → depth sp a ≤ hold n g → m' a = m a) → Saved n g m' sp c
  before_right : ∀ {n w : Nat} {xs : List Word} {gs : List (Got 64)} {g : Nat} {args : List Num} {s : N.Core × Mem 64}, n ≤ N.limits.args → w ≤ 256 → g < N.limits.room n →
    args.length ≤ mostArgs → args.all (·.ok N.limits n w g (N.limits.room n - g - 1)) = true → N.Has n w (N.sp s.1) xs s → N.HasGot n gs g s.1 → R.level (N.sp s.1) →
    let t := N.run s (before n g args)
    N.Goes s (before n g args) ∧ (∀ i (h : i < args.length), i < N.limits.args → N.r t.1 (N.param i) = args[i].eval xs gs) ∧
      N.sp t.1 = N.sp s.1 - BitVec.ofNat 64 (down n g args) ∧ (∀ q ∈ N.theirs, N.r t.1 q = N.r s.1 q) ∧
      (∀ a, N.Stores s (before n g args) a → 0 < depth (N.sp s.1) a ∧ depth (N.sp s.1) a ≤ down n g args + over n g args) ∧
      (∀ a, N.Looks s (before n g args) a → (0 < depth (N.sp s.1) a ∧ depth (N.sp s.1) a ≤ down n g args + over n g args) ∨ row (N.sp s.1) (8 * w) a) ∧
      Saved n g t.2 (N.sp s.1) s.1 ∧ Stacked t.2 (N.sp t.1) ((args.drop N.limits.args).map (·.eval xs gs))
  behind_right : ∀ {n g : Nat} {args : List Num} {kept : Nat} {s : N.Core × Mem 64} {sp : Word} {c : N.Core}, n ≤ N.limits.args → g < N.limits.room n →
    args.length ≤ mostArgs → kept ≤ 2 → g + kept ≤ N.limits.room n → N.sp s.1 = sp - BitVec.ofNat 64 (down n g args) → R.level sp → Saved n g s.2 sp c →
    let t := N.run s (behind n g args kept)
    N.Goes s (behind n g args kept) ∧ (∀ a, ¬ N.Stores s (behind n g args kept) a) ∧
      (∀ a, N.Looks s (behind n g args kept) a → 0 < depth sp a ∧ depth sp a ≤ down n g args) ∧ N.sp t.1 = sp ∧
      (∀ i < n, N.r t.1 (N.param i) = N.r c (N.param i)) ∧ (∀ k < g, N.r t.1 (N.work n k) = N.r c (N.work n k)) ∧
      (1 ≤ kept → N.r t.1 (N.work n g) = N.r s.1 (R.result 0)) ∧ (2 ≤ kept → N.r t.1 (N.work n (g + 1)) = N.r s.1 (R.result 1)) ∧
      (∀ q ∈ R.link, N.r t.1 q = N.r c q) ∧ ∀ q ∈ N.theirs, q ∉ R.link → N.r t.1 q = N.r s.1 q

/-- **English:** all that the compiler needs of a chip.

- `compare a b`: compare two registers. `Compared c v w` says that the last two numbers compared were `v` and `w`.
- `compareWith a v`: compare a register with the number `v`, if that fits in an instruction.
- `skip same k`: go on `k` bytes after this instruction, unless the two numbers were the same, or unless the first one was below the second one.
- `jump to at_`: this is at byte `at_` of the code, and it goes on at byte `to`.
- `call to at_`: the same, and it says where to go back to: right after it.
- `ret`: go back there.
- `reach`: all code has to be shorter than this, so that every jump can get where it has to go.
- `answerCode`: work out the numbers of an answer, and put them where they belong. -/
structure Pieces extends Numbers where
  calls      : Calls toChip
  around     : Around toNumbers calls
  Compared   : Core → Word → Word → Prop
  compare    : Reg → Reg → Instr
  compareWith : Reg → Nat → Option Instr
  skip       : Bool → Nat → Instr
  skipLength : Nat
  jump       : Nat → Nat → Instr
  call       : Nat → Nat → Instr
  callLength : Nat
  ret        : Instr
  reach      : Nat
  answerCode : Nat → Nat → List Num → List Instr
  args_is    : calls.args = limits.args
  above_is   : calls.slip = 8 * limits.above
  above_le   : limits.above ≤ 2
  stay_le    : limits.stay ≤ limits.args
  stay_room  : ∀ n, 0 < limits.room n
  args_le    : limits.args ≤ 16
  argument_is : ∀ i < limits.args, calls.argument i = param i
  result_own : ∀ i, Own (calls.result i)
  few_link   : ∀ q, Own q → q ∉ calls.link
  reach_le   : reach ≤ 2 ^ 31
  compare_right : ∀ a b, toChip.Quiet (compare a b) ∧ ∀ c m, Compared (exec c m (compare a b)).1 (r c a) (r c b) ∧ ∀ q, r (exec c m (compare a b)).1 q = r c q
  compares_right : ∀ {a v}, limits.compares v = true → (compareWith a v).isSome = true
  compareWith_right : ∀ {a v i}, compareWith a v = some i → v < limits.number → Own a →
    toChip.Quiet i ∧ ∀ c m, Compared (exec c m i).1 (r c a) (BitVec.ofNat 64 v) ∧ ∀ q, r (exec c m i).1 q = r c q
  skip_length : ∀ same k, (bytes (skip same k)).length = skipLength
  skip_right : ∀ {same k c v w}, k < reach → even ∣ k → Compared c v w → able c (skip same k) ∧ (∀ a, ¬ loads c (skip same k) a ∧ ¬ stores c (skip same k) a) ∧
    ∀ m, (exec c m (skip same k)).2 = m ∧ sp (exec c m (skip same k)).1 = sp c ∧ (∀ q, r (exec c m (skip same k)).1 q = r c q) ∧
      ((if same then v = w else v.toNat < w.toNat) → pc (exec c m (skip same k)).1 = pc c + BitVec.ofNat 64 skipLength) ∧
      (¬ (if same then v = w else v.toNat < w.toNat) → pc (exec c m (skip same k)).1 = pc c + BitVec.ofNat 64 (skipLength + k))
  jump_right : ∀ {to at_ place c}, to < reach → at_ + (bytes (jump to at_)).length < reach → even ∣ to → even ∣ at_ → pc c = place + BitVec.ofNat 64 at_ →
    able c (jump to at_) ∧ (∀ a, ¬ loads c (jump to at_) a ∧ ¬ stores c (jump to at_) a) ∧
    ∀ m, (exec c m (jump to at_)).2 = m ∧ sp (exec c m (jump to at_)).1 = sp c ∧ (∀ q, r (exec c m (jump to at_)).1 q = r c q) ∧
      pc (exec c m (jump to at_)).1 = place + BitVec.ofNat 64 to
  /-- Only the way from one to the other counts, and not where they are. -/
  jump_moved : ∀ a to at_, jump (a + to) (a + at_) = jump to at_
  call_moved : ∀ a to at_, call (a + to) (a + at_) = call to at_
  call_length : ∀ to at_, (bytes (call to at_)).length = callLength
  call_right : ∀ {to at_ place c}, to < reach → at_ + callLength < reach → even ∣ to → even ∣ at_ → pc c = place + BitVec.ofNat 64 at_ →
    able c (call to at_) ∧ (∀ a, ¬ loads c (call to at_) a) ∧ (∀ a, stores c (call to at_) a → row (sp c - BitVec.ofNat 64 calls.slip) calls.slip a) ∧
    ∀ m, sp (exec c m (call to at_)).1 = sp c - BitVec.ofNat 64 calls.slip ∧ (∀ q, Own q ∨ q ∈ theirs → q ∉ calls.link → r (exec c m (call to at_)).1 q = r c q) ∧
      pc (exec c m (call to at_)).1 = place + BitVec.ofNat 64 to ∧
      calls.Back (exec c m (call to at_)).1 (exec c m (call to at_)).2 (place + BitVec.ofNat 64 (at_ + callLength))
  ret_right : ∀ {c m back}, calls.Back c m back → able c ret ∧ (∀ a, loads c ret a → row (sp c) calls.slip a) ∧ (∀ a, ¬ stores c ret a) ∧
    pc (exec c m ret).1 = back ∧ (exec c m ret).2 = m ∧ sp (exec c m ret).1 = sp c + BitVec.ofNat 64 calls.slip ∧ ∀ q, Own q ∨ q ∈ theirs → r (exec c m ret).1 q = r c q
  answer_right : ∀ {n w : Nat} {xs : List Word} {gs : List (Got 64)} {g : Nat} {answer : List Num} {s : Core × Mem 64}, n ≤ limits.args → w ≤ 256 → level (sp s.1) → g ≤ limits.room n →
    answerOk limits n w g answer = true → toNumbers.Has n w (sp s.1) xs s → toNumbers.HasGot n gs g s.1 →
    toChip.Peeks (row (sp s.1) (8 * w)) s (answerCode n g answer) ∧ ∀ i (h : i < answer.length), r (toChip.run s (answerCode n g answer)).1 (calls.result i) = answer[i].eval xs gs

/-! ## The code -/

/-- A function where it stands: how many numbers its argument has and what it keeps on the stack, what it does, and the other functions that it calls. `bytes` is all the code, the function's own part is at byte `at_`,
and `begins` says where the others are. So two functions that call the same one can share it, and two functions can call each other. -/
structure Whole where
  fns    : List Fn := []
  frame  : Frame
  tree   : Tree
  begins : Nat → Nat := fun _ => 0
  at_    : Nat := 0
  bytes  : List Byte := []
  deriving Inhabited

/-- Where function `f` starts, if this one starts at byte `at_`. -/
def startOf (at_ : Nat) (begins : Nat → Nat) : Option Nat → Nat
  | none => at_
  | some f => begins f
abbrev Whole.start (p : Whole) : Option Nat → Nat := startOf p.at_ p.begins
/-- The code, and where the function starts in it. -/
abbrev Whole.entry (p : Whole) : Entry := ⟨p.bytes, p.at_⟩

/-- The two numbers of a question, and which question it is. -/
def Cond.first : Cond → Num | .same a _ | .below a _ => a
def Cond.second : Cond → Num | .same _ b | .below _ b => b
def Cond.isSame : Cond → Bool | .same .. => true | .below .. => false
/-- A question about one number and one that's written in the code: those two. To ask if two numbers are equal, it doesn't matter which one comes first. -/
def Cond.lit? : Cond → Option (Num × Nat)
  | .same a (.lit v) | .below a (.lit v) | .same (.lit v) a => some (a, v)
  | _ => none

theorem Cond.lit_is : {q : Cond} → {a : Num} → {v : Nat} → q.lit? = some (a, v) → (q.first = a ∧ q.second = .lit v) ∨ (q.first = .lit v ∧ q.second = a ∧ q.isSame = true)
  | .same x y, a, v, h => by unfold lit? at h; split at h <;> cases h <;> rename_i e <;> cases e <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl, rfl⟩
  | .below x y, a, v, h => by unfold lit? at h; split at h <;> cases h <;> rename_i e <;> cases e <;> exact .inl ⟨rfl, rfl⟩

/-- Both numbers go in registers, one after the other, or one of them goes inside of the instruction. -/
def condOk (L : Limits) (n w g : Nat) (q : Cond) : Bool :=
  q.lit?.any (fun (a, v) => L.compares v && v < L.number && a.ok L n w g (L.room n - g)) || (q.first.ok L n w g (L.room n - g) && q.second.ok L n w g (L.room n - g - 1))

theorem condOk_is {L : Limits} {n w g : Nat} {q : Cond} (h : condOk L n w g q = true) :
    (∃ a v, q.lit? = some (a, v) ∧ L.compares v = true ∧ v < L.number ∧ a.ok L n w g (L.room n - g) = true) ∨
      (q.first.ok L n w g (L.room n - g) = true ∧ q.second.ok L n w g (L.room n - g - 1) = true) := by
  simp only [condOk, Bool.or_eq_true, Bool.and_eq_true] at h
  refine h.imp_left fun h => ?_
  match e : q.lit?, h with
  | some (a, v), h =>
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, v, rfl, h.1.1, h.1.2, h.2⟩

/-- Each of the two numbers can be worked out by itself. -/
theorem condOk_each {L : Limits} {n w g : Nat} {q : Cond} (h : condOk L n w g q = true) : (∃ r, q.first.ok L n w g r = true) ∧ ∃ r, q.second.ok L n w g r = true := by
  rcases condOk_is h with ⟨a, v, e, _, small, ok⟩ | h
  · have lit : (Num.lit v).ok L n w g 1 = true := by simp [Num.ok, small]
    rcases Cond.lit_is e with ⟨h, h'⟩ | ⟨h, h', _⟩ <;> rw [h, h']
    · exact ⟨⟨_, ok⟩, _, lit⟩
    · exact ⟨⟨_, lit⟩, _, ok⟩
  · exact ⟨⟨_, h.1⟩, _, h.2⟩

def movesOk (L : Limits) (n w got : Nat) : Nat → List (Num × Nat) → Bool
  | _, [] => true
  | g, (.got k, _) :: more => k < got && movesOk L n w got g more
  | g, (a, _) :: more => g < L.room n && a.ok L n w got (L.room n - g) && movesOk L n w got (g + 1) more

/-- The numbers that are different the next time around, each with its place. -/
def changed (args : List Num) : List (Num × Nat) := args.zipIdx.filter fun (a, i) => a ≠ .arg i

/-- In a function with a frame, each number for the next time around is in its place already, or somewhere in the function's own part of the stack, where it stays until all of them have found their place. -/
def leaveOk (L : Limits) (F : Frame) (args : List Num) : Bool :=
  args.zipIdx.all fun (a, i) => a = F.argAt L i || match a with | .arg j => L.args ≤ j && j < L.args + F.size L | _ => false

/-- Can the things in `keep` go to the front, one after the other? Each one is in `l`, and not further to the front than where it goes. -/
def packOk (l keep : List Nat) : Bool := keep.zipIdx.all fun (k, j) => j ≤ l.idxOf k && l.idxOf k < l.length

/-- Does it all fit in the registers, and on the function's own part of the stack? `f` is how many other functions there are to call. The function got `g` things so far, and `l` says which ones are where. -/
def treeOk (L : Limits) (f : Nat) (F : Frame) : Nat → Live → Tree → Bool
  | g, l, .step (.forget keep) rest => packOk l.regs keep && treeOk L f F g { l with regs := keep } rest
  | g, l, .step (.save k at_) rest => l.regs.idxOf k < l.regs.length && at_ < l.put.length && treeOk L f F g { l with put := l.put.set at_ (some k) } rest
  | g, l, .step s rest => (s.at_ L F l).ok L f (F.regs L) (F.words L) l.regs.length && treeOk L f F (s.after g) (s.live l g) rest
  | g, l, .choose c yes no => condOk L (F.regs L) (F.words L) l.regs.length (c.at_ L F l) && treeOk L f F g l yes && treeOk L f F g l no
  | _, l, .done answer => answerOk L (F.regs L) (F.words L) l.regs.length (answer.map (·.at_ L F l))
  | _, l, .again args => args.length = F.count && match F.slots with
    | none => movesOk L (F.regs L) (F.words L) l.regs.length l.regs.length (changed (args.map (·.at_ L F l)))
    | some _ => leaveOk L F (args.map (·.at_ L F l))

namespace Pieces
variable (P : Pieces)

/-- The code for a step that starts at byte `off` of the whole code. `start f` is the byte where function `f` starts, and `start none` is where this one does. The numbers in the step say already where each thing is. -/
def stepCode (start : Option Nat → Nat) (n off g : Nat) : Step → List P.Instr
  | .load p => P.code 0 n p.base g ++ [P.load (P.work n g) (P.reg n p.base g) (p.offset.getD 0)]
  | .store p v => P.code 0 n v g ++ P.code 0 n p.base (g + 1) ++ [P.store (P.reg n p.base (g + 1)) (p.offset.getD 0) (P.reg n v g)]
  | .loadWord p => P.code 0 n p.base g ++ [P.loadWord (P.work n g) (P.reg n p.base g) (p.offset.getD 0)]
  | .storeWord p v => P.code 0 n v g ++ P.code 0 n p.base (g + 1) ++ [P.storeWord (P.reg n p.base (g + 1)) (p.offset.getD 0) (P.reg n v g)]
  | .note v => P.code 0 n v g ++ P.move (P.work n g) (P.reg n v g)
  | .forget _ | .save .. => []
  | .call f args kept _ => P.around.before n g args ++ [P.call (start f) (off + (P.assemble (P.around.before n g args)).length)] ++ P.around.behind n g args kept

/-- A question about one number and one that goes inside of the instruction: the first one, and the instruction. -/
def condWith (n g : Nat) (q : Cond) : Option (Num × P.Instr) := q.lit?.bind fun (a, v) => (P.compareWith (P.reg n a g) v).map (a, ·)

/-- Work out both numbers of a question, and compare them. -/
def condCode (n g : Nat) (q : Cond) : List P.Instr :=
  match P.condWith n g q with
  | some (a, i) => P.code 0 n a g ++ [i]
  | none => P.code 0 n (Cond.first q) g ++ P.code 0 n (Cond.second q) (g + 1) ++ [P.compare (P.reg n (Cond.first q) g) (P.reg n (Cond.second q) (g + 1))]

/-- Work out all the new numbers first, and then put each one in its place. One that's in the code already, or in a register that isn't one of those places, can go there right away, when nobody needs what was there any more. -/
def moves (n : Nat) : Nat → List (Num × Nat) → List P.Instr
  | _, [] => []
  | g, (.lit v, i) :: more => moves n (g + 1) more ++ P.num (P.param i) v
  | g, (.got k, i) :: more => moves n g more ++ P.move (P.param i) (P.work n k)
  | g, (a, i) :: more => P.code 0 n a g ++ P.move (P.work n g) (P.reg n a g) ++ moves n (g + 1) more ++ P.move (P.param i) (P.work n g)

/-- Move the things in `keep` to the front, one after the other, from register `j` on. -/
def pack (n : Nat) (l : List Nat) : Nat → List Nat → List P.Instr
  | _, [] => []
  | j, k :: keep => (if l.idxOf k = j then [] else P.move (P.work n j) (P.work n (l.idxOf k))) ++ pack n l (j + 1) keep

/-! ### The function's own part of the stack -/

/-- Take that much of the stack, or give it back. -/
def lower (F : Frame) : List P.Instr := if F.size P.limits = 0 then [] else [P.down (F.size P.limits)]
def raise (F : Frame) : List P.Instr := if F.size P.limits = 0 then [] else [P.up (F.size P.limits)]

/-- Put some numbers of the argument on the stack: number `n + j` goes to place `j`, for each of these. -/
def settle (n : Nat) (js : List Nat) : List P.Instr := js.map fun j => P.storeSp j (P.param (n + j))

/-- What a function does first: it takes its part of the stack, and puts the numbers of the argument there that don't stay in registers. -/
def enter (F : Frame) : List P.Instr := P.lower F ++ P.settle (F.regs P.limits) (List.range (F.homes P.limits))

/-- Carry numbers from one place on the stack to another. -/
def carry (n : Nat) (ps : List (Nat × Nat)) : List P.Instr := ps.flatMap fun (j, i) => [P.loadSp (P.work n 0) j, P.storeSp i (P.work n 0)]
/-- Fetch numbers from the stack, each into the register that belongs to that number of the argument. -/
def fetch (ps : List (Nat × Nat)) : List P.Instr := ps.map fun (j, i) => P.loadSp (P.param i) j

end Pieces

/-- The place on the stack that a number is in. -/
def placeOf (L : Limits) : Num → Nat
  | .arg j => j - L.args
  | _ => 0
/-- Which numbers for the next time around go to the stack, and where from and where to. -/
def Frame.behind (L : Limits) (F : Frame) (args : List Num) : List (Nat × Nat) := (args.zipIdx.filter fun (a, i) => L.args ≤ i && a ≠ F.argAt L i).map fun (a, i) => (placeOf L a, F.home L i)
/-- And which ones go to registers. -/
def Frame.front (L : Limits) (args : List Num) : List (Nat × Nat) := (args.zipIdx.filter fun (a, i) => i < L.args && a ≠ .arg i).map fun (a, i) => (placeOf L a, i)

namespace Pieces
variable (P : Pieces)

/-- Put all the numbers for the next time around where a caller would put them, and give the function's part of the stack back. Then it can start all over. Without a frame there's only the registers. -/
def startOver (F : Frame) (l : Live) (args : List Num) : List P.Instr :=
  let args := args.map (·.at_ P.limits F l)
  match F.slots with
  | none => P.moves (F.regs P.limits) l.regs.length (changed args)
  | some _ => P.carry (F.regs P.limits) (F.behind P.limits args) ++ P.fetch (Frame.front P.limits args) ++ P.raise F

/-- The code for a whole tree. After a question comes the code for yes, and then the code for no. -/
def treeCode (start : Option Nat → Nat) (F : Frame) : Nat → Nat → Live → Tree → List P.Instr
  | off, g, l, .step (.forget keep) rest =>
    P.pack (F.regs P.limits) l.regs 0 keep ++ treeCode start F (off + (P.assemble (P.pack (F.regs P.limits) l.regs 0 keep)).length) g { l with regs := keep } rest
  | off, g, l, .step (.save k at_) rest =>
    let put := P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))
    [put] ++ treeCode start F (off + (P.assemble [put]).length) g { l with put := l.put.set at_ (some k) } rest
  | off, g, l, .step s rest =>
    P.stepCode start (F.regs P.limits) off l.regs.length (s.at_ P.limits F l) ++
      treeCode start F (off + (P.assemble (P.stepCode start (F.regs P.limits) off l.regs.length (s.at_ P.limits F l))).length) (s.after g) (s.live l g) rest
  | off, g, l, .choose c yes no =>
    let here := off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (c.at_ P.limits F l))).length + P.skipLength
    let first := treeCode start F here g l yes
    P.condCode (F.regs P.limits) l.regs.length (c.at_ P.limits F l) ++ [P.skip c.isSame (P.assemble first).length] ++ first ++ treeCode start F (here + (P.assemble first).length) g l no
  | _, _, l, .done answer => P.answerCode (F.regs P.limits) l.regs.length (answer.map (·.at_ P.limits F l)) ++ (P.raise F ++ [P.ret])
  | off, _, l, .again args => P.startOver F l args ++ [P.jump (start none) (off + (P.assemble (P.startOver F l args)).length)]

/-- Does every number fit where it goes? -/
def ok (p : Whole) : Bool := p.frame.ok P.limits && treeOk P.limits p.fns.length p.frame 0 p.frame.start p.tree

/-- The function's own code. -/
def own (p : Whole) (start : Option Nat → Nat) : List P.Instr := P.enter p.frame ++ P.treeCode start p.frame (p.at_ + (P.assemble (P.enter p.frame)).length) 0 p.frame.start p.tree

/-- **English:** in this code, the function `f` starts at byte `begin`. Where the function's own code starts is somewhere before that, or right there. -/
def There (whole : List Byte) (f : Fn) (begin : Nat) : Prop :=
  f.code.at_ ≤ begin ∧ Sits whole f.code.bytes (begin - f.code.at_) ∧ P.even ∣ begin - f.code.at_ ∧ P.even ∣ begin ∧ begin < P.reach

/-- **English:** the function's own part is in the code, at byte `at_`, every function that it calls is there too, and it's all in reach of a call or a jump. -/
structure Placed (p : Whole) : Prop where
  own   : Sits p.bytes (P.assemble (P.own p p.start)) p.at_
  even_ : P.even ∣ p.at_
  there : ∀ f (h : f < p.fns.length), P.There p.bytes p.fns[f] (p.begins f) ∧ (p.fns[f].far = true → p.at_ + (P.assemble (P.own p p.start)).length ≤ p.begins f - p.fns[f].code.at_)
  short : p.bytes.length < P.reach

/-- How much of the stack the function takes for itself, in boxes. -/
def keeps (F : Frame) : Nat := 8 * F.size P.limits

/-- How much of the stack a call needs, with what the function has for itself: what it saves, and then what it uses on the way, or the address to go back to and
what the other function needs. -/
def frame (F : Frame) (g : Nat) (args : List Num) (theirs : Nat) : Nat :=
  P.keeps F + (P.around.down (F.regs P.limits) g args + max (P.around.over (F.regs P.limits) g args) (P.calls.slip + theirs))

/-- **English:** so much of the stack is enough for these steps. -/
def Enough (F : Frame) (gs : List (Got 64)) (stack : Nat) : Nat → Live → List Step → Prop
  | _, _, [] => P.keeps F ≤ stack
  | g, l, .call f args kept info :: ss =>
    P.frame F l.regs.length (args.map (·.at_ P.limits F l)) (gs[info]?.getD default).stack ≤ stack ∧ Enough F gs stack (Step.after g (.call f args kept info)) (Step.live l g (.call f args kept info)) ss
  | g, l, s :: ss => Enough F gs stack (s.after g) (s.live l g) ss

variable {P}

theorem Enough.call {F : Frame} {gs : List (Got 64)} {stack g : Nat} {l : Live} {f : Option Nat} {args : List Num} {kept info : Nat} {ss : List Step}
    (h : P.frame F l.regs.length (args.map (·.at_ P.limits F l)) (gs[info]?.getD default).stack ≤ stack)
    (rest : P.Enough F gs stack (Step.after g (.call f args kept info)) (Step.live l g (.call f args kept info)) ss) :
    P.Enough F gs stack g l (.call f args kept info :: ss) := ⟨h, rest⟩

/-- A function that calls itself needs `f` boxes for each time that it's in the middle of a call, and `b` for the last time. `m` says how often that is at most. -/
theorem frame_deeper {n : Frame} {g : Nat} {args : List Num} {f b m m' : Nat} (h : m' < m) (hf : P.frame n g args 0 ≤ f) : P.frame n g args (f * m' + b) ≤ f * m + b := by
  have := Nat.mul_le_mul_left f h
  rw [Nat.mul_succ] at this
  unfold frame at *; omega
theorem frame_more {n : Frame} {g : Nat} {args : List Num} {c theirs : Nat} (h : P.frame n g args 0 ≤ c) : P.frame n g args theirs ≤ c + theirs := by
  unfold frame at *; omega
theorem frame_theirs {n : Frame} {g : Nat} {args : List Num} {theirs stack : Nat} (h : P.frame n g args theirs ≤ stack) (small : stack < 2 ^ 31) : theirs < 2 ^ 31 := by
  unfold frame at h; omega

/-! ## What holds between two steps -/

/-- **English:** what a function finds in its registers and on its stack: the first `regs` numbers of `nums` in registers, and the ones from `limits.args` on in `words` places on the stack, from the stack pointer on. The function took
`own` eights of the stack for itself. -/
structure Sees where
  regs  : Nat
  words : Nat
  own   : Nat
  nums  : List Word

variable (K : Speaks P.toChip P.calls T) {α : Type} [Passed α] (x : α) (whole : List Byte) (place : Word) (n : Nat) (s₀ : T.chip.S)

/-- What the function may write to: what came with the argument, its part of the stack, and the numbers of the argument that came on the stack. -/
abbrev Mine : Word → Prop := fun a => (Passed.memory x).Has a ∨ T.Free x s₀.1 n a
/-- What it may only look at. -/
abbrev Loan : Word → Prop := fun a => row place whole.length a ∨ Passed.Lends x a ∨ T.slip s₀.1 a

/-- What never changes about that while the function runs: there aren't too many of each, and the boxes on the stack that it looks at belong to it or are lent, and no part of the argument's memory is there. -/
structure Sees.Fine (V : Sees) : Prop where
  few   : V.regs ≤ P.limits.args
  near  : V.words ≤ 256
  pairs : V.own % 2 = 0
  fits  : 8 * V.own ≤ n
  apart : ∀ a, row (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own)) (8 * V.words) a → ¬ (Passed.memory x).Has a
  looks : ∀ a, row (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own)) (8 * V.words) a → may (Mine x n s₀) (Loan x whole place s₀) a

/-- **English:** the function is at byte `off` of its code, and got `g` things so far. The stack pointer is where the function put it at the start, the caller's registers are as they were then, and so is all the memory that
isn't its own. `M` is what memory should be. Only on its own part of the stack it may be something else. -/
structure Between (V : Sees) (gs : List (Got 64)) (g off : Nat) (c : T.chip.Core) (m M : Mem 64) : Prop where
  loaded : Loaded P.toChip whole place (K.get c) m
  text   : Loaded P.toChip T.text T.base (K.get c) m
  at_    : P.even ∣ off
  pc     : P.pc (K.get c) = place + BitVec.ofNat 64 off
  sp     : P.sp (K.get c) = P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own)
  kept   : ∀ q, q ∈ K.keeps ∨ q ∈ P.calls.link → P.r (K.get c) q = P.r (K.get s₀.1) q
  ready  : K.ready c
  has    : P.Has V.regs V.words (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own)) V.nums (K.get c, m)
  got    : P.HasGot V.regs gs g (K.get c)
  off_   : ∀ a, ¬ T.Free x s₀.1 n a → m a = M a
  rest   : ∀ a, ¬ Mine x n s₀ a → m a = s₀.2 a

variable {K x whole place n s₀}

theorem mine_theirs {q : P.Reg} (h : q ∈ K.keeps ∨ q ∈ P.calls.link) : q ∈ P.theirs := h.elim (K.keeps_theirs q) (P.calls.link_theirs q)

/-- The stack pointer is still at a place that the chip allows. -/
theorem Sees.Fine.even {V : Sees} (v : V.Fine K x whole place n s₀) (even : K.even (P.sp (K.get s₀.1))) : K.even (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own)) := by
  have := K.even_sub (V.own / 2) even
  have p := v.pairs
  rwa [show 16 * (V.own / 2) = 8 * V.own by omega] at this

/-- Some instructions that go on, one after the other. They may put things on the function's own part of the stack too. -/
theorem Between.go {V W : Sees} {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) {is : List P.Instr} (goes : P.Goes (K.get c, m) is)
    (sp : P.sp (P.run (K.get c, m) is).1 = P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * W.own)) (kept : ∀ q ∈ P.theirs, P.r (P.run (K.get c, m) is).1 q = P.r (K.get c) q)
    (sits : Sits whole (P.assemble is) off) (looks : ∀ a, P.Looks (K.get c, m) is a → may (Mine x n s₀) (Loan x whole place s₀) a)
    (stores : ∀ a, P.Stores (K.get c, m) is a → Mine x n s₀ a) {gs' : List (Got 64)} {g' : Nat} {M' : Mem 64}
    (has : P.Has W.regs W.words (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * W.own)) W.nums (P.run (K.get c, m) is)) (got : P.HasGot W.regs gs' g' (P.run (K.get c, m) is).1)
    (mem : ∀ a, ¬ T.Free x s₀.1 n a → (P.run (K.get c, m) is).2 a = M' a) :
    ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ W gs' g' (off + (P.assemble is).length) c' m' M' ∧ (K.get c', m') = P.run (K.get c, m) is := by
  obtain ⟨path, loaded⟩ := go_on K room.own goes sits b.at_ b.loaded b.pc looks stores
  have e : K.get (K.set c (P.run (K.get c, m) is).1) = (P.run (K.get c, m) is).1 := K.get_set ..
  have both : (K.get (K.set c (P.run (K.get c, m) is).1), (P.run (K.get c, m) is).2) = P.run (K.get c, m) is := Prod.ext e rfl
  refine ⟨_, _, path, ⟨?_, b.text.along K room.text path fun a h => Chip.run_other fun h' => h (stores a h'), Nat.dvd_add b.at_ (Chip.assemble_even _), ?_, ?_, fun q hq => ?_,
    K.ready_set _ b.ready, ?_, ?_, mem, fun a h => ?_⟩, both⟩
  · rw [e]; exact loaded
  · rw [e, Chip.run_pc goes, b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [e]; exact sp
  · rw [e]; exact (kept q (mine_theirs hq)).trans (b.kept q hq)
  · rw [both]; exact has
  · rw [e]; exact got
  · exact (Chip.run_other fun h' => h (stores a h')).trans (b.rest a h)

/-- The same, if nothing changes on the function's own part of the stack. -/
theorem Between.pass {V : Sees} (v : V.Fine K x whole place n s₀) {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) {is : List P.Instr} (passes : P.Passes (K.get c, m) is)
    (sits : Sits whole (P.assemble is) off) (looks : ∀ a, P.Looks (K.get c, m) is a → (Passed.memory x).Has a ∨ Passed.Lends x a ∨ row (P.sp (K.get c)) (8 * V.words) a)
    (stores : ∀ a, P.Stores (K.get c, m) is a → (Passed.memory x).Has a) {g' : Nat} {M' : Mem 64}
    (has : ∀ i < V.regs, P.r (P.run (K.get c, m) is).1 (P.param i) = P.r (K.get c) (P.param i)) (got : P.HasGot V.regs gs g' (P.run (K.get c, m) is).1)
    (mem : ∀ a, ¬ T.Free x s₀.1 n a → (P.run (K.get c, m) is).2 a = M' a) :
    ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ V gs g' (off + (P.assemble is).length) c' m' M' ∧ (K.get c', m') = P.run (K.get c, m) is :=
  b.go room passes.goes (passes.sp.trans b.sp) passes.kept sits
    (fun a h => (looks a h).elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inr (.inr (.inl h))) fun h => v.looks a (by rw [b.sp] at h; exact h))
    (fun a h => .inl (stores a h)) (b.has.same has fun a h => Chip.run_other fun h' => v.apart a h (stores a h')) got mem

/-- A jump, inside the function's own code. `c'` is the core after it. -/
theorem Between.jump {V : Sees} {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) {i : P.Instr} (sits : Sits whole (P.bytes i) off) {off' : Nat} (at_ : P.even ∣ off')
    (able : P.able (K.get c) i) (none_ : ∀ a, ¬ P.loads (K.get c) i a ∧ ¬ P.stores (K.get c) i a)
    (is : (P.exec (K.get c) m i).2 = m ∧ P.sp (P.exec (K.get c) m i).1 = P.sp (K.get c) ∧ ∀ q, P.r (P.exec (K.get c) m i).1 q = P.r (K.get c) q)
    (to : P.pc (P.exec (K.get c) m i).1 = place + BitVec.ofNat 64 off') :
    ∃ c', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ V gs g off' c' m M ∧
      K.get c' = (P.exec (K.get c) m i).1 := by
  obtain ⟨path, loaded⟩ := one_of K room.own sits b.at_ b.loaded b.pc able (fun a h => ((none_ a).1 h).elim) fun a h => ((none_ a).2 h).elim
  obtain ⟨mem, sp, regs⟩ := is
  have e : K.get (K.set c (P.exec (K.get c) m i).1) = (P.exec (K.get c) m i).1 := K.get_set ..
  rw [mem] at path loaded
  refine ⟨_, path, ⟨by rw [e]; exact loaded, b.text.along K room.text path fun _ _ => rfl, at_, by rw [e]; exact to, by rw [e, sp]; exact b.sp, fun q hq => ?_, K.ready_set _ b.ready, ?_, ?_, b.off_, b.rest⟩, e⟩
  · rw [e, regs]; exact b.kept q hq
  · exact b.has.same (fun i _ => by rw [e, regs]) fun _ _ => rfl
  · rw [e]; intro k hk; rw [regs]; exact b.got k hk

/-- **Calling a function**, another one or the same one. All that's used about it is what it promises.

**Math:** if the state is right before the call and the other code Works for its argument, then it's right after the call, one step further on

**English:** a function calls another one in the middle of its own work. Afterwards it has the answer, and everything that it still needs is where it was.

**Goal:** a function of Lean's is hardly ever alone, and most of what it does is calling others. With this, each function gets its proof once, and everybody who calls it goes by the promise.

**If:**
- `v`: what the function has on the stack is where only it may write, or where it may at least look.
- `b`: before the call, everything is as it has to be between two steps.
- `room`, `free`: the code, the stack and the memory that came in don't share a box.
- `even`: the stack pointer is at a place that the chip allows.
- `there`, `begins`, `aligned`, `inside`: the other function's code is in the same piece of code, from `begin` on, and it starts somewhere in there.
- `short`, `small`: the code and the stack are small enough, so every jump gets where it has to go.
- `at_`: the call goes to that place.
- `sits`: the instructions for this step are here.
- `later`: if the promise needs it, the other function's code comes behind this one's.
- `enough`: there's enough stack for the call.
- `lt0`, `le2`, `lt`: there are free registers for the answer, which is one or two numbers.
- `few`: the other function gets at most 128 numbers.
- `ok`: the compiler checked that the numbers for it can be worked out.
- `answers`: the other function keeps its promise.
- `true_`: the caller's account is right about the memory that it hands over.
- `within`: the caller only hands over what it has.

**Proof:** the other function's promise, and nothing else about it. The caller is somewhere in its code, and all is in order: its numbers are where they belong, and there's enough stack left.
- `giveIn, lentIn`, `giveMine, lentMine, backPart, noTwice`: what the other function gets is in memory, and it's the caller's to give.
  Why: the account has a line for this call, and that's what the line says.
- `count`, `near`, `fits`, `even`, `hasx`, `apart`, `looks`: what the function has on the stack is still in its place, and nobody else's memory is there.
  Why: `v` and `b` say that.
- `csp`, `r31`, `down16`, `downHold`, `smallCall`, `enough₁`, `enough₂`, `stackIs`: the call fits on the stack.
  Why: the compiler counted how much this function puts there and how much the other one needs. `omega` compares that with what there is.
- `goes₁, v₁, sp₁, k₁, w₁, l₁, saved₁, stacked₁`: put away what has to survive, and get the argument ready.
  Why: the other function may use the same registers. So the code puts what it still needs on its own part of the stack, and the argument where the other one looks for it: the first numbers in registers,
  and the others on the stack. The chip has the proof that this works.
- `total`, `sits₁, sits`, `sits₂, sits₃`: a call is three pieces of code, one after the other: before it, the call itself, and behind it.
  Why: that's how the compiler writes it.
- `above`, `path₁, loaded₁`, `pc₁`, `over₁`, `at₁`, `mem₁`: so the core runs the first of them, and only the function's own part of the stack changes.
  Why: the code is in memory, and each instruction in it is allowed to do what it does.
- `callLong`, `callPos`, `able₂, l₂, w₂, does₂`, `e₁`, `path₂, loaded₂`, `mem₂`, `mem₂'`, `e₂`: the call instruction jumps there and leaves the address to come back to.
  Why: on x86-64 that address goes on the stack, and on Arm in a register.
- `theirStack`, `theirSlip`, `stackOk`, `slipOk`, `text₂`, `nwords`, `call`: this is a proper call, just as the promise wants it.
  Why: the proof goes through the list. The other function's code is in memory. The argument is in place. The memory that it gets to keep, the memory that it's lent, and its part of the stack don't
  overlap. And there's as much stack as it needs, because the compiler counted that before.
- `path₄`, `ready₄, sp₄, kept₄`, `pc₄`, `result₄`, `loaded₄`: so it comes back with its answer.
  Why: that's the promise. What happens in there doesn't matter to the caller. It's all safe, and it changes only the memory that it got.
- `saved₄`: what was put away is still there.
  Why: it's on the caller's part of the stack. The other function was never given that, so it didn't touch it.
- `goes₅, w₅, l₅, sp₅, p₅, k₅, a₅, a₅', link₅, r₅`, `path₅, loaded₅`, `pc₅`, `m₅`, `e₆`: the code takes it back, and keeps the answer.
  Why: now all registers are as they were, and the answer is in the next free one.
- `all`: the three pieces of the run make one.
  Why: each one begins where the one before it ends.
- `rest₄`, `off'`: memory that isn't the caller's own is as it was.
  Why: the caller only wrote to its own stack, and the other function only to what it got.
- `part 2`: so everything is as it has to be, one step further on.
  Why: that's a list too, and the steps above have each line of it.
- `part 3`, `part 4`: and memory is what the account says: the answer is where the argument was, and the rest is as before.
  Why: the promise says what the answer looks like in memory.

After the call, everything is in order again, one step further. So for the rest of the proof, a call is a step like any other. If a function calls itself, its own promise for something smaller takes
the place of the other function's. -/
theorem Between.call {V : Sees} (v : V.Fine K x whole place n s₀) {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.Free x s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (even : K.even (P.sp (K.get s₀.1)))
    {theirCode : Entry} {begin : Nat} (there : Sits whole theirCode.bytes begin) (begins : P.even ∣ begin) (short : whole.length < P.reach) (small : n < 2 ^ 31)
    {start : Option Nat → Nat} {f : Option Nat} (at_ : start f = begin + theirCode.at_) (aligned : P.even ∣ start f) (inside : start f < P.reach) {far : Prop} {args : List Num} {kept info : Nat}
    (sits : Sits whole (P.assemble (P.stepCode start V.regs off g (.call f args kept info))) off)
    (later : far → off + (P.assemble (P.stepCode start V.regs off g (.call f args kept info))).length < begin)
    (enough : 8 * V.own + (P.around.down V.regs g args + max (P.around.over V.regs g args) (P.calls.slip + (gs[info]?.getD default).stack)) ≤ n)
    (lt0 : g < P.limits.room V.regs) (le2 : kept ≤ 2) (lt : g + kept ≤ P.limits.room V.regs) (few : args.length ≤ mostArgs)
    (ok : args.all (·.ok P.limits V.regs V.words g (P.limits.room V.regs - g - 1)) = true)
    (answers : Answers T theirCode far (args.map (·.eval V.nums gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept)
    (true_ : (Step.act V.nums gs g (.call f args kept info)).Right M)
    (within : (Step.act V.nums gs g (.call f args kept info)).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ V gs (g + kept)
        (off + (P.assemble (P.stepCode start V.regs off g (.call f args kept info))).length) c' m' M' ∧
      (Step.act V.nums gs g (.call f args kept info)).Does M M' := by
  obtain ⟨β, γ, _, _, x', y', promise, words, answer, second, gave, lent, back⟩ := answers
  simp only [Step.act, ← gave, ← lent, ← back] at true_ within ⊢
  generalize (gs[info]?.getD default).stack = theirs_ at *
  obtain ⟨giveIn, lentIn⟩ := true_
  obtain ⟨giveMine, lentMine, backPart, noTwice⟩ := within
  classical
  have count := v.few
  have near := v.near
  have fits := v.fits
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own) := ⟨_, rfl⟩
  have even : K.even sp := hsp ▸ v.even even
  have csp : P.sp (K.get c) = sp := b.sp.trans hsp.symm
  have hasx : P.Has V.regs V.words sp V.nums (K.get c, m) := hsp ▸ b.has
  have apart : ∀ a, row sp (8 * V.words) a → ¬ (Passed.memory x).Has a := hsp ▸ v.apart
  have looks : ∀ a, row sp (8 * V.words) a → may (Mine x n s₀) (Loan x whole place s₀) a := hsp ▸ v.looks
  have r31 := P.reach_le
  -- Put away what has to survive, and get the argument ready.
  obtain ⟨goes₁, v₁, sp₁, k₁, w₁, l₁, saved₁, stacked₁⟩ := P.around.before_right (s := (K.get c, m)) (gs := gs) count near lt0 few ok (by rw [csp]; exact hasx) b.got (by rw [csp]; exact K.even_level even)
  have down16 := P.around.down_even count lt0 few
  have downHold := P.around.down_hold count lt0 few
  have smallCall := P.around.down_small count lt0 few
  obtain ⟨N, hN⟩ : ∃ N, N = V.regs := ⟨_, rfl⟩
  rw [← hN] at count sits later enough lt lt0 ok down16 downHold smallCall goes₁ v₁ sp₁ k₁ w₁ l₁ saved₁ stacked₁ ⊢
  simp only [csp] at sp₁ w₁ l₁ saved₁
  obtain ⟨p, hp⟩ : ∃ p, p = P.around.down N g args := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = P.around.over N g args := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = P.calls.slip := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = 8 * V.own := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = P.around.hold N g := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 8 * (args.length - P.limits.args) := ⟨_, rfl⟩
  rw [← ho] at hsp enough fits
  rw [← hp, ← hz, ← he] at downHold
  rw [← hp, ← hk, ← hu] at enough
  rw [← hp, ← hu] at down16
  rw [← hp] at sp₁
  rw [← hp, ← hk] at w₁ l₁
  have enough₁ : o + (p + k) ≤ n := by omega
  have enough₂ : o + (p + (u + theirs_)) ≤ n := by omega
  let from_ := off + (P.assemble (P.around.before N g args)).length
  have total : P.assemble (P.stepCode start N off g (.call f args kept info)) = P.assemble (P.around.before N g args) ++
      (P.bytes (P.call (start f) from_) ++ P.assemble (P.around.behind N g args kept)) := by
    simp only [stepCode, Chip.assemble_append, List.append_assoc]; simp [Chip.assemble, from_]
  rw [total] at sits later ⊢
  obtain ⟨sits₁, sits⟩ := sits.split
  obtain ⟨sits₂, sits₃⟩ := sits.split
  -- What's below the stack pointer is free, and what the function looks at isn't there.
  have stackIs (a : Word) (h : 0 < depth sp a) (h' : depth sp a ≤ n - o) : T.Free x s₀.1 n a := by
    refine .inl ?_
    rw [K.stack, row_depth (Nat.le_refl _) (by omega)]
    have := (P.sp (K.get s₀.1)).isLt; have := a.isLt
    simp only [hsp, depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at h h' ⊢; omega
  have above (a : Word) (h : row sp (8 * V.words) a) : depth sp a = 0 ∨ 2 ^ 64 - 2048 ≤ depth sp a := by
    have := sp.isLt; have := a.isLt
    simp only [row, depth, BitVec.toNat_sub] at h ⊢; omega
  obtain ⟨path₁, loaded₁⟩ := go_on K room.own goes₁ sits₁ b.at_ b.loaded b.pc (fun a h => (l₁ a h).elim (fun h => .inl (.inr (stackIs a h.1 (by omega)))) (looks a))
    fun a h => .inr (stackIs a (w₁ a h).1 (by have := w₁ a h; omega))
  have pc₁ := Chip.run_pc goes₁
  rw [show P.pc (K.get c, m).1 = _ from b.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₁
  have over₁ (a : Word) (h : row sp (8 * V.words) a) : (P.run (K.get c, m) (P.around.before N g args)).2 a = m a :=
    Chip.run_other fun h' => by have := w₁ a h'; have := above a h; omega
  have at₁ : P.even ∣ from_ := Nat.dvd_add b.at_ (Chip.assemble_even _)
  have mem₁ (a : Word) (h : ¬ T.Free x s₀.1 n a) : (P.run (K.get c, m) (P.around.before N g args)).2 a = m a :=
    Chip.run_other fun h' => h (stackIs a (w₁ a h').1 (by have := w₁ a h'; omega))
  generalize P.run (K.get c, m) (P.around.before N g args) = s₁ at *
  -- The call itself.
  have callLong := sits₂.long
  rw [P.call_length] at callLong sits₃
  have callPos : 0 < P.callLength := by have := P.bytes_pos (P.call (start f) from_); rwa [P.call_length] at this
  obtain ⟨able₂, l₂, w₂, does₂⟩ := P.call_right (c := s₁.1) (place := place) (to := start f) (at_ := from_) inside (by omega) aligned at₁ pc₁
  obtain ⟨sp₂, r₂, pc₂, back₂⟩ := does₂ s₁.2
  rw [← hu] at sp₂ w₂
  rw [sp₁, sub_sub] at sp₂
  let c₁ := K.set c s₁.1
  have e₁ : K.get c₁ = s₁.1 := K.get_set ..
  obtain ⟨path₂, loaded₂⟩ := one_of K room.own (c := c₁) (m := s₁.2) (i := P.call (start f) from_) sits₂ at₁ (by rw [e₁]; exact loaded₁) (by rw [e₁]; exact pc₁)
    (by rw [e₁]; exact able₂) (fun a h => by rw [e₁] at h; exact (l₂ a h).elim) (fun a h => .inr (by
      rw [e₁] at h; have h := w₂ a h
      rw [sp₁, sub_sub, row_depth (by omega) (by omega)] at h; exact stackIs a (by omega) (by omega)))
  rw [e₁, K.set_set] at path₂
  rw [e₁] at loaded₂
  have mem₂ (a : Word) (h : ¬ (p < depth sp a ∧ depth sp a ≤ n - o)) : (P.exec s₁.1 s₁.2 (P.call (start f) from_)).2 a = s₁.2 a := by
    refine P.exec_other fun h' => h ?_
    have h' := w₂ a h'
    rw [sp₁, sub_sub, row_depth (by omega) (by omega)] at h'; omega
  let next := place + BitVec.ofNat 64 (from_ + P.callLength)
  generalize P.exec s₁.1 s₁.2 (P.call (start f) from_) = s₂ at *
  obtain ⟨k₂, m₂⟩ := s₂
  dsimp only at sp₂ r₂ pc₂ back₂ path₂ loaded₂ mem₂
  have mem₂' (a : Word) (h : ¬ T.Free x s₀.1 n a) : m₂ a = M a :=
    (mem₂ a fun h' => h (stackIs a (by omega) h'.2)).trans ((mem₁ a h).trans (b.off_ a h))
  let c₂ := K.set c k₂
  have e₂ : K.get c₂ = k₂ := K.get_set ..
  -- It's a proper call of the other function.
  have nwords : (Passed.words 64 x').length = args.length := by rw [words, List.length_map]
  have theirStack (a : Word) (h : T.Free x' c₂ theirs_ a) : z < depth sp a ∧ (depth sp a ≤ p ∨ p + u < depth sp a) ∧ depth sp a ≤ p + u + theirs_ := by
    rcases h with h | h
    · rw [K.stack, e₂, sp₂, sub_sub, row_depth (by omega) (by omega)] at h; omega
    · rw [K.over, ← hu, e₂, sp₂, sub_add _ (Nat.le_add_left ..), Nat.add_sub_cancel, P.args_is, nwords, ← he, row_depth (by omega) (by omega)] at h; omega
  have theirSlip (a : Word) : T.slip c₂ a ↔ (p < depth sp a ∧ depth sp a ≤ p + u) ∨ T.Runs a := by
    rw [K.slip, ← hu, e₂, sp₂, row_depth (by omega) (by omega)]; exact or_congr (by omega) Iff.rfl
  have stackOk (a : Word) (h : T.Free x' c₂ theirs_ a) : T.Free x s₀.1 n a := stackIs a (by have := theirStack a h; omega) (by have := theirStack a h; omega)
  have slipOk (a : Word) (h : T.slip c₂ a) : T.Free x s₀.1 n a ∨ T.Runs a := ((theirSlip a).1 h).imp (fun h => stackIs a (by omega) (by omega)) id
  have text₂ : Loaded P.toChip T.text T.base (K.get c₂) m₂ := b.text.along (s := (c, m)) K room.text (path₁.trans path₂) fun a h =>
    (mem₂ a fun h' => h (.inr (stackIs a (by omega) h'.2))).trans (mem₁ a fun h' => h (.inr h'))
  have call : Enters T theirCode (place + BitVec.ofNat 64 begin) next x' (c₂, m₂) theirs_ := by
    refine ⟨fun k hk => ?_, by rw [K.pc, e₂, pc₂, at_, BitVec.ofNat_add, BitVec.add_assoc], ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨⟨fun a ha => ?_, ?_, ?_⟩, ?_, ?_⟩, text₂⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => K.there .., K.enough ..⟩
    · rw [K.code]; show m₂ _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded₂.bytes _ (by have := there.long; omega)]; exact there.get k hk
    · have hi' : i < args.length := nwords ▸ hi
      have val : (Passed.words 64 x')[i] = args[i].eval V.nums gs := by simp only [words, List.getElem_map]
      by_cases lim : i < P.limits.args
      · refine (K.number_reg (by rw [P.args_is]; exact lim) _).trans ?_
        rw [val, ← v₁ i hi' lim, e₂, P.argument_is i lim]
        exact congrArg some (r₂ _ (.inl (P.param_own i lim)) (P.few_link _ (P.param_own i lim)))
      · refine (K.number_mem (by rw [P.args_is]; omega) _).trans (congrArg some ?_)
        rw [val, ← hu, e₂, sp₂, sub_add _ (Nat.le_add_left ..), Nat.add_sub_cancel, P.args_is]
        have here := stacked₁.get (i - P.limits.args) (by rw [List.length_map, List.length_drop]; omega)
        rw [sp₁, List.getElem_map, List.getElem_drop] at here
        refine (wordAt_same fun a ha => mem₂ a ?_).trans (here.trans (by simp only [show P.limits.args + (i - P.limits.args) = i by omega]))
        have : row (sp - BitVec.ofNat 64 p) e a := by
          have := a.isLt; have := (sp - BitVec.ofNat 64 p).isLt
          rw [he]; generalize sp - BitVec.ofNat 64 p = q at *
          simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢; omega
        rw [row_depth (by omega) (by omega)] at this; omega
    · have has : (Passed.memory x').Has a := by rw [Piece.Has, hv]; nofun
      exact (mem₂' a fun h => (free a h).1 (giveMine a has)).trans (giveIn a v hv)
    · have has : Among (Passed.lent x') a := ⟨l, hl, by rw [Piece.Has, hv]; nofun⟩
      exact (mem₂' a fun h => (lentMine a has).elim (free a h).1 (free a h).2).trans (lentIn l hl a v hv)
    · rw [e₂]; exact loaded₂.fresh a (there.row ha)
    · exact Chip.even_add loaded₂.even begins
    · rw [e₂]; exact back₂
    · rw [e₂, sp₂]; have := K.even_sub ((p + u) / 16) even; rwa [show 16 * ((p + u) / 16) = p + u by omega] at this
    · exact K.ready_set _ b.ready
    · exact fun h => room.own.apart a (.inl (giveMine a ha)) (there.row (K.row.1 h))
    · exact fun h => noTwice a ha h
    · exact fun h => (slipOk a h).elim (fun h => (free a h).1 (giveMine a ha)) (room.text.apart a (.inl (giveMine a ha)))
    · exact fun h => room.own.apart a (.inr (stackOk a ha)) (there.row (K.row.1 h))
    · exact fun h => (lentMine a h).elim (free a (stackOk a ha)).1 (free a (stackOk a ha)).2
    · exact fun h => ((theirSlip a).1 h).elim (fun h => by have := theirStack a ha; omega) (room.text.apart a (.inr (stackOk a ha)))
    · exact fun h => (free a (stackOk a ha)).1 (giveMine a h)
  -- So it comes back, with its answer.
  obtain ⟨⟨c₄, m₄⟩, path₄, home, holds, others, same⟩ := promise.runs _ _ _ call (by
    intro ne h
    have later := later ne
    simp only [List.length_append, P.call_length] at later
    obtain ⟨i, hi, e⟩ := of_row h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    have e := congrArg BitVec.toNat e
    have := place.isLt; have := there.long
    simp only [next, from_, BitVec.toNat_add, BitVec.toNat_ofNat] at e callLong; omega)
  have path₄ := path₄.mono (code' := Zone T place whole.length) (mine' := Mine x n s₀) (lent' := Loan x whole place s₀) (fun a h => h.imp there.row id)
    (fun a h => h.elim (.inl ∘ giveMine a) (.inr ∘ stackOk a)) fun a h => by
      rcases h with h | h | h
      · exact .inr (.inl (there.row (K.row.1 h)))
      · exact (lentMine a h).imp .inl fun h => .inr (.inl h)
      · exact (slipOk a h).elim (fun h => .inl (.inr h)) fun h => .inr (room.text.lends a h)
  obtain ⟨⟨sp₄, kept₄⟩, ready₄⟩ := K.kept.1 same
  rw [e₂, sp₂, ← hu, sub_add sp (by omega), Nat.add_sub_cancel] at sp₄
  have pc₄ : P.pc (K.get c₄) = place + BitVec.ofNat 64 (from_ + P.callLength) := (K.pc c₄).symm.trans home
  have mem₄ (a : Word) (h : ¬ (Passed.memory x').Has a) (h' : ¬ T.Free x' c₂ theirs_ a) : m₄ a = m₂ a := others a h h'
  have result₄ (i : Nat) (hi : i < 2) {w : Word} (answer : (Passed.words 64 y')[i]? = some w) : P.r (K.get c₄) (P.calls.result i) = w := by
    have hw : i < (Passed.words 64 y').length := (List.getElem?_eq_some_iff.1 answer).1
    have h := holds.words i hw
    rw [K.answer i hi, ← List.getElem?_eq_getElem, answer] at h
    exact Option.some.inj h
  have loaded₄ : Loaded P.toChip whole place (K.get c₄) m₄ := by
    refine loaded₂.keep room.own (fun a h => mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))) fun a h => ?_
    have := wrote_path K path₄ h
    rwa [show K.get (c₂, m₂).1 = k₂ from e₂] at this
  -- What was put away is still there.
  have saved₄ : P.around.Saved N g m₄ sp (K.get c) := by
    refine P.around.saved_same count lt0 saved₁ fun a h h' => ?_
    rw [← hz] at h'
    have inStack := stackIs a h (by omega)
    refine (mem₄ a (fun h => (free a inStack).1 (giveMine a h)) fun h => ?_).trans (mem₂ a (by omega))
    have := theirStack a h; omega
  -- Keep the answer, and get the registers back.
  obtain ⟨goes₅, w₅, l₅, sp₅, p₅, k₅, a₅, a₅', link₅, r₅⟩ := P.around.behind_right (s := (K.get c₄, m₄)) (args := args) (kept := kept) count lt0 few le2 lt (by rw [← hp]; exact sp₄)
    (K.even_level even) saved₄
  obtain ⟨path₅, loaded₅⟩ := go_on K room.own goes₅ sits₃ (Nat.dvd_add at₁ (P.call_length (start f) from_ ▸ P.bytes_even _)) loaded₄ pc₄
    (fun a h => .inl (.inr (stackIs a (l₅ a h).1 (by have := l₅ a h; omega)))) fun a h => (w₅ a h).elim
  have pc₅ := Chip.run_pc goes₅
  rw [show P.pc (K.get c₄, m₄).1 = _ from pc₄, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₅
  have m₅ : (P.run (K.get c₄, m₄) (P.around.behind N g args kept)).2 = m₄ := funext fun a => Chip.run_other (w₅ a)
  rw [m₅] at path₅ loaded₅
  generalize (P.run (K.get c₄, m₄) (P.around.behind N g args kept)).1 = k₆ at *
  have e₆ : K.get (K.set c₄ k₆) = k₆ := K.get_set ..
  let M' : Mem 64 := fun a => if T.Free x s₀.1 n a then M a else m₄ a
  have off' (a : Word) (h : ¬ T.Free x s₀.1 n a) : M' a = m₄ a := by simp only [M', h, ite_false]
  have all := path₁.trans (path₂.trans (path₄.trans path₅))
  have rest₄ (a : Word) (h : ¬ Mine x n s₀ a) : m₄ a = m a := (mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))).trans ((mem₂ a fun h' =>
      h (.inr (stackIs a (by omega) h'.2))).trans (mem₁ a fun h' => h (.inr h')))
  refine ⟨K.set c₄ k₆, m₄, M', all, ⟨by rw [e₆]; exact loaded₅, b.text.along K room.text all rest₄, ?_, ?_, by rw [e₆, ← ho, ← hsp]; exact sp₅, fun q hq => ?_, K.ready_set _ ready₄, ?_, ?_, fun a h => (off' a h).symm, fun a h => ?_⟩,
    fun a h => ?_, fun a v hv => ?_⟩
  · rw [← total]; exact Nat.dvd_add b.at_ (Chip.assemble_even _)
  · rw [e₆, pc₅]; congr 2
    simp only [from_, List.length_append, P.call_length]; omega
  · rw [e₆]
    by_cases hl : q ∈ P.calls.link
    · exact (link₅ q hl).trans (b.kept q hq)
    · have hk := hq.resolve_right hl
      have ht := K.keeps_theirs q hk
      refine (r₅ q ht hl).trans ((kept₄ q hk).trans ?_)
      rw [e₂]
      exact (r₂ q (.inr ht) hl).trans ((k₁ q ht).trans (b.kept q hq))
  · rw [← ho, ← hsp]
    refine hasx.same (fun i hi => by rw [e₆]; exact p₅ i (hN ▸ hi)) fun a h => ?_
    have := above a h
    exact (mem₄ a (fun h' => apart a h (giveMine a h')) fun h' => by have := theirStack a h'; omega).trans ((mem₂ a (by omega)).trans (over₁ a h))
  · rw [e₆, ← hN]; intro k hk
    by_cases h : k < g
    · exact (k₅ k h).trans (hN ▸ b.got k h)
    · by_cases e : k = g
      · subst e; exact (a₅ (by omega)).trans (result₄ 0 (by decide) (answer (by omega)))
      · have h2 : 2 ≤ kept := by omega
        have : k = g + 1 := by omega
        subst this; exact (a₅' h2).trans (result₄ 1 (by decide) (second h2))
  · exact (rest₄ a h).trans (b.rest a h)
  · by_cases h' : T.Free x s₀.1 n a
    · simp only [M', h', ite_true]
    · rw [off' a h', mem₄ a h fun h => h' (stackOk a h)]; exact mem₂' a h'
  · have has : (Passed.memory y').Has a := by rw [Piece.Has, hv]; nofun
    rw [off' a fun h => (free a h).1 (giveMine a (backPart a has))]
    exact holds.memory a v hv

/-- The address that an instruction works out is the one we mean. -/
theorem place_right {xs : List Word} {gs : List (Got 64)} {p : Place} {v : Word} (base : v = p.base.eval xs gs) : v + BitVec.ofNat 64 (p.offset.getD 0) = p.eval xs gs := by
  subst base
  rw [Place.eval, BitVec.setWidth_eq]; unfold Place.number
  cases p.offset <;> simp

/-- What a step does to memory, and to what the function got. -/
theorem Between.step {V : Sees} (v : V.Fine K x whole place n s₀) {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.Free x s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (level : P.level (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own))) {start : Option Nat → Nat} {fns : List Fn} (h : Step) (notCall : ∀ f args kept info, h ≠ .call f args kept info) (notForget : ∀ keep, h ≠ .forget keep) (notSave : ∀ k at_, h ≠ .save k at_)
    (sits : Sits whole (P.assemble (P.stepCode start V.regs off g h)) off)
    (le : g ≤ P.limits.room V.regs) (ok : h.ok P.limits fns.length V.regs V.words g = true) (itself : Entry) (gets : Gets T itself fns V.nums gs g [h])
    (true_ : (h.act V.nums gs g).Right M) (within : (h.act V.nums gs g).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ V gs (h.after g) (off + (P.assemble (P.stepCode start V.regs off g h)).length) c' m' M' ∧
      (h.act V.nums gs g).Does M M' := by
  have hasx := b.has; have gotx := b.got
  have few := v.few; have near := v.near
  have go := @Between.pass _ _ K _ _ x whole place n s₀ V v
  have spIs := b.sp
  generalize P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * V.own) = base at hasx level spIs
  generalize V.regs = N at *
  generalize V.words = w at *
  -- Working out a number, for this argument.
  have num (e : Num) (d room : Nat) (s : P.Core × Mem 64) (sp : P.sp s.1 = base) (lo : g ≤ d) (hi : 0 < room → d + room ≤ P.limits.room N) (ok : e.ok P.limits N w g room = true)
      (has : P.Has N w base V.nums s) (got : P.HasGot N gs g s.1) :=
    Numbers.code_right (N := P.toNumbers) (z := 0) few e d room s (by omega) (by rw [sp]; exact BitVec.add_zero _) (by rw [sp]; exact level) le lo hi ok has got
  -- Loading: a byte or eight, into the next free register.
  have load {i : P.Instr} {p : Place} (lt : g < P.limits.room N) (okb : p.base.ok P.limits N w g (P.limits.room N - g) = true) (plain : P.Plain i) (none_ : ∀ c a, ¬ P.stores c i a)
      (looks : ∀ a, P.loads (P.run (K.get c, m) (P.code 0 N p.base g)).1 i a → (Passed.memory x).Has a ∨ Passed.Lends x a)
      (gives : ∀ u : P.Core × Mem 64, u.2 = m → P.r u.1 (P.reg N p.base g) = p.base.eval V.nums gs →
        P.r (P.exec u.1 u.2 i).1 (P.work N g) = (gs[g]?.getD default).value.full ∧ ∀ q, q ≠ P.work N g → P.r (P.exec u.1 u.2 i).1 q = P.r u.1 q)
      (sits : Sits whole (P.assemble (P.code 0 N p.base g ++ [i])) off) :
      ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ V gs (g + 1) (off + (P.assemble (P.code 0 N p.base g ++ [i])).length) c' m' M := by
    obtain ⟨qb, vb, rb, kb⟩ := num p.base g _ (K.get c, m) spIs (Nat.le_refl _) (by omega) okb hasx gotx
    have quiet (a : Word) : ¬ P.Stores (K.get c, m) (P.code 0 N p.base g ++ [i]) a := by
      rw [Chip.stores_append]; rintro (h | h | h)
      · exact qb.stores _ h
      · exact none_ _ _ h
      · exact h
    obtain ⟨g1, g2⟩ := gives (P.run (K.get c, m) (P.code 0 N p.base g)) qb.mem vb
    have all : P.run (K.get c, m) (P.code 0 N p.base g ++ [i]) = P.exec (P.run (K.get c, m) (P.code 0 N p.base g)).1 (P.run (K.get c, m) (P.code 0 N p.base g)).2 i := by
      rw [Chip.run_append]; rfl
    have same (q : P.Reg) (hq : P.rank N q ≤ g) : P.r (P.run (K.get c, m) (P.code 0 N p.base g ++ [i])).1 q = P.r (K.get c) q := by
      rw [all]; exact (g2 q (Numbers.rank_ne few lt hq)).trans (kb q hq)
    refine Exists.elim (go b room (is := P.code 0 N p.base g ++ [i]) (g' := g + 1) (M' := M) (qb.toPasses.append (plain.passes _)) sits ?_ (fun a h => (quiet a h).elim) ?_ ?_
      fun a h => (Chip.run_other (quiet a)).trans (b.off_ a h)) fun c' ⟨m', path, b', _⟩ => ⟨c', m', path, b'⟩
    · intro a ha
      rcases (Chip.looks_append ..).1 ha with ha | ha | ha
      · rw [spIs]; exact .inr (.inr (qb.looks _ ha))
      · exact (looks a ha).imp id .inl
      · exact ha.elim
    · exact fun i hi => same _ (by rw [P.rank_param N few i hi]; omega)
    · intro k hk
      by_cases e : k = g
      · subst e; rw [all]; exact g1
      · exact (same _ (by rw [P.rank_work N few k (by omega)]; omega)).trans (gotx k (by omega))
  -- And storing.
  have store {i : P.Instr} {p : Place} {v : Num} (okv : v.ok P.limits N w g (P.limits.room N - g) = true) (okb : p.base.ok P.limits N w g (P.limits.room N - g - 1) = true)
      (plain : P.Plain i) (none_ : ∀ c a, ¬ P.loads c i a) (mem_ : Mem 64 → Mem 64) (off_ : ∀ a, m a = M a → mem_ m a = mem_ M a)
      (gives : ∀ u : P.Core × Mem 64, u.2 = m → P.r u.1 (P.reg N p.base (g + 1)) = p.base.eval V.nums gs → P.r u.1 (P.reg N v g) = v.eval V.nums gs →
        (∀ a, P.stores u.1 i a → (Passed.memory x).Has a) ∧ (∀ q, P.r (P.exec u.1 u.2 i).1 q = P.r u.1 q) ∧ (P.exec u.1 u.2 i).2 = mem_ m)
      (sits : Sits whole (P.assemble (P.code 0 N v g ++ P.code 0 N p.base (g + 1) ++ [i])) off) :
      ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ V gs g (off + (P.assemble (P.code 0 N v g ++ P.code 0 N p.base (g + 1) ++ [i])).length) c' m' (mem_ M) := by
    obtain ⟨qv, vv, rv, kv⟩ := num v g _ (K.get c, m) spIs (Nat.le_refl _) (by omega) okv hasx gotx
    obtain ⟨qb, vb, rb, kb⟩ := num p.base (g + 1) _ (P.run (K.get c, m) (P.code 0 N v g)) (qv.sp.trans spIs) (by omega) (by omega) okb (hasx.keep few (d := g) qv.mem kv) (gotx.keep few le (Nat.le_refl _) kv)
    have two : P.Peeks (row base (8 * w)) (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1)) := qv.append qb
    have split : P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1)) = P.run (P.run (K.get c, m) (P.code 0 N v g)) (P.code 0 N p.base (g + 1)) := Chip.run_append ..
    obtain ⟨g1, g2, g3⟩ := gives (P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1))) two.mem (by rw [split]; exact vb) (by rw [split, kb _ (by omega)]; exact vv)
    have all : P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1) ++ [i]) = P.exec (P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1))).1
        (P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1))).2 i := by rw [Chip.run_append]; rfl
    have same : ∀ q, P.rank N q ≤ g → P.r (P.run (K.get c, m) (P.code 0 N v g ++ P.code 0 N p.base (g + 1) ++ [i])).1 q = P.r (K.get c) q := by
      intro q hq; rw [all, g2, split]; exact (kb q (by omega)).trans (kv q hq)
    refine Exists.elim (go b room (is := P.code 0 N v g ++ P.code 0 N p.base (g + 1) ++ [i]) (g' := g) (M' := mem_ M) (two.toPasses.append (plain.passes _)) sits ?_ ?_ ?_ ?_ fun a h => ?_)
      fun c' ⟨m', path, b', _⟩ => ⟨c', m', path, b'⟩
    · intro a ha
      rcases (Chip.looks_append ..).1 ha with ha | ha | ha
      · rw [spIs]; exact .inr (.inr (two.looks _ ha))
      · exact (none_ _ _ ha).elim
      · exact ha.elim
    · intro a ha
      rcases (Chip.stores_append ..).1 ha with ha | ha | ha
      · exact (two.stores _ ha).elim
      · exact g1 a ha
      · exact ha.elim
    · exact fun i hi => same _ (by rw [P.rank_param N few i hi]; omega)
    · exact gotx.keep few le (Nat.le_refl _) same
    · rw [all, g3]; exact off_ a (b.off_ a h)
  have ownWork (h : g < P.limits.room N) := P.work_own N few g h
  have ownBase {p : Place} {d room : Nat} (lo : g ≤ d) (hi : 0 < room → d + room ≤ P.limits.room N) (ok : p.base.ok P.limits N w g room = true) : P.Own (P.reg N p.base d) :=
    (Numbers.reg_rank few le lo hi _ ok).1
  cases h with
  | call f args kept info => exact (notCall f args kept info rfl).elim
  | forget keep => exact (notForget keep rfl).elim
  | save k at_ => exact (notSave k at_ rfl).elim
  | load p =>
    simp only [Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okb, near⟩ := ok
    obtain ⟨plain, none_, looks, does⟩ := P.load_right (ownWork lt) (ownBase (Nat.le_refl _) (by omega) okb) near
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : m (p.eval V.nums gs) = v := by
      rw [b.off_ _ fun h => (within.elim (free _ h).1 (free _ h).2)]
      exact (show M _ = _ from true_).trans (by rw [is]; rfl)
    obtain ⟨-, vb, -⟩ := num p.base g _ (K.get c, m) spIs (Nat.le_refl _) (by omega) okb hasx gotx
    obtain ⟨c', m', path, b'⟩ := load lt okb plain none_ (fun a ha => by rw [looks, place_right vb] at ha; rw [ha]; exact within) (fun u hu hb => by
      refine ⟨((does _ _).1).trans ?_, (does _ _).2⟩
      rw [place_right hb, hu, seen, is]; rfl) sits
    exact ⟨c', m', M, path, b', rfl⟩
  | loadWord p =>
    simp only [Step.ok, Place.wide, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okb, near⟩ := ok
    obtain ⟨plain, none_, looks, does⟩ := P.loadWord_right (ownWork lt) (ownBase (Nat.le_refl _) (by omega) okb) near
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : wordAt m (p.eval V.nums gs) = v := by
      refine wordAt_is fun a ha => ?_
      rw [b.off_ _ fun h => ((within a ha).elim (free _ h).1 (free _ h).2)]
      exact (true_ a ha).trans (by rw [is]; rfl)
    obtain ⟨-, vb, -⟩ := num p.base g _ (K.get c, m) spIs (Nat.le_refl _) (by omega) okb hasx gotx
    obtain ⟨c', m', path, b'⟩ := load lt okb plain none_ (fun a ha => by rw [looks, place_right vb] at ha; exact within a ha) (fun u hu hb => by
      refine ⟨((does _ _).1).trans ?_, (does _ _).2⟩
      rw [place_right hb, hu, seen, is]; rfl) sits
    exact ⟨c', m', M, path, b', rfl⟩
  | store p v =>
    simp only [Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨okv, okb, near⟩ := ok
    obtain ⟨plain, none_, stores, does⟩ := P.store_right (v := P.reg N v g) (ownBase (Nat.le_succ g) (by omega) okb) near
    obtain ⟨c', m', path, b'⟩ := store okv okb plain none_ (fun m a => if a = p.eval V.nums gs then v.low V.nums gs else m a)
      (fun a h => by rw [h]) (fun u hu hb hv => ⟨fun a ha => by rw [stores, place_right hb] at ha; rw [ha]; exact within, (does _ _).1, by
        rw [(does _ _).2, place_right hb, hv, hu, Num.low]⟩) sits
    exact ⟨c', m', _, path, b', rfl⟩
  | storeWord p v =>
    simp only [Step.ok, Place.wide, Bool.and_eq_true] at ok
    obtain ⟨okv, okb, near⟩ := ok
    obtain ⟨plain, none_, stores, does⟩ := P.storeWord_right (v := P.reg N v g) (ownBase (Nat.le_succ g) (by omega) okb) near
    obtain ⟨c', m', path, b'⟩ := store okv okb plain none_ (fun m => putWord m (p.eval V.nums gs) (v.eval V.nums gs))
      (fun a h => by simp only [putWord]; rw [h]) (fun u hu hb hv => ⟨fun a ha => by rw [stores, place_right hb] at ha; exact within a ha, (does _ _).1, by
        rw [(does _ _).2, place_right hb, hv, hu]⟩) sits
    exact ⟨c', m', _, path, b', rfl⟩

  | note v =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okv⟩ := ok
    obtain ⟨is, -⟩ := gets
    obtain ⟨qv, vv, -, kv⟩ := num v g _ (K.get c, m) spIs (Nat.le_refl _) (by omega) okv hasx gotx
    obtain ⟨qm, vm, km⟩ := P.move_right (a := P.reg N v g) (ownWork lt) (P.run (K.get c, m) (P.code 0 N v g))
    have q := qv.append qm.peeks
    have same (r : P.Reg) (hr : P.rank N r ≤ g) : P.r (P.run (K.get c, m) (P.code 0 N v g ++ P.move (P.work N g) (P.reg N v g))).1 r = P.r (K.get c) r := by
      rw [Chip.run_append]; exact (km r (Numbers.rank_ne few lt hr)).trans (kv r hr)
    obtain ⟨c', m', path, b', -⟩ := go b room (g' := g + 1) (M' := M) q.toPasses sits (fun a h => by rw [spIs]; exact .inr (.inr (q.looks _ h))) (fun a h => (q.stores _ h).elim)
      (fun i hi => same _ (by rw [P.rank_param N few i hi]; omega)) (by
        intro k hk
        by_cases e : k = g
        · subst e; rw [Chip.run_append]; exact vm.trans (vv.trans (by rw [is]; rfl))
        · exact (same _ (by rw [P.rank_work N few k (by omega)]; omega)).trans (gotx k (by omega)))
      (fun a h => by rw [q.mem]; exact b.off_ a h)
    exact ⟨c', m', M, path, b', fun _ _ => rfl, fun _ _ h => nomatch h⟩

/-! ## Choosing -/

/-- The code for a question compares two numbers that say the answer, and touches only its own registers. -/
theorem cond_right {n w : Nat} {base : Word} {xs : List Word} (few : n ≤ P.limits.args) (near : w ≤ 256) (level : P.level base) {gs : List (Got 64)} {g : Nat} (q : Cond) (s : P.Core × Mem 64) (sp : P.sp s.1 = base) (le : g ≤ P.limits.room n)
    (ok : condOk P.limits n w g q = true) (has : P.Has n w base xs s) (got : P.HasGot n gs g s.1) :
    P.Peeks (row base (8 * w)) s (P.condCode n g q) ∧
      (∃ v v', P.Compared (P.run s (P.condCode n g q)).1 v v' ∧ ((if q.isSame then v = v' else v.toNat < v'.toNat) ↔ q.holds xs gs)) ∧
      ∀ r, P.rank n r ≤ g → P.r (P.run s (P.condCode n g q)).1 r = P.r s.1 r := by
  -- One number that has to be worked out, and one that's inside of the instruction.
  have one {a : Num} {v room : Nat} {i : P.Instr} (h : P.compareWith (P.reg n a g) v = some i) (hi : 0 < room → g + room ≤ P.limits.room n)
      (oka : a.ok P.limits n w g room = true) (small : v < P.limits.number) :
      P.Peeks (row base (8 * w)) s (P.code 0 n a g ++ [i]) ∧ P.Compared (P.run s (P.code 0 n a g ++ [i])).1 (a.eval xs gs) ((Num.lit v).eval xs gs) ∧
        ∀ r, P.rank n r ≤ g → P.r (P.run s (P.code 0 n a g ++ [i])).1 r = P.r s.1 r := by
    obtain ⟨qa, va, -, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g room s (z := 0) (by omega) (by rw [sp]; exact BitVec.add_zero _) (by rw [sp]; exact level) le (Nat.le_refl _) hi oka has got
    obtain ⟨qc, does⟩ := P.compareWith_right h small (Numbers.reg_rank few le (Nat.le_refl _) hi a oka).1
    refine ⟨qa.append (qc.calm _).peeks, ?_, fun r hr => ?_⟩
    · rw [Chip.run_append]
      have := (does (P.run s (P.code 0 n a g)).1 (P.run s (P.code 0 n a g)).2).1
      rw [va] at this; exact this
    · rw [Chip.run_append]; exact ((does _ _).2 r).trans (ka r hr)
  unfold condCode
  split
  · next a i h =>
    obtain ⟨⟨a, v⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.1 h; cases h
    have ⟨small, room, few', oka⟩ : v < P.limits.number ∧ ∃ room, (0 < room → g + room ≤ P.limits.room n) ∧ a.ok P.limits n w g room = true := by
      rcases condOk_is ok with ⟨a', v', e', _, small, ok⟩ | ok
      · rw [e] at e'; cases e'; exact ⟨small, _, by omega, ok⟩
      · rcases Cond.lit_is e with ⟨h, h'⟩ | ⟨h, h', _⟩ <;> rw [h, h'] at ok <;> simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
        · exact ⟨ok.2.1, _, by omega, ok.1⟩
        · exact ⟨ok.1.1, _, by omega, ok.2⟩
    obtain ⟨c, f, k⟩ := one hi few' oka small
    refine ⟨c, ⟨_, _, f, ?_⟩, k⟩
    cases q <;> rcases Cond.lit_is e with ⟨h, h'⟩ | ⟨h, h', _⟩ <;> simp only [Cond.first, Cond.second] at h h' <;> subst h h' <;>
      first | exact Iff.rfl | exact eq_comm | contradiction
  · next none_ =>
    have ok : (Cond.first q).ok P.limits n w g (P.limits.room n - g) = true ∧
        (Cond.second q).ok P.limits n w g (P.limits.room n - g - 1) = true := by
      rcases condOk_is ok with ⟨a, v, e, fits, _⟩ | ok
      · have := P.compares_right (a := P.reg n a g) fits
        simp only [condWith, e, Option.bind_some, Option.map_eq_none_iff] at none_
        rw [none_] at this; cases this
      · exact ok
    have is : (if q.isSame then (Cond.first q).eval xs gs = (Cond.second q).eval xs gs else ((Cond.first q).eval xs gs).toNat < ((Cond.second q).eval xs gs).toNat) ↔ q.holds xs gs := by
      cases q <;> exact Iff.rfl
    generalize Cond.first q = a at *
    generalize Cond.second q = b at *
    obtain ⟨qa, va, ra, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g (P.limits.room n - g) s (z := 0) (by omega) (by rw [sp]; exact BitVec.add_zero _) (by rw [sp]; exact level) le (Nat.le_refl _) (by omega) ok.1 has got
    obtain ⟨qb, vb, rb, kb⟩ := Numbers.code_right (N := P.toNumbers) few b (g + 1) (P.limits.room n - g - 1) (P.run s (P.code 0 n a g)) (z := 0) (by omega) (by rw [qa.sp, sp]; exact BitVec.add_zero _) (by rw [qa.sp, sp]; exact level) le (by omega) (by omega) ok.2
      (has.keep few qa.mem ka) (got.keep few le (Nat.le_refl _) ka)
    obtain ⟨qc, does⟩ := P.compare_right (P.reg n a g) (P.reg n b (g + 1))
    refine ⟨(qa.append qb).append (qc.calm _).peeks, ⟨_, _, ?_, is⟩, fun r hr => ?_⟩
    · rw [Chip.run_append, Chip.run_append]
      have := (does (P.run (P.run s (P.code 0 n a g)) (P.code 0 n b (g + 1))).1 (P.run (P.run s (P.code 0 n a g)) (P.code 0 n b (g + 1))).2).1
      rw [kb _ (by omega), va, vb] at this; exact this
    · rw [Chip.run_append, Chip.run_append]
      exact ((does _ _).2 r).trans ((kb r (by omega)).trans (ka r hr))

/-- Every way through the code ends with an instruction. -/
theorem tree_pos (start : Option Nat → Nat) (F : Frame) (t : Tree) (off g : Nat) (l : Live) : 0 < (P.assemble (P.treeCode start F off g l t)).length := by
  have one (i : P.Instr) : P.assemble [i] = P.bytes i := List.append_nil _
  induction t generalizing off g l with
  | step s rest ih =>
    cases s <;> (simp only [treeCode, Chip.assemble_append, List.length_append]; exact Nat.lt_of_lt_of_le (ih _ _ _) (Nat.le_add_left ..))
  | choose c yes no ihy ihn =>
    simp only [treeCode, Chip.assemble_append, List.length_append]
    have := ihy (off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (c.at_ P.limits F l))).length + P.skipLength) g l; omega
  | done => simp only [treeCode, Chip.assemble_append, List.length_append, one]; have := P.bytes_pos P.ret; omega
  | again args =>
    rw [treeCode, Chip.assemble_append, List.length_append, one]
    have := P.bytes_pos (P.jump (start none) (off + (P.assemble (P.startOver F l args)).length)); omega

theorem skip_even : P.even ∣ P.skipLength := P.skip_length true 0 ▸ P.bytes_even _

/-! ### Which thing is in which register -/

/-- The things that the registers have, in their order. -/
def view (l : List Nat) (gs : List (Got 64)) : List (Got 64) := l.map fun k => gs[k]?.getD default

/-- The first `l.length` things of `gs'` are those that `l` says. -/
def Views (l : List Nat) (gs gs' : List (Got 64)) : Prop := ∀ i (h : i < l.length), gs'[i]?.getD default = gs[l[i]]?.getD default

theorem views (l : List Nat) (gs more : List (Got 64)) : Views l gs (view l gs ++ more) := fun i h => by
  rw [List.getElem?_append_left (by simpa [view] using h)]; simp [view, h]
theorem views' (l : List Nat) (gs : List (Got 64)) : Views l gs (view l gs) := by simpa using views l gs []
theorem view_more (l : List Nat) (gs more : List (Got 64)) (i : Nat) : (view l gs ++ more)[l.length + i]?.getD default = more[i]?.getD default := by
  rw [List.getElem?_append_right (by simp [view])]; simp [view]

/-- What a function with this frame finds, if `ys` are the numbers in its registers and on its stack. -/
abbrev sees (L : Limits) (F : Frame) (ys : List Word) : Sees := ⟨F.regs L, F.words L, F.size L, ys⟩

/-- **English:** the numbers `ys` have everything that they should: each number of the argument `xs` is in its place, and so is each thing that was put away. -/
structure Seen (L : Limits) (F : Frame) (xs : List Word) (gs : List (Got 64)) (l : Live) (ys : List Word) : Prop where
  args  : ∀ i (gs' : List (Got 64)), (F.argAt L i).eval ys gs' = xs[i]?.getD 0
  put   : ∀ j k, l.put[j]? = some (some k) → ys[L.args + (F.homes L + j)]?.getD 0 = (gs[k]?.getD default).value.full
  long  : ∀ j < l.put.length, L.args + (F.homes L + j) < ys.length
  near  : l.put.length ≤ F.slots.getD 0

/-- It doesn't matter for that what's in the registers. -/
theorem Seen.regs {L : Limits} {F : Frame} {xs ys : List Word} {gs : List (Got 64)} {l l' : Live} (seen : Seen L F xs gs l ys) (same : l'.put = l.put) : Seen L F xs gs l' ys :=
  ⟨seen.args, by rw [same]; exact seen.put, by rw [same]; exact seen.long, by rw [same]; exact seen.near⟩

/-- By its place or by its number, it's the same number. -/
theorem at_eval {L : Limits} {F : Frame} {xs ys : List Word} {n w room : Nat} {l : Live} {gs gs' : List (Got 64)} (seen : Seen L F xs gs l ys) (v : Views l.regs gs gs') (e : Num)
    (ok : (e.at_ L F l).ok L n w l.regs.length room = true) : (e.at_ L F l).eval ys gs' = e.eval xs gs := by
  have reg {k : Nat} (h : l.regs.idxOf k < l.regs.length) : (Num.got (l.regs.idxOf k)).eval ys gs' = (Num.got k).eval xs gs := by
    simp only [Num.eval]; rw [v _ h, List.getElem_idxOf h]
  induction e generalizing room with
  | arg i => exact seen.args i gs'
  | lit => rfl
  | got k =>
    simp only [Num.at_, Frame.gotAt] at ok ⊢
    split at ok
    · exact reg (by simpa [Num.ok] using ok)
    · split at ok
      · next h => rw [ite_eq_left h]; exact reg h
      · next h =>
        rw [ite_eq_right h]
        split at ok
        · next h' => rw [ite_eq_left h']; exact seen.put _ k (by rw [List.getElem?_eq_getElem h', List.getElem_idxOf h'])
        · simp [Num.ok] at ok
  | two op a b iha ihb =>
    simp only [Num.at_, Num.ok, Bool.and_eq_true, Bool.or_eq_true] at ok
    have same : (b.at_ L F l).eval ys gs' = b.eval xs gs := by
      rcases ok.2 with inside | ok
      · cases b with
        | arg i => exact seen.args i gs'
        | lit => rfl
        | got k =>
          simp only [Num.at_, Frame.gotAt] at inside
          split at inside
          · cases inside
          · split at inside
            · cases inside
            · split at inside <;> cases inside
        | _ => cases inside
      · exact ihb ok.1
    simp only [Num.at_, Num.eval]; rw [iha ok.1.2, same]
  | byte a ih | not a ih =>
    simp only [Num.at_, Num.ok, Bool.and_eq_true] at ok
    simp only [Num.at_, Num.eval]; rw [ih ok.2]

theorem at_place {L : Limits} {F : Frame} {xs ys : List Word} {n w room : Nat} {l : Live} {gs gs' : List (Got 64)} (seen : Seen L F xs gs l ys) (v : Views l.regs gs gs') (p : Place)
    (ok : (p.at_ L F l).base.ok L n w l.regs.length room = true) : ((p.at_ L F l).eval ys gs' : Address 64) = p.eval xs gs := by
  have e := at_eval seen v p.base ok
  unfold Place.eval Place.number; simp only [Place.at_] at *; rw [e]

/-- What matters of the things are their numbers. -/
theorem Between.view {V : Sees} {gs gs' : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ V gs g off c m M)
    (same : ∀ k < g, (gs'[k]?.getD default).value.full = (gs[k]?.getD default).value.full) : Between K x whole place n s₀ V gs' g off c m M :=
  { b with got := fun k h => (b.got k h).trans (same k h).symm }

/-- Things move to the front, and nothing else changes. -/
theorem pack_right {N : Nat} (few : N ≤ P.limits.args) {l : List Nat} {gs : List (Got 64)} (le : l.length ≤ P.limits.room N) (keep : List Nat) (j : Nat) (s : P.Core × Mem 64)
    (ok : ∀ i (h : i < keep.length), j + i ≤ l.idxOf keep[i] ∧ l.idxOf keep[i] < l.length) (got : ∀ i (h : i < l.length), j ≤ i → P.r s.1 (P.work N i) = (gs[l[i]]?.getD default).value.full) :
    P.Calm s (P.pack N l j keep) ∧ (∀ i (h : i < keep.length), P.r (P.run s (P.pack N l j keep)).1 (P.work N (j + i)) = (gs[keep[i]]?.getD default).value.full) ∧
      ∀ q, (∀ i < P.limits.room N, j ≤ i → q ≠ P.work N i) → P.r (P.run s (P.pack N l j keep)).1 q = P.r s.1 q := by
  induction keep generalizing j s with
  | nil => exact ⟨Chip.calm_nil, nofun, fun _ _ => rfl⟩
  | cons k keep ih =>
    have o := ok 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at o
    have lt : j < P.limits.room N := by omega
    have ne {i i' : Nat} (h : i < P.limits.room N) (h' : i' < P.limits.room N) (e : i ≠ i') : P.work N i ≠ P.work N i' := fun h'' => e (by
      have := congrArg (P.rank N) h''; rw [P.rank_work _ few i h, P.rank_work _ few i' h'] at this; omega)
    -- The first one.
    have first : P.Calm s (if l.idxOf k = j then [] else P.move (P.work N j) (P.work N (l.idxOf k))) ∧
        P.r (P.run s (if l.idxOf k = j then [] else P.move (P.work N j) (P.work N (l.idxOf k)))).1 (P.work N j) = (gs[k]?.getD default).value.full ∧
        ∀ q, q ≠ P.work N j → P.r (P.run s (if l.idxOf k = j then [] else P.move (P.work N j) (P.work N (l.idxOf k)))).1 q = P.r s.1 q := by
      have is := got _ o.2 o.1
      rw [List.getElem_idxOf o.2] at is
      split <;> rename_i e
      · exact ⟨Chip.calm_nil, by rw [← e]; exact is, fun _ _ => rfl⟩
      · obtain ⟨q, v, k⟩ := P.move_right (d := P.work N j) (a := P.work N (l.idxOf k)) (P.work_own _ few j lt) s
        exact ⟨q, v.trans is, k⟩
    obtain ⟨q₁, v₁, k₁⟩ := first
    obtain ⟨q₂, v₂, k₂⟩ := ih (j + 1) (P.run s (if l.idxOf k = j then [] else P.move (P.work N j) (P.work N (l.idxOf k))))
      (fun i h => by have := ok (i + 1) (by simpa using h); simp only [List.getElem_cons_succ] at this; omega)
      (fun i h h' => (k₁ _ (ne (by omega) lt (by omega))).trans (got i h (by omega)))
    refine ⟨q₁.append q₂, fun i h => ?_, fun q hq => ?_⟩
    · rw [pack, Chip.run_append]
      cases i with
      | zero => exact (k₂ _ fun i' h' h'' => ne lt h' (by omega)).trans v₁
      | succ i => simp only [List.getElem_cons_succ]; rw [show j + (i + 1) = j + 1 + i by omega]; exact v₂ i (by simpa using h)
    · rw [pack, Chip.run_append]
      exact (k₂ q fun i h h' => hq i h (by omega)).trans (k₁ q (hq j lt (Nat.le_refl _)))

theorem at_cond {L : Limits} {F : Frame} {xs ys : List Word} {n w : Nat} {l : Live} {gs gs' : List (Got 64)} (seen : Seen L F xs gs l ys) (v : Views l.regs gs gs') (q : Cond)
    (ok : condOk L n w l.regs.length (q.at_ L F l) = true) : (q.at_ L F l).holds ys gs' ↔ q.holds xs gs := by
  obtain ⟨⟨_, a⟩, _, b⟩ := condOk_each ok
  cases q <;> (simp only [Cond.at_, Cond.first, Cond.second] at a b; simp only [Cond.at_, Cond.holds]; rw [at_eval seen v _ a, at_eval seen v _ b])
theorem at_same (L : Limits) (F : Frame) (l : Live) (q : Cond) : (q.at_ L F l).isSame = q.isSame := by cases q <;> rfl

/-- How the frame is laid out. -/
theorem frame_facts {L : Limits} {F : Frame} (ok : F.ok L = true) (stay : L.stay ≤ L.args) : F.regs L ≤ L.args ∧ F.regs L ≤ F.count ∧ F.words L ≤ 256 ∧ F.size L % 2 = 0 ∧ F.size L ≤ F.words L ∧
    F.homes L + F.slots.getD 0 ≤ F.size L ∧ (∀ i < F.count, F.regs L ≤ i → i < L.args → F.home L i < F.homes L ∧ F.regs L + F.home L i = i) ∧
      ∀ i < F.count, L.args ≤ i → F.home L i = F.size L + L.above + (i - L.args) ∧ F.home L i < F.words L := by
  obtain ⟨count, slots⟩ := F
  cases slots with
  | none =>
    simp only [Frame.ok, decide_eq_true_eq] at ok
    simp only [Frame.regs, Frame.words, Frame.size, Frame.homes, Option.getD]
    exact ⟨ok, Nat.le_refl _, by decide, trivial, Nat.le_refl _, Nat.le_refl _, fun i h h' => by omega, fun i h h' => by omega⟩
  | some s =>
    simp only [Frame.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [Frame.regs, Frame.words, Frame.size, Frame.homes, Frame.home, Option.getD] at ok ⊢
    refine ⟨by omega, by omega, ok.2, by omega, by omega, by omega, fun i h h' h'' => ?_, fun i h h' => ?_⟩
    · rw [ite_eq_left h'']; omega
    · rw [ite_eq_right (by omega)]; omega

/-- To put a thing away changes one place in the frame, and the function sees it there from then on. -/
theorem Seen.save {L : Limits} {F : Frame} (ok : F.ok L = true) (stay : L.stay ≤ L.args) {xs ys : List Word} {gs : List (Got 64)} {l : Live} (seen : Seen L F xs gs l ys) {k at_ : Nat} (lt : at_ < l.put.length) :
    Seen L F xs gs { l with put := l.put.set at_ (some k) } (ys.set (L.args + (F.homes L + at_)) (gs[k]?.getD default).value.full) := by
  obtain ⟨regs, -, -, -, -, slots, low, high⟩ := frame_facts ok stay
  have near := seen.near
  refine ⟨fun i gs' => (Eq.trans ?_ (seen.args i gs')), fun j k' h => ?_, fun j h => ?_, by simpa using seen.near⟩
  · unfold Frame.argAt
    split
    · simp only [Num.eval]; rw [List.getElem?_set_ne (by omega)]
    · split
      · next h h' =>
        simp only [Num.eval]
        rw [List.getElem?_set_ne]
        by_cases h'' : i < L.args
        · have := low i h' (by omega) h''; omega
        · have := high i h' (by omega); omega
      · rfl
  · rw [List.getElem?_set] at h
    split at h
    · next e =>
      cases h
      rw [← e, List.getElem?_set_self (seen.long _ lt)]; rfl
    · next e => rw [List.getElem?_set_ne (by omega)]; exact seen.put j k' h
  · rw [List.length_set] at h ⊢; exact seen.long j h

/-- **From one point of the function to another**, whichever way it goes.

**Math:** if the function goes from tree t to tree e, then the code goes from the start of the code for t to the start of the code for e

**English:** at each question, the machine code goes on where the function does: at the code for yes, or at the code for no.

**Goal:** Lean's functions decide something nearly everywhere. This says once and for all that the code never takes the wrong branch, so nobody has to show it for each function.

**If:**
- `even`: the stack pointer is at a place that the chip allows.
- `fok`, `v`: the function's own part of the stack is big enough for all that it wants to put there, and it's the function's alone.
- `short`, `small`: the code and the stack are small enough, so every jump gets where it has to go.
- `room`, `free`: the code, the stack and the memory that came in don't share a box.
- `itself`, `there`: this function starts at a byte that the chip can jump to. And each function that it calls is in the same code, and its place is known.
- `takes`: this is the way that the function goes in Lean.
- `b`, `seen`, `le`: right now everything is as it has to be between two steps, and what the function put on the stack is still there.
- `ok`: the compiler checked that everything fits.
- `gets`: what the function gets on that way is what the loads and the calls give.
- `true_`, `within`: the account of memory has a line for each load, store and call, and the line is right.
- `sits`: the code for this part of the function is here.
- `later`: those that somebody proved by themselves come behind it. The others may be anywhere, because they may call this one back.
- `enough`: there's enough stack for each call on the way.

**Proof:** the function as a tree. Each fork in it has a question, whether two numbers are the same or one is below the other. The code for yes comes right after the question, and the code for no
after that.
- `count, near, sizeLe, slotsLe`, `fits`: the function's own part of the stack has a place for all that it wants to put there.
  Why: that's how the compiler lays it out, and `fok` says that it checked the size.
- `level`: from there on, the stack pointer is at a place that the chip can load from.
  Why: it was at one when the call began, and the function moves it by a multiple of 16.
- `single`: one instruction alone is only its own bytes.
  Why: that's how a list of instructions turns into bytes.
- `ask`: at a question, the code works out both numbers, compares them, and ends up at the code for the answer.
  Why: they end up in registers, the compare instruction leaves a note in the core, and the jump goes by that note.
- `Compile.Numbers.code_right`: the code works out both numbers.
  Why: they end up in registers, or one of them is right in the instruction. Nothing else that the function needs gets lost.
- `Compile.Pieces.cond_right`: it compares them, and that gives the answer to the question.
  Why: the compare instruction leaves a note in the core, and that note is the answer. For “the same”, it doesn't matter which number comes first.
  Math: `(if q.isSame then v = w else v.toNat < w.toNat) ↔ q.holds xs gs` is v = w, or v < w ⇔ q is true for what came in
- `step`: a small step takes the machine to where the next one begins.
  Why: each kind of step has its own proof about its instructions. What's true between two steps is true again after it, and the rest of the way is shorter.
  - `go`: once a step is right, the rest of the way goes by itself.
    Why: what's left is a smaller tree, and for that one we already know it.
  - `load`, `loadWord`: loading gives the number that Lean says is there.
    Why: the account has a permission for that place, and it says what's there.
  - `store`, `storeWord`: storing changes that one place and nothing else.
    Why: the function owns it. Nobody else has a permission for it, so nothing that's true about the rest changes.
  - `call`: a call comes back with its answer.
    Why: that's the promise of the other function.
  - `note`: working out a number touches no memory.
    Why: only one register of our own changes.
  - `forget`: moving the numbers that are still needed together loses none of them.
    Why: each of them moves to a place that's free by then.
  - `save`: putting a number on the stack loses none of them either.
    Why: it goes to a place of the function's own, and nobody needs what was there before.
- `yes`: if the answer is yes, it just goes on.
  Why: the jump does nothing then, and the next byte is the first one of the code for yes.
  - `c', path, b'`: we're at the code for yes.
    Why: `ask` says so, because the answer is yes.
  - `sits`: and that code is there.
    Why: it's one part of the code for the fork.
  - `c'', m'', M'', off', l', ys', path', rest_`: on the way it's in, the rest goes the same way.
    Why: behind a question there's only a smaller tree. So the proof goes on with that one, down to an answer.
  - `part 1`: the two pieces of the run make one.
    Why: the second one begins where the first one ends.
- `no`: if it's no, it jumps over the code for yes.
  Why: the jump goes exactly as far as that code is long. So it lands on the first byte of the code for no.
  - `c', path, b'`: we're at the code for no.
    Why: `ask` says so, because the answer is no.
  - `sits`: and that code is there.
    Why: it's the other part of the code for the fork.
  - `c'', m'', M'', off', l', ys', path', rest_`: on the way it's in, the rest goes the same way.
    Why: there's only a smaller tree left here too.
  - `part 1`: the two pieces of the run make one.
    Why: the second one begins where the first one ends.

Whichever way the function goes, the code goes too. `compile_def` then proves each way by itself. At each fork it has a proof for yes and one for no, and since the answer is one of the two, the claim
holds for everything that can come in. -/
theorem walk {gs : List (Got 64)} {start : Option Nat → Nat} {fns : List Fn} {F : Frame} (even : K.even (P.sp (K.get s₀.1))) (fok : F.ok P.limits = true) (v : ∀ ys, (sees P.limits F ys).Fine K x whole place n s₀)
    (short : whole.length < P.reach) (small : n < 2 ^ 31)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.Free x s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (itself : P.even ∣ start none ∧ start none < P.reach) (there : ∀ f (h : f < fns.length), P.There whole fns[f] (start (some f)))
    {g g' : Nat} {t e : Tree} {ss : List Step} (takes : Takes (Passed.words 64 x) gs g t ss g' e) {off : Nat} {l : Live} {ys : List Word} {c : T.chip.Core} {m M : Mem 64}
    (b : Between K x whole place n s₀ (sees P.limits F ys) (view l.regs gs) l.regs.length off c m M) (seen : Seen P.limits F (Passed.words 64 x) gs l ys) (le : l.regs.length ≤ P.limits.room (F.regs P.limits))
    (ok : treeOk P.limits fns.length F g l t = true)
    (gets : Gets T ⟨whole, start none⟩ fns (Passed.words 64 x) gs g ss) (true_ : AllTrue M (acts (Passed.words 64 x) gs g ss))
    (within : ∀ a ∈ acts (Passed.words 64 x) gs g ss, a.Within (Passed.memory x) (Passed.lent x))
    (sits : Sits whole (P.assemble (P.treeCode start F off g l t)) off)
    (later : ∀ f (h : f < fns.length), fns[f].far = true → off + (P.assemble (P.treeCode start F off g l t)).length ≤ start (some f) - fns[f].code.at_)
    (enough : P.Enough F gs n g l ss) :
    ∃ c' m' M' off' l' ys', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ (sees P.limits F ys') (view l'.regs gs) l'.regs.length off' c' m' M' ∧ Seen P.limits F (Passed.words 64 x) gs l' ys' ∧ After M (acts (Passed.words 64 x) gs g ss) M' ∧
      Sits whole (P.assemble (P.treeCode start F off' g' l' e)) off' ∧ treeOk P.limits fns.length F g' l' e = true ∧
      l'.regs.length ≤ P.limits.room (F.regs P.limits) := by
  obtain ⟨count, -, near, -, sizeLe, slotsLe, -, -⟩ := frame_facts fok P.stay_le
  have level : P.level (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * F.size P.limits)) := P.around.level_is (K.even_level ((v []).even even))
  have fits := (v []).fits
  dsimp only [sees] at fits
  have single (i : P.Instr) : P.assemble [i] = P.bytes i := List.append_nil _
  -- What happens at a question, for both answers.
  have ask {g off : Nat} {l : Live} {ys : List Word} {q : Cond} {yes no : Tree} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ (sees P.limits F ys) (view l.regs gs) l.regs.length off c m M)
      (seen : Seen P.limits F (Passed.words 64 x) gs l ys) (le : l.regs.length ≤ P.limits.room (F.regs P.limits)) (ok : condOk P.limits (F.regs P.limits) (F.words P.limits) l.regs.length (q.at_ P.limits F l) = true)
      (sits : Sits whole (P.assemble (P.treeCode start F off g l (.choose q yes no))) off) (off' : Nat)
      (is : ((q.holds (Passed.words 64 x) gs) ∧ off' = off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l))).length + P.skipLength) ∨
        (¬ (q.holds (Passed.words 64 x) gs) ∧ off' = off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l))).length + P.skipLength +
          (P.assemble (P.treeCode start F (off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l))).length + P.skipLength) g l yes)).length)) :
      ∃ c', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ (sees P.limits F ys) (view l.regs gs) l.regs.length off' c' m M := by
    simp only [treeCode, Chip.assemble_append, ← at_same P.limits F l q] at sits
    have long := sits.long
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits₁, sits₂⟩ := sits.split
    have evenk := Chip.assemble_even (C := P.toChip) (P.treeCode start F (off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l))).length + P.skipLength) g l yes)
    generalize hk : (P.assemble (P.treeCode start F (off + (P.assemble (P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l))).length + P.skipLength) g l yes)).length = k at *
    have kr : k < P.reach := by simp only [List.length_append, hk] at long; omega
    rw [single] at sits₂
    obtain ⟨qc, ⟨v₁, w₁, fl, means⟩, kc⟩ := cond_right count near level (q.at_ P.limits F l) (K.get c, m) b.sp le ok b.has b.got
    obtain ⟨c₁, m₁, path₁, b₁, e₁⟩ := b.pass (v ys) room (is := P.condCode (F.regs P.limits) l.regs.length (q.at_ P.limits F l)) (g' := l.regs.length) (M' := M) qc.toPasses sits₁
      (fun a h => by rw [show P.sp (K.get c) = _ from b.sp]; exact .inr (.inr (qc.looks _ h))) (fun a h => (qc.stores _ h).elim) (fun i hi => kc _ (by rw [P.rank_param _ count i hi]; omega)) (b.got.keep count le (Nat.le_refl _) kc)
      (fun a h => by rw [qc.mem]; exact b.off_ a h)
    have mem₁ : m₁ = m := (congrArg Prod.snd e₁).trans qc.mem
    subst mem₁
    rw [← (congrArg Prod.fst e₁ : K.get c₁ = _)] at fl
    obtain ⟨able, none_, does⟩ := P.skip_right (same := (q.at_ P.limits F l).isSame) kr evenk fl
    obtain ⟨mem, sp, regs, yes_, no_⟩ := does m₁
    rw [means, at_cond seen (views' l.regs gs) q ok] at yes_ no_
    have at_ : P.even ∣ off' := by
      have := Nat.dvd_add b₁.at_ (skip_even (P := P))
      rcases is with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact this
      · exact Nat.dvd_add this evenk
    obtain ⟨c₂, path₂, b₂, -⟩ := b₁.jump room (i := P.skip (q.at_ P.limits F l).isSame k) (off' := off') sits₂ at_ able none_ ⟨mem, sp, regs⟩ (by
        rcases is with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · rw [yes_ h, b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        · rw [no_ h, b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
    exact ⟨c₂, path₁.trans path₂, b₂⟩
  induction takes generalizing off l ys c m M with
  | here => exact ⟨c, m, M, off, l, ys, .here, b, seen, rfl, sits, ok, le⟩
  | @step g h rest ss g' e _ ih =>
    -- A step that does something: it's the same step for the things in the registers.
    have go (gs₁ : List (Got 64)) (vs : Views l.regs gs gs₁) (kept : Nat) (new : List Nat) (hl : (h.live l g).regs = l.regs ++ new) (hp : (h.live l g).put = l.put) (hn : new.length = kept) (hk : ∀ i (hi : i < kept), (gs₁[l.regs.length + i]?.getD default).value.full = (gs[new[i]]?.getD default).value.full)
        (lt : l.regs.length + kept ≤ P.limits.room (F.regs P.limits))
        (done : ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
          Between K x whole place n s₀ (sees P.limits F ys) gs₁ (l.regs.length + kept) (off + (P.assemble (P.stepCode start (F.regs P.limits) off l.regs.length (h.at_ P.limits F l))).length) c' m' M' ∧ (h.act (Passed.words 64 x) gs g).Does M M')
        (codeIs : ∀ off, P.treeCode start F off g l (.step h rest) = P.stepCode start (F.regs P.limits) off l.regs.length (h.at_ P.limits F l) ++
          P.treeCode start F (off + (P.assemble (P.stepCode start (F.regs P.limits) off l.regs.length (h.at_ P.limits F l))).length) (h.after g) (h.live l g) rest)
        (actsAre : acts (Passed.words 64 x) gs g (h :: ss) = h.act (Passed.words 64 x) gs g :: acts (Passed.words 64 x) gs (h.after g) ss)
        (ok' : treeOk P.limits fns.length F (h.after g) (h.live l g) rest = true) (gets' : Gets T ⟨whole, start none⟩ fns (Passed.words 64 x) gs (h.after g) ss)
        (enough' : P.Enough F gs n (h.after g) (h.live l g) ss) :
        ∃ c' m' M' off' l' ys', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
          Between K x whole place n s₀ (sees P.limits F ys') (view l'.regs gs) l'.regs.length off' c' m' M' ∧ Seen P.limits F (Passed.words 64 x) gs l' ys' ∧ After M (acts (Passed.words 64 x) gs g (h :: ss)) M' ∧
          Sits whole (P.assemble (P.treeCode start F off' g' l' e)) off' ∧ treeOk P.limits fns.length F g' l' e = true ∧
          l'.regs.length ≤ P.limits.room (F.regs P.limits) := by
      obtain ⟨c', m', M', path, b', does⟩ := done
      rw [codeIs, Chip.assemble_append] at sits later
      rw [List.length_append] at later
      rw [actsAre] at true_ within ⊢
      have len : (h.live l g).regs.length = l.regs.length + kept := by rw [hl, List.length_append, hn]
      have b'' : Between K x whole place n s₀ (sees P.limits F ys) (view (h.live l g).regs gs) (h.live l g).regs.length (off + (P.assemble (P.stepCode start (F.regs P.limits) off l.regs.length (h.at_ P.limits F l))).length) c' m' M' := by
        rw [len]
        refine b'.view fun k hk' => ?_
        rw [views' _ gs k (by omega)]
        simp only [hl]
        by_cases h₁ : k < l.regs.length
        · rw [List.getElem_append_left h₁, vs k h₁]
        · rw [List.getElem_append_right (by omega)]
          have := hk (k - l.regs.length) (by omega)
          rw [show l.regs.length + (k - l.regs.length) = k by omega] at this
          exact this.symm
      obtain ⟨c'', m'', M'', off', l', ys', path', b₃, seen₃, after, rest_⟩ := ih b'' (seen.regs hp) (by omega) ok' gets' (true_.2 _ does) (fun a ha => within a (.tail _ ha)) sits.split.2
        (fun f hf far => by have := later f hf far; omega) enough'
      exact ⟨c'', m'', M'', off', l', ys', path.trans path', b₃, seen₃, ⟨M', does, after⟩, rest_⟩
    cases h with
    | forget keep =>
      rw [treeOk, Bool.and_eq_true] at ok
      rw [treeCode, Chip.assemble_append] at sits later
      rw [List.length_append] at later
      have pk : ∀ i (h : i < keep.length), 0 + i ≤ l.regs.idxOf keep[i] ∧ l.regs.idxOf keep[i] < l.regs.length := fun i h => by
        have := List.all_eq_true.1 ok.1 (keep[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [h]))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
      have few : keep.length ≤ l.regs.length := by
        cases e : keep.length with
        | zero => omega
        | succ k => have := pk k (by omega); omega
      obtain ⟨q, v₁, k⟩ := pack_right (gs := gs) count le keep 0 (K.get c, m) pk fun i h _ => by rw [b.got i h, views' l.regs gs i h]
      have noParam (i : Nat) (hi : i < (F.regs P.limits)) (j : Nat) (hj : j < P.limits.room (F.regs P.limits)) : P.param i ≠ P.work (F.regs P.limits) j := fun e => by
        have e := congrArg (P.rank (F.regs P.limits)) e; rw [P.rank_param _ count i hi, P.rank_work _ count j hj] at e; omega
      have b₀ : Between K x whole place n s₀ (sees P.limits F ys) (view keep gs) 0 off c m M := { b with got := fun _ h => absurd h (Nat.not_lt_zero _) }
      obtain ⟨c₁, m₁, path₁, b₁, -⟩ := b₀.pass (v ys) room (g' := keep.length) (M' := M) q.toPasses sits.split.1 (fun a h => (q.looks _ h).elim) (fun a h => (q.stores _ h).elim)
        (fun i hi => k _ fun j hj _ => noParam i hi j hj) (fun i hi => by
          have := v₁ i hi; rw [Nat.zero_add] at this
          rw [views' keep gs i hi]; exact this) (fun a h => by rw [q.mem]; exact b.off_ a h)
      obtain ⟨c'', m'', M'', off', l', ys', path', rest_⟩ := ih (l := { l with regs := keep }) b₁ (seen.regs rfl) (by dsimp only; omega) ok.2 gets true_ within sits.split.2 (fun f hf far => by have := later f hf far; rw [← Nat.add_assoc] at this; exact this) enough
      exact ⟨c'', m'', M'', off', l', ys', path₁.trans path', rest_⟩
    | save k at_ =>
      simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨lt, ltAt⟩, ok⟩ := ok
      rw [treeCode, Chip.assemble_append] at sits later
      rw [List.length_append] at later
      have near_ := seen.near
      have w_ : P.r (K.get c) (P.work (F.regs P.limits) (l.regs.idxOf k)) = (gs[k]?.getD default).value.full := by
        rw [b.got _ lt, views' l.regs gs _ lt, List.getElem_idxOf lt]
      have bsp := b.sp
      have hasx := b.has
      dsimp only [sees] at bsp hasx
      obtain ⟨able, none_, stores, does⟩ := P.storeSp_right (c := K.get c) (j := F.homes P.limits + at_) (q := P.work (F.regs P.limits) (l.regs.idxOf k)) (by omega) (by rw [bsp]; exact level)
      obtain ⟨pc, sp, regs, mem⟩ := does m
      rw [bsp] at stores mem
      rw [w_] at mem
      have own (a : Word) (h : row (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * F.size P.limits) + BitVec.ofNat 64 (8 * (F.homes P.limits + at_))) 8 a) : T.Free x s₀.1 n a := by
        refine .inl ?_
        rw [K.stack]
        have := (P.sp (K.get s₀.1)).isLt; have := a.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢; omega
      have has' : P.Has (F.regs P.limits) (F.words P.limits) (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * F.size P.limits)) (ys.set (P.limits.args + (F.homes P.limits + at_)) (gs[k]?.getD default).value.full)
          (P.run (K.get c, m) [P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))]) := by
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · rw [List.getElem?_set_ne (by omega)]; exact (regs _).trans (hasx.regs i hi)
        · have all : (P.run (K.get c, m) [P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))]).2 =
            putWord m (P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * F.size P.limits) + BitVec.ofNat 64 (8 * (F.homes P.limits + at_))) (gs[k]?.getD default).value.full := mem
          rw [all]
          by_cases e : j = F.homes P.limits + at_
          · subst e
            rw [wordAt_putWord, List.getElem?_set_self (seen.long _ ltAt)]; rfl
          · rw [List.getElem?_set_ne (by omega), ← hasx.put j hj]
            refine wordAt_same fun a ha => ?_
            simp only [putWord]
            refine ite_eq_right fun h => ?_
            generalize P.sp (K.get s₀.1) - BitVec.ofNat 64 (8 * F.size P.limits) = q at *
            have := q.isLt; have := a.isLt
            simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ha; omega
      have quiet (a : Word) (h : ¬ T.Free x s₀.1 n a) : (P.run (K.get c, m) [P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))]).2 a = m a :=
        Chip.run_other fun h' => h (own a (stores a (h'.elim id False.elim)))
      obtain ⟨c₁, m₁, path₁, b₁, -⟩ := b.go room (W := sees P.limits F (ys.set (P.limits.args + (F.homes P.limits + at_)) (gs[k]?.getD default).value.full)) (g' := l.regs.length) (M' := M)
        (is := [P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))]) ⟨⟨able, pc⟩, trivial⟩ (sp.trans bsp) (fun q _ => regs q) sits.split.1
        (fun a h => h.elim (none_ a · |>.elim) False.elim) (fun a h => .inr (own a (stores a (h.elim id False.elim)))) has' (fun i hi => (regs _).trans (b.got i hi)) fun a h => (quiet a h).trans (b.off_ a h)
      obtain ⟨c'', m'', M'', off', l', ys', path', rest_⟩ := ih (l := { l with put := l.put.set at_ (some k) }) b₁ (seen.save fok P.stay_le ltAt) le ok gets true_ within sits.split.2
        (fun f hf far => by have := later f hf far; rw [← Nat.add_assoc] at this; exact this) enough
      exact ⟨c'', m'', M'', off', l', ys', path₁.trans path', rest_⟩
    | load p =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l.regs gs [gs[g]?.getD default]
      have vg : (view l.regs gs ++ [gs[g]?.getD default])[l.regs.length]?.getD default = gs[g]?.getD default := view_more l.regs gs [gs[g]?.getD default] 0
      have act : (Step.load (p.at_ P.limits F l)).act ys (view l.regs gs ++ [gs[g]?.getD default]) l.regs.length = (Step.load p).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place seen vs p o.2.1, vg]
      refine go _ vs 1 [g] rfl rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      obtain ⟨c', m', M', path, b', does⟩ := (b.view (gs' := view l.regs gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l.regs gs k h]).step (v ys) room free level (fns := fns) (.load (p.at_ P.limits F l)) nofun nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.regs.length (.load (p.at_ P.limits F l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg]; exact gets.1, trivial⟩ (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | store p v' =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have act : (Step.store (p.at_ P.limits F l) (v'.at_ P.limits F l)).act ys (view l.regs gs) l.regs.length = (Step.store p v').act (Passed.words 64 x) gs g := by
        simp only [Step.act, Num.low]; rw [at_place seen (views' l.regs gs) p o.2.1, at_eval seen (views' l.regs gs) v' o.1]
      refine go _ (views' l.regs gs) 0 [] (List.append_nil _).symm rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) le ?_ (fun _ => rfl) rfl ok.2 gets enough
      obtain ⟨c', m', M', path, b', does⟩ := b.step (v ys) room free level (fns := fns) (.store (p.at_ P.limits F l) (v'.at_ P.limits F l)) nofun nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.regs.length (.store (p.at_ P.limits F l) (v'.at_ P.limits F l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        trivial (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | loadWord p =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.wide, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l.regs gs [gs[g]?.getD default]
      have vg : (view l.regs gs ++ [gs[g]?.getD default])[l.regs.length]?.getD default = gs[g]?.getD default := view_more l.regs gs [gs[g]?.getD default] 0
      have act : (Step.loadWord (p.at_ P.limits F l)).act ys (view l.regs gs ++ [gs[g]?.getD default]) l.regs.length = (Step.loadWord p).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place seen vs p o.2.1, vg]
      refine go _ vs 1 [g] rfl rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      obtain ⟨c', m', M', path, b', does⟩ := (b.view (gs' := view l.regs gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l.regs gs k h]).step (v ys) room free level (fns := fns) (.loadWord (p.at_ P.limits F l)) nofun nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.regs.length (.loadWord (p.at_ P.limits F l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg]; exact gets.1, trivial⟩ (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | storeWord p v' =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.wide, Bool.and_eq_true] at o
      have act : (Step.storeWord (p.at_ P.limits F l) (v'.at_ P.limits F l)).act ys (view l.regs gs) l.regs.length = (Step.storeWord p v').act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place seen (views' l.regs gs) p o.2.1, at_eval seen (views' l.regs gs) v' o.1]
      refine go _ (views' l.regs gs) 0 [] (List.append_nil _).symm rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) le ?_ (fun _ => rfl) rfl ok.2 gets enough
      obtain ⟨c', m', M', path, b', does⟩ := b.step (v ys) room free level (fns := fns) (.storeWord (p.at_ P.limits F l) (v'.at_ P.limits F l)) nofun nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.regs.length (.storeWord (p.at_ P.limits F l) (v'.at_ P.limits F l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        trivial (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | note v' =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l.regs gs [gs[g]?.getD default]
      have vg : (view l.regs gs ++ [gs[g]?.getD default])[l.regs.length]?.getD default = gs[g]?.getD default := view_more l.regs gs [gs[g]?.getD default] 0
      refine go _ vs 1 [g] rfl rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      exact (b.view (gs' := view l.regs gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l.regs gs k h]).step (v ys) room free level (fns := fns) (.note (v'.at_ P.limits F l)) nofun nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.regs.length (.note (v'.at_ P.limits F l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg, at_eval seen vs v' o.2]; exact gets.1, trivial⟩ true_.1 (within _ (.head _))
    | call f args kept info =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      obtain ⟨⟨⟨⟨⟨lt0, le2⟩, lt⟩, hf⟩, few⟩, oka⟩ := o
      let more := [gs[g]?.getD default, gs[g + 1]?.getD default, gs[info]?.getD default]
      have vs := views l.regs gs more
      have v₀ : (view l.regs gs ++ more)[l.regs.length]?.getD default = gs[g]?.getD default := view_more l.regs gs more 0
      have v₁ : (view l.regs gs ++ more)[l.regs.length + 1]?.getD default = gs[g + 1]?.getD default := view_more l.regs gs more 1
      have v₂ : (view l.regs gs ++ more)[l.regs.length + 2]?.getD default = gs[info]?.getD default := view_more l.regs gs more 2
      have nums : (args.map (·.at_ P.limits F l)).map (·.eval ys (view l.regs gs ++ more)) = args.map (·.eval (Passed.words 64 x) gs) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => at_eval seen vs a (List.all_eq_true.1 oka _ (List.mem_map_of_mem ha))
      have act : (Step.call f (args.map (·.at_ P.limits F l)) kept (l.regs.length + 2)).act ys (view l.regs gs ++ more) l.regs.length = (Step.call f args kept info).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [v₂]
      have b₁ := b.view (gs' := view l.regs gs ++ more) fun k h => by rw [vs k h, views' l.regs gs k h]
      have sits₁ := (Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start (F.regs P.limits) off l.regs.length (.call f (args.map (·.at_ P.limits F l)) kept (l.regs.length + 2))) ++ _) off).split.1
      have en : P.frame F l.regs.length (args.map (·.at_ P.limits F l)) ((view l.regs gs ++ more)[l.regs.length + 2]?.getD default).stack ≤ n := by rw [v₂]; exact enough.1
      refine go _ vs kept ((List.range kept).map (g + ·)) rfl rfl (by simp) (fun i hi => ?_) lt ?_ (fun _ => rfl) rfl ok.2 gets.2 enough.2
      · simp only [List.getElem_map, List.getElem_range]
        match i, hi with
        | 0, _ => rw [Nat.add_zero, v₀]; rfl
        | 1, _ => rw [v₁]
        | i + 2, _ => omega
      cases f with
      | none =>
        obtain ⟨c', m', M', path, b', does⟩ := b₁.call (v ys) room free even (theirCode := ⟨whole, start none⟩) (begin := 0) (far := False) ⟨[], [], by simp, rfl⟩ (Nat.dvd_zero _) short small (Nat.zero_add _).symm
          itself.1 itself.2 sits₁ nofun en lt0 le2 lt few oka (by rw [nums, v₀, v₁, v₂]; exact gets.1) (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
        exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
      | some f =>
        have hf : f < fns.length := by simpa using hf
        have get : fns[f]?.getD default = fns[f] := by rw [List.getElem?_eq_getElem hf]; rfl
        have ans := gets.1
        rw [codeOf, isFar, get] at ans
        have inThere := there f hf
        have pos := tree_pos (P := P) start F rest
        obtain ⟨c', m', M', path, b', does⟩ := b₁.call (v ys) room free even inThere.2.1 inThere.2.2.1 short small (Nat.sub_add_cancel inThere.1).symm inThere.2.2.2.1 inThere.2.2.2.2 sits₁
          (far := fns[f].far = true) (fun far => by
            have := later f hf far
            have this := Nat.le_trans (Nat.le_of_eq (congrArg (off + ·) (List.length_append.symm.trans (congrArg List.length (Chip.assemble_append ..).symm)))) this
            exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pos _ _ _)) (Nat.le_of_eq (Nat.add_assoc ..))) this)
          en lt0 le2 lt few oka (by rw [nums, v₀, v₁, v₂]; exact ans) (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
        exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
  | @yes g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b seen le ok.1.1 sits _ (.inl ⟨h, rfl⟩)
    simp only [treeCode, Chip.assemble_append, List.length_append, single, P.skip_length] at sits later
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨-, sits⟩ := sits.split
    rw [List.length_append, P.skip_length, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', l', ys', path', rest_⟩ := ih b' seen le ok.1.2 gets true_ within sits (fun f hf far => by have := later f hf far; omega) enough
    exact ⟨c'', m'', M'', off', l', ys', path.trans path', rest_⟩
  | @no g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b seen le ok.1.1 sits _ (.inr ⟨h, rfl⟩)
    simp only [treeCode, Chip.assemble_append, List.length_append, single, P.skip_length] at sits later
    obtain ⟨-, sits⟩ := sits.split
    rw [List.length_append, List.length_append, P.skip_length, ← Nat.add_assoc, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', l', ys', path', rest_⟩ := ih b' seen le ok.2 gets true_ within sits (fun f hf far => by have := later f hf far; omega) enough
    exact ⟨c'', m'', M'', off', l', ys', path.trans path', rest_⟩

/-! ## Starting all over -/

theorem moves_right {n w : Nat} {base : Word} {xs : List Word} (few : n ≤ P.limits.args) (near : w ≤ 256) (level : P.level base) {gs : List (Got 64)} {had : Nat} (todo : List (Num × Nat)) (g : Nat) (s : P.Core × Mem 64) (sp : P.sp s.1 = base)
    (le : had ≤ g) (ok : movesOk P.limits n w had g todo = true) (once : (todo.map (·.2)).Nodup) (inside : ∀ v ∈ todo, v.2 < n)
    (has : P.Has n w base xs s) (got : P.HasGot n gs had s.1) (le' : had ≤ P.limits.room n) :
    P.Peeks (row base (8 * w)) s (P.moves n g todo) ∧ (∀ v ∈ todo, P.r (P.run s (P.moves n g todo)).1 (P.param v.2) = v.1.eval xs gs) ∧
      ∀ q, P.rank n q ≤ g → (∀ v ∈ todo, q ≠ P.param v.2) → P.r (P.run s (P.moves n g todo)).1 q = P.r s.1 q := by
  induction todo generalizing g s with
  | nil => exact ⟨Chip.calm_nil.peeks, nofun, fun _ _ _ => rfl⟩
  | cons v todo ih =>
    obtain ⟨a, i⟩ := v
    simp only [List.map_cons, List.nodup_cons] at once
    have hi : i < n := inside _ (.head _)
    by_cases got_ : ∃ k, a = .got k
    · obtain ⟨k, rfl⟩ := got_
      simp only [movesOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [moves]
      obtain ⟨qm, vm, km⟩ := ih g s sp le ok.2 once.2 (fun v hv => inside v (.tail _ hv)) has got
      obtain ⟨ql, l1, l2⟩ := P.move_right (a := P.work n k) (P.param_own i (by omega)) (P.run s (P.moves n g todo))
      have rk := P.rank_work _ few k (by omega)
      refine ⟨qm.append ql.peeks, fun v hv => ?_, fun q hq no => ?_⟩
      · rw [Chip.run_append]
        rcases List.mem_cons.1 hv with rfl | hv
        · refine l1.trans ((km _ (by omega) fun v hv e => ?_).trans (got k ok.1))
          have hv := inside v (.tail _ hv)
          rw [e, P.rank_param _ few v.2 hv] at rk; omega
        · refine (l2 _ (P.param_ne _ (by have := inside v (.tail _ hv); omega) _ (by omega) fun e => ?_)).trans (vm v hv)
          exact once.1 (List.mem_map.2 ⟨v, hv, e⟩)
      · rw [Chip.run_append]
        exact (l2 _ (no _ (.head _))).trans (km q hq fun v hv => no v (.tail _ hv))
    rw [movesOk] at ok
    rotate_left
    · exact fun k e => got_ ⟨k, e⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨lt, oka⟩, okm⟩ := ok
    by_cases lit : ∃ v, a = .lit v
    · obtain ⟨w, rfl⟩ := lit
      simp only [moves]
      simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at oka
      obtain ⟨qm, vm, km⟩ := ih (g + 1) s sp (by omega) okm once.2 (fun v hv => inside v (.tail _ hv)) has got
      obtain ⟨ql, l1, l2⟩ := P.num_right (P.param_own i (by omega)) oka.1 (P.run s (P.moves n (g + 1) todo))
      refine ⟨qm.append ql.peeks, fun v hv => ?_, fun q hq no => ?_⟩
      · rw [Chip.run_append]
        rcases List.mem_cons.1 hv with rfl | hv
        · exact l1
        · refine (l2 _ (P.param_ne _ (by have := inside v (.tail _ hv); omega) _ (by omega) fun e => ?_)).trans (vm v hv)
          exact once.1 (List.mem_map.2 ⟨v, hv, e⟩)
      · rw [Chip.run_append]
        exact (l2 _ (no _ (.head _))).trans (km q (by omega) fun v hv => no v (.tail _ hv))
    have split : P.moves n g ((a, i) :: todo) =
        P.code 0 n a g ++ P.move (P.work n g) (P.reg n a g) ++ P.moves n (g + 1) todo ++ P.move (P.param i) (P.work n g) := by
      rw [moves]
      · exact fun v e => lit ⟨v, e⟩
      · exact fun v e => got_ ⟨v, e⟩
    rw [split]
    have rg := P.rank_work _ few g lt
    obtain ⟨qa, va, -, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g (P.limits.room n - g) s (z := 0) (by omega) (by rw [sp]; exact BitVec.add_zero _) (by rw [sp]; exact level) le' le (by omega) oka has got
    obtain ⟨qc, c1, c2⟩ := P.move_right (a := P.reg n a g) (P.work_own _ few g lt) (P.run s (P.code 0 n a g))
    let s₂ := P.run (P.run s (P.code 0 n a g)) (P.move (P.work n g) (P.reg n a g))
    have k₂ (q : P.Reg) (hq : P.rank n q ≤ g) : P.r s₂.1 q = P.r s.1 q := (c2 q (Numbers.rank_ne few lt hq)).trans (ka q hq)
    obtain ⟨qm, vm, km⟩ := ih (g + 1) s₂ (qc.sp.trans (qa.sp.trans sp)) (by omega) okm once.2 (fun v hv => inside v (.tail _ hv)) (has.keep few (qc.mem.trans qa.mem) k₂) (got.keep few le' le k₂)
    obtain ⟨ql, l1, l2⟩ := P.move_right (a := P.work n g) (P.param_own i (by omega)) (P.run s₂ (P.moves n (g + 1) todo))
    have all : P.run s (P.code 0 n a g ++ P.move (P.work n g) (P.reg n a g) ++ P.moves n (g + 1) todo ++ P.move (P.param i) (P.work n g)) =
        P.run (P.run s₂ (P.moves n (g + 1) todo)) (P.move (P.param i) (P.work n g)) := by
      rw [Chip.run_append, Chip.run_append, Chip.run_append]
    have ne (j : Nat) (hj : j < n) : P.work n g ≠ P.param j := by
      intro e; rw [e, P.rank_param _ few j hj] at rg; omega
    refine ⟨((qa.append qc.peeks).append (by rw [Chip.run_append]; exact qm)).append (by rw [Chip.run_append, Chip.run_append]; exact ql.peeks), fun v hv => ?_, fun q hq no => ?_⟩
    · rw [all]
      rcases List.mem_cons.1 hv with rfl | hv
      · refine l1.trans ((km _ (by omega) fun v hv => ne _ (inside v (.tail _ hv))).trans (c1.trans va))
      · refine (l2 _ (P.param_ne _ (by have := inside v (.tail _ hv); omega) _ (by omega) fun e => ?_)).trans (vm v hv)
        exact once.1 (List.mem_map.2 ⟨v, hv, e⟩)
    · rw [all]
      exact (l2 _ (no _ (.head _))).trans ((km q (by omega) fun v hv => no v (.tail _ hv)).trans (k₂ q hq))

theorem mem_changed {args : List Num} {v : Num × Nat} (h : v ∈ changed args) : args[v.2]? = some v.1 ∧ v.1 ≠ .arg v.2 := by
  simp only [changed, List.mem_filter, decide_eq_true_eq] at h
  exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.1 h.1, h.2⟩

theorem changed_once (args : List Num) : ((changed args).map (·.2)).Nodup := by
  refine List.Nodup.sublist (List.filter_sublist.map _) (l₂ := args.zipIdx.map (·.2)) ?_
  rw [List.zipIdx_map_snd]; exact List.nodup_range'

/-- After that, every number of the argument is what it should be for the next time around. -/
theorem again_right {n w : Nat} {base : Word} {xs : List Word} (few : n ≤ P.limits.args) (near : w ≤ 256) (level : P.level base) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : P.Core × Mem 64) (sp : P.sp s.1 = base) (le : g ≤ P.limits.room n)
    (all : args.length = n) (ok : movesOk P.limits n w g g (changed args) = true) (has : P.Has n w base xs s) (got : P.HasGot n gs g s.1) :
    P.Peeks (row base (8 * w)) s (P.moves n g (changed args)) ∧
      ∀ i (h : i < args.length), P.r (P.run s (P.moves n g (changed args))).1 (P.param i) = args[i].eval xs gs := by
  have inside : ∀ v ∈ changed args, v.2 < n := fun v hv => all ▸ (List.getElem?_eq_some_iff.1 (mem_changed hv).1).1
  obtain ⟨q, v, k⟩ := moves_right few near level (changed args) g s sp (Nat.le_refl _) ok (changed_once args) inside has got le
  refine ⟨q, fun i hi => ?_⟩
  by_cases same : args[i] = .arg i
  · refine (k _ (by rw [P.rank_param _ few i (by omega)]; omega) fun v hv e => ?_).trans ((has.regs i (by omega)).trans ?_)
    · have ⟨at_, ne⟩ := mem_changed hv
      have : i = v.2 := Classical.byContradiction fun h => P.param_ne i (by omega) v.2 (by have := inside v hv; omega) h e
      subst this
      rw [List.getElem?_eq_getElem hi] at at_
      exact ne ((Option.some.inj at_).symm.trans same)
    · rw [same]; rfl
  · refine v (args[i], i) ?_
    simp only [changed, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_zipIdx_iff_getElem?.2 (by simp), same⟩

/-! ### The same with a frame -/

/-- A register to work in isn't one that a number of the argument came in, if that one stays where it is. -/
theorem work_param {n d i : Nat} (few : n ≤ P.limits.args) (hd : d < P.limits.room n) (hi : i < n) : P.param i ≠ P.work n d := fun e => by
  have e := congrArg (P.rank n) e
  rw [P.rank_param _ few i hi, P.rank_work _ few d hd] at e; omega

/-- Two places on the stack that aren't the same one share no box. -/
theorem places_apart {base : Word} {i j : Nat} (hi : i < 512) (hj : j < 512) (ne : i ≠ j) {a : Word} (h : row (base + BitVec.ofNat 64 (8 * i)) 8 a) : ¬ row (base + BitVec.ofNat 64 (8 * j)) 8 a := fun h' => by
  have := base.isLt; have := a.isLt
  simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h h'; omega

/-- A place on the stack is one of the first ones there. -/
theorem place_among {base : Word} {i k : Nat} (h : i < k) (small : k ≤ 512) {a : Word} (ha : row (base + BitVec.ofNat 64 (8 * i)) 8 a) : row base (8 * k) a := by
  have := base.isLt; have := a.isLt
  simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢; omega

theorem wordAt_apart {m : Mem 64} {base w : Word} {i j : Nat} (hi : i < 512) (hj : j < 512) (ne : i ≠ j) :
    wordAt (putWord m (base + BitVec.ofNat 64 (8 * j)) w) (base + BitVec.ofNat 64 (8 * i)) = wordAt m (base + BitVec.ofNat 64 (8 * i)) :=
  wordAt_same fun _ ha => ite_eq_right fun h => places_apart hi hj ne ha h

/-- To carry numbers to places further up on the stack doesn't change the ones that are still to be carried. So in the end, each one is where it should be. -/
theorem carry_right {n lo : Nat} {base : Word} (few : n ≤ P.limits.args) (level : P.level base) (small : lo ≤ 512) (ps : List (Nat × Nat)) (once : ps.Pairwise fun p q => p.2 ≠ q.2)
    (inside : ∀ p ∈ ps, p.1 < lo ∧ lo ≤ p.2 ∧ p.2 < 512) (s : P.Core × Mem 64) (sp : P.sp s.1 = base) :
    let t := P.run s (P.carry n ps)
    P.Goes s (P.carry n ps) ∧ P.sp t.1 = base ∧ (∀ q, q ≠ P.work n 0 → P.r t.1 q = P.r s.1 q) ∧ (∀ a, P.Looks s (P.carry n ps) a → row base (8 * lo) a) ∧
      (∀ a, P.Stores s (P.carry n ps) a → ∃ p ∈ ps, row (base + BitVec.ofNat 64 (8 * p.2)) 8 a) ∧
      ∀ p ∈ ps, wordAt t.2 (base + BitVec.ofNat 64 (8 * p.2)) = wordAt s.2 (base + BitVec.ofNat 64 (8 * p.1)) := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, sp, fun _ _ => rfl, nofun, nofun, nofun⟩
  | cons p ps ih =>
    obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi, hi'⟩ := inside _ (.head _)
    dsimp only at hj hi hi'
    rw [List.pairwise_cons] at once
    obtain ⟨a₁, n₁, l₁, d₁⟩ := P.loadSp_right (d := P.work n 0) (j := j) (c := s.1) (P.work_own _ few 0 (P.stay_room n)) (by omega) (by rw [sp]; exact level)
    obtain ⟨pc₁, sp₁, v₁, k₁⟩ := d₁ s.2
    have m₁ : (P.exec s.1 s.2 (P.loadSp (P.work n 0) j)).2 = s.2 := funext fun a => P.exec_other (n₁ a)
    obtain ⟨a₂, n₂, l₂, d₂⟩ := P.storeSp_right (j := i) (q := P.work n 0) (c := (P.exec s.1 s.2 (P.loadSp (P.work n 0) j)).1) hi' (by rw [sp₁, sp]; exact level)
    obtain ⟨pc₂, sp₂, k₂, m₂⟩ := d₂ (P.exec s.1 s.2 (P.loadSp (P.work n 0) j)).2
    rw [sp₁, sp] at l₂ m₂ sp₂
    rw [sp] at l₁ v₁
    rw [m₁, v₁] at m₂
    let u := P.run s [P.loadSp (P.work n 0) j, P.storeSp i (P.work n 0)]
    have um : u.2 = putWord s.2 (base + BitVec.ofNat 64 (8 * i)) (wordAt s.2 (base + BitVec.ofNat 64 (8 * j))) := by
      show (P.exec (P.exec s.1 s.2 (P.loadSp (P.work n 0) j)).1 (P.exec s.1 s.2 (P.loadSp (P.work n 0) j)).2 _).2 = _
      rw [m₁]; exact m₂
    obtain ⟨g, sp₃, k₃, l₃, w₃, v₃⟩ := ih once.2 (fun p hp => inside p (.tail _ hp)) u sp₂
    have is : P.carry n ((j, i) :: ps) = [P.loadSp (P.work n 0) j, P.storeSp i (P.work n 0)] ++ P.carry n ps := rfl
    dsimp only
    rw [is, Chip.run_append]
    refine ⟨(Chip.goes_append ..).2 ⟨⟨⟨a₁, pc₁⟩, ⟨a₂, pc₂⟩, trivial⟩, g⟩, sp₃, fun q hq => (k₃ q hq).trans ((k₂ q).trans (k₁ q hq)), fun a h => ?_, fun a h => ?_, fun p hp => ?_⟩
    · rcases (Chip.looks_append ..).1 h with (h | h | h) | h
      · exact place_among hj small (l₁ a h)
      · exact (n₂ a h).elim
      · exact h.elim
      · exact l₃ a h
    · rcases (Chip.stores_append ..).1 h with (h | h | h) | h
      · exact (n₁ a h).elim
      · exact ⟨_, .head _, l₂ a h⟩
      · exact h.elim
      · obtain ⟨p, hp, h⟩ := w₃ a h; exact ⟨p, .tail _ hp, h⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · refine (wordAt_same fun a ha => Chip.run_other fun h => ?_).trans ((congrArg (wordAt · _) um).trans (wordAt_putWord ..))
        obtain ⟨p, hp, h⟩ := w₃ a h
        exact places_apart hi' (inside p (.tail _ hp)).2.2 (once.1 p hp) ha h
      · obtain ⟨h₁, h₂, -⟩ := inside p (.tail _ hp)
        refine (v₃ p hp).trans ?_
        rw [um]; exact wordAt_apart (by omega) hi' (by omega)

/-- To fetch numbers from the stack changes nothing there. -/
theorem fetch_right {base : Word} (level : P.level base) (ps : List (Nat × Nat)) (once : ps.Pairwise fun p q => p.2 ≠ q.2)
    (inside : ∀ p ∈ ps, p.1 < 512 ∧ p.2 < P.limits.args) (s : P.Core × Mem 64) (sp : P.sp s.1 = base) :
    let t := P.run s (P.fetch ps)
    P.Goes s (P.fetch ps) ∧ P.sp t.1 = base ∧ (∀ q, (∀ p ∈ ps, q ≠ P.param p.2) → P.r t.1 q = P.r s.1 q) ∧ (∀ a, P.Looks s (P.fetch ps) a → ∃ p ∈ ps, row (base + BitVec.ofNat 64 (8 * p.1)) 8 a) ∧
      (∀ a, ¬ P.Stores s (P.fetch ps) a) ∧ ∀ p ∈ ps, P.r t.1 (P.param p.2) = wordAt s.2 (base + BitVec.ofNat 64 (8 * p.1)) := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, sp, fun _ _ => rfl, nofun, fun _ => id, nofun⟩
  | cons p ps ih =>
    obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi⟩ := inside _ (.head _)
    dsimp only at hj hi
    rw [List.pairwise_cons] at once
    obtain ⟨a₁, n₁, l₁, d₁⟩ := P.loadSp_right (d := P.param i) (j := j) (c := s.1) (P.param_own i hi) hj (by rw [sp]; exact level)
    obtain ⟨pc₁, sp₁, v₁, k₁⟩ := d₁ s.2
    have m₁ : (P.exec s.1 s.2 (P.loadSp (P.param i) j)).2 = s.2 := funext fun a => P.exec_other (n₁ a)
    rw [sp] at l₁ v₁ sp₁
    let u := P.run s [P.loadSp (P.param i) j]
    have um : u.2 = s.2 := m₁
    obtain ⟨g, sp₃, k₃, l₃, w₃, v₃⟩ := ih once.2 (fun p hp => inside p (.tail _ hp)) u sp₁
    have is : P.fetch ((j, i) :: ps) = [P.loadSp (P.param i) j] ++ P.fetch ps := rfl
    dsimp only
    rw [is, Chip.run_append]
    refine ⟨(Chip.goes_append ..).2 ⟨⟨⟨a₁, pc₁⟩, trivial⟩, g⟩, sp₃, fun q hq => (k₃ q fun p hp => hq p (.tail _ hp)).trans (k₁ q (hq _ (.head _))), fun a h => ?_, fun a h => ?_, fun p hp => ?_⟩
    · rcases (Chip.looks_append ..).1 h with (h | h) | h
      · exact ⟨_, .head _, l₁ a h⟩
      · exact h.elim
      · obtain ⟨p, hp, h⟩ := l₃ a h; exact ⟨p, .tail _ hp, h⟩
    · rcases (Chip.stores_append ..).1 h with (h | h) | h
      · exact n₁ a h
      · exact h
      · exact w₃ a h
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact (k₃ _ fun p hp => P.param_ne _ hi _ (inside p (.tail _ hp)).2 (once.1 p hp)).trans v₁
      · rw [← um]; exact v₃ p hp

/-- At the end, the function gives its part of the stack back. -/
theorem raise_right (F : Frame) (small : F.size P.limits < 512) (s : P.Core × Mem 64) : let t := P.run s (P.raise F)
    P.Goes s (P.raise F) ∧ (∀ a, ¬ P.Looks s (P.raise F) a) ∧ (∀ a, ¬ P.Stores s (P.raise F) a) ∧ t.2 = s.2 ∧ P.sp t.1 = P.sp s.1 + BitVec.ofNat 64 (8 * F.size P.limits) ∧
      ∀ q, P.Own q ∨ q ∈ P.theirs → P.r t.1 q = P.r s.1 q := by
  dsimp only; unfold raise; split
  · next h => rw [h]; exact ⟨trivial, fun _ => id, fun _ => id, rfl, (BitVec.add_zero _).symm, fun _ _ => rfl⟩
  · obtain ⟨able, l, w, does⟩ := P.up_right (k := F.size P.limits) (c := s.1) small
    obtain ⟨pc, sp, k⟩ := does s.2
    exact ⟨⟨⟨able, pc⟩, trivial⟩, fun a h => h.elim (l a) id, fun a h => h.elim (w a) id, funext fun a => P.exec_other (w a), sp, k⟩

/-- At the start, it takes that part, and puts the numbers there that don't stay in registers. -/
theorem enter_right {F : Frame} (fok : F.ok P.limits = true) (s : P.Core × Mem 64) {base : Word} (is : P.sp s.1 - BitVec.ofNat 64 (8 * F.size P.limits) = base) (level : P.level base) :
    let t := P.run s (P.enter F)
    P.Goes s (P.enter F) ∧ P.sp t.1 = base ∧ (∀ q, P.Own q ∨ q ∈ P.theirs → P.r t.1 q = P.r s.1 q) ∧ (∀ a, ¬ P.Looks s (P.enter F) a) ∧
      (∀ a, P.Stores s (P.enter F) a → row base (8 * F.homes P.limits) a) ∧
      ∀ j < F.homes P.limits, wordAt t.2 (base + BitVec.ofNat 64 (8 * j)) = P.r s.1 (P.param (F.regs P.limits + j)) := by
  obtain ⟨count, -, near, -, sizeLe, slotsLe, -, -⟩ := frame_facts fok P.stay_le
  -- First the stack pointer.
  have first : let t := P.run s (P.lower F)
      P.Goes s (P.lower F) ∧ (∀ a, ¬ P.Looks s (P.lower F) a) ∧ (∀ a, ¬ P.Stores s (P.lower F) a) ∧ P.sp t.1 = base ∧ ∀ q, P.Own q ∨ q ∈ P.theirs → P.r t.1 q = P.r s.1 q := by
    dsimp only; unfold lower; split
    · next h => rw [h] at is; exact ⟨trivial, fun _ => id, fun _ => id, (BitVec.sub_zero _).symm.trans is, fun _ _ => rfl⟩
    · obtain ⟨able, l, w, does⟩ := P.down_right (k := F.size P.limits) (c := s.1) (by omega)
      obtain ⟨pc, sp, k⟩ := does s.2
      exact ⟨⟨⟨able, pc⟩, trivial⟩, fun a h => h.elim (l a) id, fun a h => h.elim (w a) id, sp.trans is, k⟩
  obtain ⟨g₁, l₁, w₁, sp₁, k₁⟩ := first
  have own (j : Nat) (hj : j < F.homes P.limits) : P.Own (P.param (F.regs P.limits + j)) := P.param_own _ (by
    revert hj; unfold Frame.homes Frame.regs; split <;> omega)
  have few : F.homes P.limits < 512 := by omega
  generalize hu : P.run s (P.lower F) = u at *
  -- And then one number after the other.
  have settled (k : Nat) (hk : k ≤ F.homes P.limits) : let t := P.run u (P.settle (F.regs P.limits) (List.range k))
      P.Goes u (P.settle (F.regs P.limits) (List.range k)) ∧ P.sp t.1 = base ∧ (∀ q, P.r t.1 q = P.r u.1 q) ∧ (∀ a, ¬ P.Looks u (P.settle (F.regs P.limits) (List.range k)) a) ∧
        (∀ a, P.Stores u (P.settle (F.regs P.limits) (List.range k)) a → row base (8 * k) a) ∧
        ∀ j < k, wordAt t.2 (base + BitVec.ofNat 64 (8 * j)) = P.r u.1 (P.param (F.regs P.limits + j)) := by
    induction k with
    | zero => exact ⟨trivial, sp₁, fun _ => rfl, fun _ => id, fun _ h => h.elim, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨g, sp, r, l, w, v⟩ := ih (by omega)
      have is : P.settle (F.regs P.limits) (List.range (k + 1)) = P.settle (F.regs P.limits) (List.range k) ++ [P.storeSp k (P.param (F.regs P.limits + k))] := by
        rw [List.range_succ]; exact List.map_append
      dsimp only
      rw [is, Chip.run_append]
      obtain ⟨t, ht⟩ : ∃ t, t = P.run u (P.settle (F.regs P.limits) (List.range k)) := ⟨_, rfl⟩
      rw [← ht] at sp r v ⊢
      obtain ⟨a₂, n₂, l₂, d₂⟩ := P.storeSp_right (j := k) (q := P.param (F.regs P.limits + k)) (c := t.1) (by omega) (by rw [sp]; exact level)
      obtain ⟨pc₂, sp₂, k₂, m₂⟩ := d₂ t.2
      rw [sp] at l₂ m₂ sp₂
      rw [r] at m₂
      refine ⟨(Chip.goes_append ..).2 ⟨g, ?_⟩, sp₂, fun q => (k₂ q).trans (r q), fun a h => ?_, fun a h => ?_, fun j hj => ?_⟩
      · rw [← ht]; exact ⟨⟨a₂, pc₂⟩, trivial⟩
      · rcases (Chip.looks_append ..).1 h with h | h | h
        · exact l a h
        · rw [← ht] at h; exact n₂ a h
        · exact h
      · rcases (Chip.stores_append ..).1 h with h | h | h
        · have := w a h; unfold row at *; omega
        · rw [← ht] at h; exact place_among (Nat.lt_succ_self k) (by omega) (l₂ a h)
        · exact h.elim
      · refine (congrArg (wordAt · _) (show (P.run t [_]).2 = _ from m₂)).trans ?_
        by_cases e : j = k
        · subst e; exact wordAt_putWord ..
        · rw [wordAt_apart (by omega) (by omega) e]; exact v j (by omega)
  obtain ⟨g₂, sp₂, r₂, l₂, w₂, v₂⟩ := settled _ (Nat.le_refl _)
  dsimp only
  rw [enter, Chip.run_append, hu]
  refine ⟨(Chip.goes_append ..).2 ⟨g₁, by rw [hu]; exact g₂⟩, sp₂, fun q hq => (r₂ q).trans (k₁ q hq), fun a h => ?_, fun a h => ?_, fun j hj => (v₂ j hj).trans (k₁ _ (.inl (own j hj)))⟩
  · rw [Chip.looks_append, hu] at h; exact h.elim (l₁ a) (l₂ a)
  · rw [Chip.stores_append, hu] at h; exact h.elim (fun h => (w₁ a h).elim) (w₂ a)

/-- The numbers that came on the stack are where the caller put them. -/
theorem home_is {F : Frame} (fok : F.ok P.limits = true) {sp₀ base : Word} (is : sp₀ - BitVec.ofNat 64 (8 * F.size P.limits) = base) {i : Nat} (h : i < F.count) (h' : P.limits.args ≤ i) :
    base + BitVec.ofNat 64 (8 * F.home P.limits i) = sp₀ + BitVec.ofNat 64 P.calls.slip + BitVec.ofNat 64 (8 * (i - P.limits.args)) := by
  obtain ⟨-, -, near, -, sizeLe, -, -, high⟩ := frame_facts fok P.stay_le
  have := high i h h'
  rw [← is, this.1, P.above_is]
  apply BitVec.eq_of_toNat_eq
  have := sp₀.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- In a list with places, everything has a place of its own. -/
theorem places_once {β : Type} (l : List β) : l.zipIdx.Pairwise fun p q => p.2 ≠ q.2 :=
  List.pairwise_map.1 (by rw [List.zipIdx_map_snd]; exact List.nodup_range' : (l.zipIdx.map (·.2)).Nodup)

/-- **English:** once the code has put away everything for the next time around, each number is where a caller would put it, and the function's part of the stack is given back. -/
theorem leave_right {F : Frame} (fok : F.ok P.limits = true) {sp₀ base : Word} (is : sp₀ - BitVec.ofNat 64 (8 * F.size P.limits) = base) (level : P.level base) {ys : List Word} {gs : List (Got 64)}
    {l : Live} (le : l.regs.length ≤ P.limits.room (F.regs P.limits)) {f g : Nat} (args : List Num) (ok : treeOk P.limits f F g l (.again args) = true) (s : P.Core × Mem 64) (sp : P.sp s.1 = base)
    (has : P.Has (F.regs P.limits) (F.words P.limits) base ys s) (got : P.HasGot (F.regs P.limits) gs l.regs.length s.1) :
    let new := args.map (·.at_ P.limits F l)
    let t := P.run s (P.startOver F l args)
    P.Goes s (P.startOver F l args) ∧ P.sp t.1 = sp₀ ∧ (∀ q ∈ P.theirs, P.r t.1 q = P.r s.1 q) ∧ (∀ a, P.Looks s (P.startOver F l args) a → row base (8 * F.words P.limits) a) ∧
      (∀ a, P.Stores s (P.startOver F l args) a → row (sp₀ + BitVec.ofNat 64 P.calls.slip) (8 * (F.count - P.limits.args)) a) ∧
      ∀ i (h : i < new.length), (i < P.limits.args → P.r t.1 (P.param i) = new[i].eval ys gs) ∧
        (P.limits.args ≤ i → wordAt t.2 (sp₀ + BitVec.ofNat 64 P.calls.slip + BitVec.ofNat 64 (8 * (i - P.limits.args))) = new[i].eval ys gs) := by
  obtain ⟨count, countLe, near, -, sizeLe, slotsLe, low, high⟩ := frame_facts fok P.stay_le
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨len, ok⟩ := ok
  have len : (args.map (·.at_ P.limits F l)).length = F.count := by rw [List.length_map]; exact len
  dsimp only
  unfold startOver
  dsimp only
  generalize args.map (·.at_ P.limits F l) = new at *
  cases slots : F.slots with
  | none =>
    rw [slots] at ok
    dsimp only at ok ⊢
    have size : F.size P.limits = 0 := by simp only [Frame.size, slots]
    have regs : F.regs P.limits = F.count := by simp only [Frame.regs, slots]
    rw [size] at is
    have is : sp₀ = base := (BitVec.sub_zero _).symm.trans is
    obtain ⟨q, v⟩ := again_right count near level new s sp le (by rw [len, regs]) ok has got
    exact ⟨q.goes, q.sp.trans (sp.trans is.symm), q.kept, q.looks, fun a h => (q.stores a h).elim, fun i h => ⟨fun _ => v i h, fun h' => by omega⟩⟩
  | some k =>
    rw [slots] at ok
    dsimp only at ok ⊢
    have place (i : Nat) (h : i < new.length) : new[i] = F.argAt P.limits i ∨ ∃ j < F.size P.limits, new[i] = .arg (P.limits.args + j) := by
      have := List.all_eq_true.1 ok (new[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [h]))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      refine this.imp id fun h => ?_
      split at h
      · next j e => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨j - P.limits.args, by omega, by rw [e]; congr 1; omega⟩
      · cases h
    have where_ (i : Nat) (h : i < F.count) (h' : P.limits.args ≤ i) := home_is (P := P) fok is h h'
    have value {j : Nat} (h : j < F.words P.limits) : (Num.arg (P.limits.args + j)).eval ys gs = wordAt s.2 (base + BitVec.ofNat 64 (8 * j)) := (has.put j h).symm
    have behindIs {p : Nat × Nat} (h : p ∈ F.behind P.limits new) : ∃ i, ∃ h : i < new.length, P.limits.args ≤ i ∧ new[i] ≠ F.argAt P.limits i ∧ p = (placeOf P.limits new[i], F.home P.limits i) := by
      simp only [Frame.behind, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.exists] at h
      obtain ⟨a, i, ⟨h, h', ne⟩, rfl⟩ := h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)
      dsimp only at hi e
      exact ⟨i, hi, h', by rw [e]; exact ne, by rw [e]⟩
    have frontIs {p : Nat × Nat} (h : p ∈ Frame.front P.limits new) : ∃ i, ∃ h : i < new.length, i < P.limits.args ∧ new[i] ≠ .arg i ∧ p = (placeOf P.limits new[i], i) := by
      simp only [Frame.front, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.exists] at h
      obtain ⟨a, i, ⟨h, h', ne⟩, rfl⟩ := h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)
      dsimp only at hi e
      exact ⟨i, hi, h', by rw [e]; exact ne, by rw [e]⟩
    -- What has to move is somewhere in the function's own part of the stack.
    have from_ (i : Nat) (h : i < new.length) (moves : if P.limits.args ≤ i then new[i] ≠ F.argAt P.limits i else new[i] ≠ .arg i) :
        ∃ j < F.size P.limits, new[i] = .arg (P.limits.args + j) := by
      rcases place i h with e | e
      · split at moves
        · exact (moves e).elim
        · have : F.argAt P.limits i = .arg (P.limits.args + F.home P.limits i) := by
            unfold Frame.argAt at e ⊢
            split
            · next h' => rw [ite_eq_left h'] at e; exact (moves e).elim
            · rw [ite_eq_left (by omega)]
          have h' : F.regs P.limits ≤ i := Nat.le_of_not_lt fun h' => moves (by rw [e, Frame.argAt, ite_eq_left h'])
          exact ⟨_, by have := low i (by omega) h' (by omega); omega, e.trans this⟩
      · exact e
    have placeIs (j : Nat) : placeOf P.limits (.arg (P.limits.args + j)) = j := Nat.add_sub_cancel_left ..
    have once : (F.behind P.limits new).Pairwise fun p q => p.2 ≠ q.2 := by
      refine List.pairwise_map.2 (((places_once new).filter _).imp_of_mem fun {p q} hp hq ne => ?_)
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp hq
      have lp := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp.1)).1
      have lq := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq.1)).1
      have := (high p.2 (by omega) hp.2.1).1; have := (high q.2 (by omega) hq.2.1).1
      dsimp only; omega
    have once' : (Frame.front P.limits new).Pairwise fun p q => p.2 ≠ q.2 := List.pairwise_map.2 (((places_once new).filter _).imp fun h => h)
    obtain ⟨g₁, sp₁, k₁, l₁, w₁, v₁⟩ := carry_right (lo := F.size P.limits) count level (by omega) (F.behind P.limits new) once (fun p hp => by
      obtain ⟨i, hi, h', ne, rfl⟩ := behindIs hp
      obtain ⟨j, hj, e⟩ := from_ i hi (by rw [ite_eq_left h']; exact ne)
      have := high i (by omega) h'
      dsimp only; rw [e, placeIs]; omega) s sp
    -- The places that nobody writes to.
    have still (j : Nat) (hj : j < F.words P.limits) (h : ∀ i, (hi : i < new.length) → P.limits.args ≤ i → new[i] ≠ F.argAt P.limits i → j ≠ F.home P.limits i) :
        wordAt (P.run s (P.carry (F.regs P.limits) (F.behind P.limits new))).2 (base + BitVec.ofNat 64 (8 * j)) = wordAt s.2 (base + BitVec.ofNat 64 (8 * j)) := by
      refine wordAt_same fun a ha => Chip.run_other fun h' => ?_
      obtain ⟨p, hp, h'⟩ := w₁ a h'
      obtain ⟨i, hi, h'', ne, rfl⟩ := behindIs hp
      exact places_apart (by omega) (by have := high i (by omega) h''; omega) (h i hi h'' ne) ha h'
    simp only [Chip.goes_append, Chip.looks_append, Chip.stores_append, Chip.run_append]
    generalize P.run s (P.carry (F.regs P.limits) (F.behind P.limits new)) = u at *
    obtain ⟨g₂, sp₂, k₂, l₂, w₂, v₂⟩ := fetch_right level (Frame.front P.limits new) once' (fun p hp => by
      obtain ⟨i, hi, h', ne, rfl⟩ := frontIs hp
      obtain ⟨j, hj, e⟩ := from_ i hi (by rw [ite_eq_right (by omega)]; exact ne)
      dsimp only; rw [e, placeIs]; omega) u sp₁
    have um : (P.run u (P.fetch (Frame.front P.limits new))).2 = u.2 := funext fun a => Chip.run_other (w₂ a)
    generalize P.run u (P.fetch (Frame.front P.limits new)) = u₂ at *
    obtain ⟨g₃, l₃, w₃, m₃, sp₃, k₃⟩ := raise_right F (by omega) u₂
    generalize P.run u₂ (P.raise F) = t at *
    refine ⟨⟨⟨g₁, g₂⟩, g₃⟩, ?_, fun q hq => ?_, fun a h => ?_, fun a h => ?_, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [sp₃, sp₂, ← is]; exact BitVec.sub_add_cancel ..
    · refine (k₃ q (.inr hq)).trans ((k₂ q fun p hp e => ?_).trans (k₁ q fun e => ?_))
      · obtain ⟨i, hi, h', ne, rfl⟩ := frontIs hp
        exact P.own_theirs (P.param_own i h') (e ▸ hq)
      · exact P.own_theirs (P.work_own _ count 0 (P.stay_room _)) (e ▸ hq)
    · rcases h with (h | h) | h
      · have := l₁ a h; unfold row at *; omega
      · obtain ⟨p, hp, h⟩ := l₂ a h
        obtain ⟨i, hi, h', ne, rfl⟩ := frontIs hp
        obtain ⟨j, hj, e⟩ := from_ i hi (by rw [ite_eq_right (by omega)]; exact ne)
        dsimp only at h; rw [e, placeIs] at h
        exact place_among (by omega) (by omega) h
      · exact (l₃ a h).elim
    · rcases h with (h | h) | h
      · obtain ⟨p, hp, h⟩ := w₁ a h
        obtain ⟨i, hi, h', ne, rfl⟩ := behindIs hp
        dsimp only at h; rw [where_ i (by omega) h'] at h
        have : F.count - P.limits.args ≤ F.words P.limits := by simp only [Frame.words, slots]; omega
        exact place_among (by omega) (by omega) h
      · exact (w₂ a h).elim
      · exact (w₃ a h).elim
    · rw [k₃ _ (.inl (P.param_own i h))]
      by_cases e : new[i] = .arg i
      · have h' : i < F.regs P.limits := by
          rcases place i hi with e' | ⟨j, _, e'⟩
          · refine Classical.byContradiction fun h' => ?_
            rw [e, Frame.argAt, ite_eq_right h', ite_eq_left (by omega)] at e'
            injection e' with e'; omega
          · rw [e] at e'; injection e' with e'; omega
        refine (k₂ _ fun p hp e' => ?_).trans ((k₁ _ (work_param count (P.stay_room _) h')).trans ((has.regs i h').trans (by rw [e]; rfl)))
        obtain ⟨i', hi', h'', ne, rfl⟩ := frontIs hp
        have : i = i' := Classical.byContradiction fun h₃ => P.param_ne i h i' h'' h₃ e'
        subst this; exact ne e
      · obtain ⟨j, hj, e'⟩ := from_ i hi (by rw [ite_eq_right (by omega)]; exact e)
        have := v₂ (placeOf P.limits new[i], i) (by
          simp only [Frame.front, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.exists]
          exact ⟨_, i, ⟨List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), h, e⟩, rfl⟩)
        dsimp only at this
        rw [this, e', placeIs, value (by omega)]
        exact still j (by omega) fun i' hi' h' _ => by have := high i' (by omega) h'; omega
    · rw [m₃, um, ← where_ i (by omega) h]
      by_cases e : new[i] = F.argAt P.limits i
      · rw [e, Frame.argAt, ite_eq_right (by omega), ite_eq_left (by omega), value (high i (by omega) h).2]
        exact still _ (high i (by omega) h).2 fun i' hi' h' ne e' => by
          have := (high i' (by omega) h').1; have := (high i (by omega) h).1
          have : i = i' := by omega
          subst this; exact ne e
      · obtain ⟨j, hj, e'⟩ := from_ i hi (by rw [ite_eq_left h]; exact e)
        refine (v₁ (placeOf P.limits new[i], F.home P.limits i) ?_).trans ?_
        · simp only [Frame.behind, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.exists]
          exact ⟨_, i, ⟨List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), h, e⟩, rfl⟩
        · dsimp only; rw [e', placeIs, value (by omega)]

/-! ## The whole function -/

/-- Every number of an answer fits in the registers. -/
theorem answer_ok {L : Limits} {n w g : Nat} {answer : List Num} (ok : answerOk L n w g answer = true) : ∀ a ∈ answer, ∃ room, a.ok L n w g room = true := by
  unfold answerOk at ok
  split at ok
  · intro a ha; rw [List.mem_singleton.1 ha]; exact ⟨_, ok⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, ok.1⟩
    · exact ⟨0, by simpa [Num.ok] using ok.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, ok.1⟩
    · exact ⟨1, by simpa [Num.ok] using ok.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, ok.1.2⟩
    · exact ⟨_, ok.2⟩
  · nofun
  · cases ok
theorem moves_ok {L : Limits} {n w had : Nat} {todo : List (Num × Nat)} : ∀ {g : Nat}, movesOk L n w had g todo = true → ∀ v ∈ todo, ∃ room, v.1.ok L n w had room = true := by
  induction todo with
  | nil => nofun
  | cons v todo ih =>
    intro g ok u hu
    by_cases got_ : ∃ k i, v = (.got k, i)
    · obtain ⟨k, i, rfl⟩ := got_
      simp only [movesOk, Bool.and_eq_true] at ok
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨0, ok.1⟩
      · exact ih ok.2 u hu
    rw [movesOk] at ok
    rotate_left
    · exact fun k e => got_ ⟨k, v.2, Prod.ext e rfl⟩
    simp only [Bool.and_eq_true] at ok
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨_, ok.1.2⟩
    · exact ih ok.2 u hu

/-- And so does every number for the next time around. -/
theorem new_ok {F : Frame} (fok : F.ok P.limits = true) {f g : Nat} {l : Live} {args : List Num} (ok : treeOk P.limits f F g l (.again args) = true) :
    ∀ a ∈ args, ∃ room, (a.at_ P.limits F l).ok P.limits (F.regs P.limits) (F.words P.limits) l.regs.length room = true := by
  obtain ⟨-, -, -, -, sizeLe, slotsLe, low, high⟩ := frame_facts fok P.stay_le
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨len, ok⟩ := ok
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have mem : (args[i].at_ P.limits F l, i) ∈ (args.map (·.at_ P.limits F l)).zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hi])
  cases slots : F.slots with
  | none =>
    rw [slots] at ok
    have regs : F.regs P.limits = F.count := by simp only [Frame.regs, slots]
    by_cases h : args[i].at_ P.limits F l = .arg i
    · exact ⟨0, by rw [h]; simp only [Num.ok, Bool.or_eq_true, decide_eq_true_eq]; exact .inl (by omega)⟩
    · exact moves_ok ok (_, i) (by simp only [changed, List.mem_filter, decide_eq_true_eq]; exact ⟨mem, h⟩)
  | some k =>
    rw [slots] at ok
    have := List.all_eq_true.1 ok _ mem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    refine ⟨1, ?_⟩
    rcases this with e | h
    · rw [e]; unfold Frame.argAt
      split
      · next h => simp only [Num.ok, Bool.or_eq_true, decide_eq_true_eq]; exact .inl h
      · next h =>
        rw [ite_eq_left (by omega)]
        simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases h' : i < P.limits.args
        · have := low i (by omega) (by omega) h'; omega
        · have := high i (by omega) (by omega); omega
    · split at h
      · next j e =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [e]; simp only [Num.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      · cases h

/-- If the stack is enough for the steps, it's enough for the function's own part. -/
theorem Enough.keeps {F : Frame} {gs : List (Got 64)} {stack : Nat} {ss : List Step} : ∀ {g : Nat} {l : Live}, P.Enough F gs stack g l ss → P.keeps F ≤ stack := by
  induction ss with
  | nil => exact fun h => h
  | cons s ss ih =>
    intro g l h
    cases s with
    | call f args kept info => exact Nat.le_trans (Nat.le_add_right ..) h.1
    | _ => exact ih h

/-- What the command in `Compile.lean` has to know about one way through a function, and all that it has to know: which steps that takes, what they do with
memory, what the function got on the way, and that the stack is enough. -/
structure Way (P : Pieces) (T : Target 64) (p : Whole) {α : Type} [Passed α] (x : α) (gs : List (Got 64)) (n : Nat) (ws : List (Act 64)) (g : Nat) (e : Tree) : Prop where
  steps : ∃ ss, Takes (Passed.words 64 x) gs 0 p.tree ss g e ∧ acts (Passed.words 64 x) gs 0 ss = ws ∧ Gets T p.entry p.fns (Passed.words 64 x) gs 0 ss ∧
    P.Enough p.frame gs n 0 p.frame.start ss
  count : (Passed.words 64 x).length = p.frame.count
  ok : P.ok p = true
  placed : P.Placed p
  small : n < 2 ^ 31

theorem Way.of {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} (ss : List Step) {g : Nat} {e : Tree} (takes : Takes (Passed.words 64 x) gs 0 p.tree ss g e)
    (acted : acts (Passed.words 64 x) gs 0 ss = ws) (gets : Gets T p.entry p.fns (Passed.words 64 x) gs 0 ss) (enough : P.Enough p.frame gs n 0 p.frame.start ss)
    (count : (Passed.words 64 x).length = p.frame.count) (ready : P.ok p = true ∧ P.Placed p) (small : n < 2 ^ 31) : Way P T p x gs n ws g e :=
  ⟨⟨ss, takes, acted, gets, enough⟩, count, ready.1, ready.2, small⟩

theorem Way.rooms (K : Speaks P.toChip P.calls T) {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (_ : Way P T p x gs n ws g e) {place back : Word} {s : T.chip.S}
    (call : Enters T p.entry place back x s n) : Rooms T p.bytes place (Mine x n s) (Loan x p.bytes place s) :=
  have runs (a : Word) (h : T.Runs a) : T.slip s.1 a := (K.slip _ a).2 (.inr h)
  ⟨⟨fun _ h => .inl h, fun a h => h.elim (fun h => mt K.row.2 (call.apart a h).1) fun h => mt K.row.2 (call.room a h).1⟩,
    fun a h => .inr (.inr (runs a h)), fun a h h' => h.elim (fun h => (call.apart a h).2.2 (runs a h')) fun h => (call.room a h).2.2.1 (runs a h')⟩

/-- What the function finds at the start, in registers and on its part of the stack. -/
def found (P : Pieces) (F : Frame) (xs : List Word) (base : Word) (m : Mem 64) : List Word :=
  (List.range (P.limits.args + F.words P.limits)).map fun i => if i < P.limits.args then xs[i]?.getD 0 else wordAt m (base + BitVec.ofNat 64 (8 * (i - P.limits.args)))

/-- A frame has the function's own part, the place to go back to, and the numbers that came on the stack. -/
theorem words_le (F : Frame) : F.words P.limits ≤ F.size P.limits + P.limits.above + (F.count - P.limits.args) := by unfold Frame.words; split <;> omega

/-- From the call to the last thing that the function does. -/
theorem Way.arrive (K : Speaks P.toChip P.calls T) {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (w : Way P T p x gs n ws g e)
    {place back : Word} {s : T.chip.S} (call : Enters T p.entry place back x s n) (true_ : AllTrue s.2 ws)
    (within : ∀ a ∈ ws, a.Within (Passed.memory x) (Passed.lent x)) :
    ∃ c m M off l ys, Path T (Zone T place p.bytes.length) (Mine x n s) (Loan x p.bytes place s) s (c, m) ∧
      Between K x p.bytes place n s (sees P.limits p.frame ys) (view l.regs gs) l.regs.length off c m M ∧ Seen P.limits p.frame (Passed.words 64 x) gs l ys ∧
      After s.2 ws M ∧ Sits p.bytes (P.assemble (P.treeCode p.start p.frame off g l e)) off ∧
      treeOk P.limits p.fns.length p.frame g l e = true ∧ l.regs.length ≤ P.limits.room (p.frame.regs P.limits) ∧ P.level (P.sp (K.get s.1) - BitVec.ofNat 64 (8 * p.frame.size P.limits)) ∧
      ∀ ys, (sees P.limits p.frame ys).Fine K x p.bytes place n s := by
  have room := w.rooms K call
  obtain ⟨⟨ss, takes, rfl, gets, enough⟩, count, ok, fit, small⟩ := w
  simp only [Pieces.ok, Bool.and_eq_true] at ok
  obtain ⟨fok, ok⟩ := ok
  obtain ⟨sitsOwn, even_, there, short⟩ := fit
  obtain ⟨⟨⟨fresh, evenPlace, comeBack⟩, even, ready⟩, text⟩ := K.called.1 call.called
  obtain ⟨regsLe, regsLe', near, pairs, sizeLe, slotsLe, low, high⟩ := frame_facts fok P.stay_le
  have fits : 8 * p.frame.size P.limits ≤ n := enough.keeps
  have wordsLe := words_le (P := P) p.frame
  have aboveIs := P.above_is; have aboveLe := P.above_le
  generalize hF : p.frame = F at *
  obtain ⟨base, hb⟩ : ∃ base, P.sp (K.get s.1) - BitVec.ofNat 64 (8 * F.size P.limits) = base := ⟨_, rfl⟩
  have level : P.level base := P.around.level_is (K.even_level (by
    have := K.even_sub (F.size P.limits / 2) even
    rwa [show 16 * (F.size P.limits / 2) = 8 * F.size P.limits by omega, hb] at this))
  -- What it looks at on the stack is its own, or it's where to go back to.
  have what (a : Word) (h : row base (8 * F.words P.limits) a) : T.Free x s.1 n a ∨ T.slip s.1 a := by
    rw [K.slip]; unfold Target.Free; rw [K.stack, K.over, P.args_is, count]
    have := (P.sp (K.get s.1)).isLt; have := a.isLt
    rw [← hb] at h
    generalize P.sp (K.get s.1) = q at *
    by_cases h₁ : row (q - BitVec.ofNat 64 (8 * F.size P.limits)) (8 * F.size P.limits) a
    · refine .inl (.inl ?_)
      simp only [row, BitVec.toNat_sub, BitVec.toNat_ofNat] at h₁ ⊢; omega
    · by_cases h₂ : row q P.calls.slip a
      · exact .inr (.inl h₂)
      · refine .inl (.inr ?_)
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h h₁ h₂ ⊢; omega
  have fine (ys : List Word) : (sees P.limits F ys).Fine K x p.bytes place n s := by
    refine ⟨regsLe, near, pairs, fits, fun a h => ?_, fun a h => ?_⟩ <;> dsimp only [sees] at h <;> rw [hb] at h
    · exact fun h' => (what a h).elim (fun h => (call.room a h).2.2.2 h') fun h => (call.apart a h').2.2 h
    · exact (what a h).elim (fun h => .inl (.inr h)) fun h => .inr (.inr (.inr h))
  have own (a : Word) (h : row base (8 * F.homes P.limits) a) : T.Free x s.1 n a := by
    refine .inl ?_
    rw [K.stack]
    have := (P.sp (K.get s.1)).isLt; have := a.isLt
    rw [← hb] at h
    simp only [row, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
  -- The numbers of the argument, where the caller put them.
  have inRegs (i : Nat) (h : i < F.count) (h' : i < P.limits.args) : P.r (K.get s.1) (P.param i) = (Passed.words 64 x)[i]?.getD 0 := by
    have e := call.argument.words i (by omega)
    rw [K.number_reg (by rw [P.args_is]; exact h'), P.argument_is i h'] at e
    rw [List.getElem?_eq_getElem (by omega)]; exact Option.some.inj e
  have onStack (i : Nat) (h : i < F.count) (h' : P.limits.args ≤ i) : wordAt s.2 (base + BitVec.ofNat 64 (8 * F.home P.limits i)) = (Passed.words 64 x)[i]?.getD 0 := by
    have e := call.argument.words i (by omega)
    rw [K.number_mem (by rw [P.args_is]; exact h'), P.args_is] at e
    rw [List.getElem?_eq_getElem (by omega), home_is fok hb h h']; exact Option.some.inj e
  -- First it takes its part of the stack.
  obtain ⟨g₁, sp₁, k₁, l₁, w₁, v₁⟩ := enter_right fok (K.get s.1, s.2) hb level
  obtain ⟨ys, hys⟩ : ∃ ys, ys = P.found F (Passed.words 64 x) base (P.run (K.get s.1, s.2) (P.enter F)).2 := ⟨_, rfl⟩
  have ysLen : ys.length = P.limits.args + F.words P.limits := by rw [hys, found, List.length_map, List.length_range]
  have ysReg (i : Nat) (h : i < P.limits.args) : ys[i]?.getD 0 = (Passed.words 64 x)[i]?.getD 0 := by
    rw [List.getElem?_eq_getElem (by omega)]; simp only [hys, found, List.getElem_map, List.getElem_range]; exact ite_eq_left h
  have ysPut (j : Nat) (h : j < F.words P.limits) : ys[P.limits.args + j]?.getD 0 = wordAt (P.run (K.get s.1, s.2) (P.enter F)).2 (base + BitVec.ofNat 64 (8 * j)) := by
    rw [List.getElem?_eq_getElem (by omega)]; simp only [hys, found, List.getElem_map, List.getElem_range]
    refine (ite_eq_right (by omega)).trans ?_
    rw [Nat.add_sub_cancel_left]
  have own_ : P.assemble (P.own p p.start) = P.assemble (P.enter F) ++ P.assemble (P.treeCode p.start F (p.at_ + (P.assemble (P.enter F)).length) 0 F.start p.tree) := by rw [Pieces.own, hF, Chip.assemble_append]
  have sits' := sitsOwn
  rw [own_] at sits'
  obtain ⟨sitsEnter, sitsTree⟩ := sits'.split
  have b₀ : Between K x p.bytes place n s ⟨0, 0, 0, []⟩ [] 0 p.at_ s.1 s.2 s.2 :=
    ⟨⟨fun k hk => (K.code ..).symm.trans (call.loaded k hk), fresh, evenPlace⟩, text, even_, by rw [← K.pc, call.begins], (BitVec.sub_zero _).symm, fun _ _ => rfl, ready,
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨c₁, m₁, path₁, b₁, -⟩ := b₀.go room (W := sees P.limits F ys) (gs' := view [] gs) (g' := 0) (M' := s.2) g₁ (sp₁.trans hb.symm) (fun q hq => k₁ q (.inr hq)) sitsEnter
    (fun a h => (l₁ a h).elim) (fun a h => .inr (own a (w₁ a h))) (by
      dsimp only [sees]; rw [hb]
      exact ⟨fun i hi => (k₁ _ (.inl (P.param_own i (by omega)))).trans ((inRegs i (by omega) (by omega)).trans (ysReg i (by omega)).symm), fun j hj => (ysPut j hj).symm⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _)) fun a h => Chip.run_other fun h' => h (own a (w₁ a h'))
  have seen : Seen P.limits F (Passed.words 64 x) gs F.start ys := by
    refine ⟨fun i gs' => ?_, fun j k h => ?_, fun j h => ?_, ?_⟩
    · unfold Frame.argAt; split
      · exact ysReg i (by omega)
      · split
        · next h h' =>
          simp only [Num.eval]
          by_cases h'' : i < P.limits.args
          · obtain ⟨h₁, h₂⟩ := low i h' (by omega) h''
            rw [ysPut _ (by omega), v₁ _ h₁, h₂]; exact inRegs i h' h''
          · obtain ⟨h₁, h₂⟩ := high i h' (by omega)
            rw [ysPut _ h₂, ← onStack i h' (by omega)]
            refine wordAt_same fun a ha => Chip.run_other fun h => ?_
            have h₃ := w₁ a h
            have := base.isLt; have := a.isLt
            simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha h₃; omega
        · rw [List.getElem?_eq_none (by omega)]; rfl
    · unfold Frame.start at h; dsimp only at h; split at h
      · cases h
      · rw [List.getElem?_replicate] at h; split at h <;> cases h
    · rw [ysLen]; unfold Frame.start at h; dsimp only at h; split at h
      · cases h
      · next k e => rw [List.length_replicate] at h; rw [e] at slotsLe; simp only [Option.getD] at slotsLe; omega
    · unfold Frame.start; dsimp only; split <;> next e => simp [e]
  have regs₀ : F.start.regs = [] := rfl
  obtain ⟨c, m, M, off, l, ys', path, rest_⟩ := walk (start := p.start) (fns := p.fns) even fok fine short small room (fun a h => ⟨(call.room a h).2.2.2, (call.room a h).2.1⟩) ⟨even_, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) sitsOwn.long) short⟩
    (fun f hf => (there f hf).1)
    takes b₁ seen (Nat.zero_le _) ok gets true_ within sitsTree
    (fun f hf far => by have := (there f hf).2 far; rw [own_, List.length_append, ← Nat.add_assoc] at this; exact this) enough
  obtain ⟨b, seen', after, sits, ok', le⟩ := rest_
  exact ⟨c, m, M, off, l, ys', path₁.trans path, b, seen', after, sits, ok', le, by rw [hb]; exact level, fine⟩

/-- **The compiler is right**, for each way through a function that ends with an answer. Take an account of permissions that has what the function does with memory on that way, and a line in it for the
memory of `y`. If the numbers at the end are those of `y`, then the code gives back `y`, and it's Safe.

**Math:** if one way through the function ends with the numbers of y, and every step on it had the right to the memory it used, then Works(bytes, x, y, n)

**English:** the machine code that the compiler makes gives back what the function says, uses at most `n` boxes of stack and touches no other memory. That goes for every function that it can read, not
just for one of them.

**Goal:** if this weren't proved once for all functions, somebody would have to think up a proof for each one in Lean's source.

**If:**
- `w`: this is one way through the function, and it ends with an answer.
- `gives`: the numbers at the end of it are the numbers of `y`.
- `ledger`: there's an account of who may use which memory on that way, with the newest line first.
- `is`: read from the oldest line on, it has what the function does on this way.
- `hi`: the account has a line, number `i`, for the memory that `y` is in.
- `memory`: what that line says is what `y` looks like in memory.
- `over`: `y` has nothing in it that's only lent.

**Proof:** the steps on this way, with the numbers of the answer at the end. The account of who may use which memory. And a chip, with a proof for each kind of small step that its instructions do that
step.
- `Compile.Account.right`: the account is never wrong about memory.
  Why: it begins with the memory that came in, and there are only a few rules for changing it. The proof goes through them, and each one keeps this true: what a permission says is what's in memory, no
  two permissions share a box, and no box is in there that wasn't there at the start.
- `Compile.Pieces.Between`: write down what has to be true between two steps.
  Why: the core is at the right place in the code. What came in is still in its registers or on the stack, and so is everything that the function got on the way. The stack pointer and the caller's registers are as
  they were at the start. And memory is what the account says. When somebody calls the code, all of that is true.
- `Compile.Pieces.walk`: each step keeps it true.
  Why: take the instructions for one step and run them. The chip has a proof that they do what the step says. They touch only the boxes that the account allows, and nothing that the list above is
  about gets lost. What an instruction does is our description of the chip. Nobody can prove that the metal does the same.
- `Compile.Pieces.cond_right`: at a question, the code goes the same way as the function.
  Why: the code compares the two numbers. If the answer is yes, it goes on with the next instruction, and that's where the code for yes is. If it's no, it jumps over that, to the code for no.
- `Compile.Pieces.Between.call`: a call to another function counts as one step.
  Why: all that's known about the other function is its promise, and that's enough: it comes back with its answer, and changes only what it was given.
- `Compile.Pieces.Way.arrive`: so the code gets to the end of the way.
  Why: it's true at the start and each step keeps it true, so it's true at the end. That's the longest part of the compiler's proof, and most of it is about where each piece of the code starts.
- `Compile.Pieces.answer_ok`: it puts the answer where the caller looks for it.
  Why: the last instructions work out the numbers of the answer and put them in the right registers. They touch no memory.
- `end`: and it goes back to the caller.
  Why: the address to go back to was left by the caller. It's still there, because the function doesn't own that place, and so it never wrote to it. The return instruction goes there.

The core is back at the caller, the registers have the answer, and memory has what the account says. Every step on the way was allowed. Lean's `omega` does the sums with places and lengths by itself,
and the rest is written out. -/
theorem Way.done (K : Speaks P.toChip P.calls T) {p : Whole} {β : Type} [Passed β] {x : α} {y : β} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {answer : List Num}
    (w : Way P T p x gs n ws g (.done answer)) (gives : answer.map (·.eval (Passed.words 64 x) gs) = Passed.words 64 y)
    {done : List (Act 64)} {held : List (Erased (Piece 64))} (ledger : Ledger (Passed.memory x) (Passed.lent x) done held) (is : done.reverse = ws)
    (i : Nat) {last : Erased (Piece 64)} (hi : held[i]? = some last) (memory : Passed.memory y = last.out)
    (over : (Passed.lent y : List (Piece 64)) = []) : Works T p.entry x y n False := by
  obtain ⟨_, i, account, hi⟩ := ledger.account is i hi
  refine works_if x y n False account i hi memory over fun place back s call _ true_ within => ?_
  have room := w.rooms K call
  obtain ⟨c₁, m₁, M, off, l, ys, path₁, b₁, seen, after, sits, ok, le, level, fine⟩ := w.arrive K call true_ within
  have fok := (Bool.and_eq_true _ _ ▸ w.ok).1
  obtain ⟨few, -, near, -, sizeLe, -, -, -⟩ := frame_facts fok P.stay_le
  generalize p.frame = F at *
  obtain ⟨⟨⟨-, -, comeBack⟩, -, -⟩, -⟩ := K.called.1 call.called
  rw [treeCode, ← List.append_assoc, Chip.assemble_append] at sits
  rw [treeOk] at ok
  have same : (answer.map (·.at_ P.limits F l)).map (·.eval ys (view l.regs gs)) = answer.map (·.eval (Passed.words 64 x) gs) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => let ⟨_, h⟩ := answer_ok ok _ (List.mem_map_of_mem ha); at_eval seen (views' l.regs gs) a h
  rw [← same] at gives
  clear same
  generalize answer.map (·.at_ P.limits F l) = answer at *
  have two : answer.length ≤ 2 := by
    unfold answerOk at ok; split at ok <;> first | decide | cases ok | (simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨sits₂, sits₃⟩ := sits.split
  have bsp : P.sp (K.get c₁) = P.sp (K.get s.1) - BitVec.ofNat 64 (8 * F.size P.limits) := b₁.sp
  obtain ⟨qa, va⟩ := P.answer_right (s := (K.get c₁, m₁)) few near (by rw [bsp]; exact level) le ok (by dsimp only; rw [bsp]; exact b₁.has) b₁.got
  obtain ⟨ga, la, wa, ma, spa, ka⟩ := raise_right F (by omega) (P.run (K.get c₁, m₁) (P.answerCode (F.regs P.limits) l.regs.length answer))
  rw [← Chip.run_append] at ma spa ka
  rw [qa.mem] at ma
  have goes := (Chip.goes_append ..).2 ⟨qa.goes, ga⟩
  obtain ⟨path₂, loaded₂⟩ := go_on K room.own goes sits₂ b₁.at_ b₁.loaded b₁.pc
    (fun a h => ((Chip.looks_append ..).1 h).elim (fun h => (fine ys).looks a (by have := qa.looks _ h; dsimp only at this; rw [bsp] at this; exact this)) fun h => (la a h).elim)
    fun a h => (((Chip.stores_append ..).1 h).elim (qa.stores a) (wa a)).elim
  have pc₂ := Chip.run_pc goes
  rw [show P.pc (K.get c₁, m₁).1 = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have sp₂ : P.sp (P.run (K.get c₁, m₁) (P.answerCode (F.regs P.limits) l.regs.length answer ++ P.raise F)).1 = P.sp (K.get s.1) := by
    rw [spa, qa.sp, bsp]; exact BitVec.sub_add_cancel ..
  have k₂ (q : P.Reg) (hq : q ∈ P.theirs) := (ka q (.inr hq)).trans (qa.kept q hq)
  have va (i : Nat) (h : i < answer.length) := (ka _ (.inl (P.result_own i))).trans (va i h)
  rw [ma] at path₂ loaded₂
  generalize (P.run (K.get c₁, m₁) (P.answerCode (F.regs P.limits) l.regs.length answer ++ P.raise F)).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sp : P.sp k = P.sp (K.get s.1) := sp₂
  have slip (a : Word) (h : row (P.sp (K.get s.1)) P.calls.slip a) : ¬ Mine x n s a := by
    have h := (K.slip _ a).2 (.inl h)
    exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
  have home : P.calls.Back k m₁ back := P.calls.back_same (fun q hq => (k₂ q (P.calls.link_theirs q hq)).trans (b₁.kept q (.inr hq))) sp
    (fun a h => b₁.rest a (slip a h)) comeBack
  obtain ⟨able, l₃, w₃, pc₃, m₃, sp₃, r₃⟩ := P.ret_right home
  obtain ⟨path₃, -⟩ := one_of K room.own (c := c₂) (m := m₁) (i := P.ret) (by rw [show P.assemble [P.ret] = P.bytes P.ret from List.append_nil _] at sits₃; exact sits₃) (Nat.dvd_add b₁.at_ (Chip.assemble_even _)) (by rw [e₂]; exact loaded₂)
    (by rw [e₂]; exact pc₂) (by rw [e₂]; exact able) (fun a h => .inr (.inr (.inr (by rw [e₂] at h; rw [K.slip, ← sp]; exact .inl (l₃ a h))))) fun a h => (w₃ a (by rwa [e₂] at h)).elim
  rw [e₂, K.set_set, m₃] at path₃
  have e₃ : K.get (K.set c₁ (P.exec k m₁ P.ret).1) = (P.exec k m₁ P.ret).1 := K.get_set ..
  refine ⟨(K.set c₁ (P.exec k m₁ P.ret).1, m₁), M, by rw [K.takes]; exact path₁.trans (path₂.trans path₃), ?_, fun i hi => ?_, after, b₁.off_, K.kept.2 ⟨⟨?_, fun q hq => ?_⟩, K.ready_set _ b₁.ready⟩⟩
  · show T.pc (K.set c₁ _) = back
    rw [K.pc, e₃]; exact pc₃
  · have hi' : i < answer.length := by rw [← gives, List.length_map] at hi; exact hi
    have val : (Passed.words 64 y)[i] = answer[i].eval ys (view l.regs gs) := by simp only [← gives, List.getElem_map]
    refine (K.answer i (by omega) _).trans ?_
    rw [e₃, val, ← va i hi']; exact congrArg some (r₃ _ (.inl (P.result_own i)))
  · rw [e₃, sp₃, sp]
  · rw [e₃, r₃ q (.inr (K.keeps_theirs q hq))]; exact (k₂ q (K.keeps_theirs q hq)).trans (b₁.kept q (.inl hq))

/-- **And for each way that ends by starting all over**, with `x'` in place of `x`. If the code gives back `y` for `x'`, then it does for `x`. No stack is used up on the way, so it doesn't matter how
often that happens.

**Math:** if one way through the function ends with starting over with x′, and Works(bytes, x′, y, n′) with n′ ≤ n, then Works(bytes, x, y, n)

**English:** one turn of a loop hands over to the next one. Lean already knows that something gets smaller each time, so that gets to an end.

**Goal:** Lean may go through a loop once or a million times, depending on your file. One proof has to be good for all of that.

**If:**
- `w`: this is one way through the function, and it ends with starting over.
- `gives`: the numbers at the end of it are the numbers of `x'`.
- `ledger`: there's an account of who may use which memory on that way, with the newest line first.
- `is`: read from the oldest line on, it has what the function does on this way.
- `hi`: the account has a line, number `i`, for the memory that `x'` is in.
- `memory`: what that line says is what `x'` looks like in memory.
- `loans`: everything that `x'` may only look at was lent to `x` already.
- `less`: the next turn doesn't need more stack than this one has.
- `next`: for `x'`, the code gives back `y`.

**Proof:** one way through the function that ends with starting over. And the promise for `x'`: call the code with it, and it comes back with `y`.
- `r`: the account is never wrong about memory.
  Why: it begins with the memory that came in, and each rule for changing it keeps it right.
- `mine`: the memory of `x'` is part of what came with `x`.
  Why: it's one of the lines in the account, and the account never has a box that wasn't there at the start.
- `runs`: the turn runs, and then the promise for `x'` counts. So the code comes back with `y`.
  Why: at the end of the turn, everything is as if somebody had just called the code with `x'`. A promise holds for every call, and it doesn't matter that nobody made this one. The steps below say how
  the turn goes.
- `Compile.Pieces.Way.arrive`: the turn itself goes like any other way through a function.
  Why: that's the same proof as for a way that ends with an answer, up to its last step.
- `Compile.Pieces.again_right`: the code puts `x'` where `x` was, and jumps back to its own first byte.
  Why: it works out all the new numbers first, and only then puts each one in its place. So no number gets lost while another one still needs it. A jump changes nothing but the place in the code.
- `Compile.Enters`: now everything is as if somebody had just called the code with `x'`.
  Why: the proof goes through all that a call needs. The code is still in memory, because it never wrote there. The memory of `x'` is part of what came with `x`. The stack pointer is where it was, so
  there's as much stack as before. And the address to go back to is still there.
- `Compile.Path.trans`: the two runs, one behind the other, are one run for `x`.
  Why: what the second part may write to is part of what the first one may write to, so the whole run is safe. And no stack got used up on the way. So it doesn't matter how many turns there are.
- `yours`: what's in the answer is the function's to give away.
  Why: `next` says so for `x'`, and what `x'` had was part of what `x` had.
- `over`: nothing in the answer is only lent.
  Why: `next` says so too.

The code gives `y` for `x` too. This alone doesn't say that a loop ever ends. That's the next one. -/
theorem Way.again (K : Speaks P.toChip P.calls T) {p : Whole} {β γ : Type} [Passed β] [Passed γ] {x : α} {x' : γ} {y : β} {gs : List (Got 64)} {n n' : Nat} {ws : List (Act 64)} {g : Nat}
    {args : List Num} (w : Way P T p x gs n ws g (.again args)) (gives : args.map (·.eval (Passed.words 64 x) gs) = Passed.words 64 x')
    {done : List (Act 64)} {held : List (Erased (Piece 64))} (ledger : Ledger (Passed.memory x) (Passed.lent x) done held) (is : done.reverse = ws)
    (i : Nat) {last : Erased (Piece 64)} (hi : held[i]? = some last) (memory : Passed.memory x' = last.out)
    (loans : ∀ l ∈ (Passed.lent x' : List (Piece 64)), l ∈ (Passed.lent x : List (Piece 64))) (less : n' ≤ n) (next : Works T p.entry x' y n' False) : Works T p.entry x y n False := by
  obtain ⟨_, i, account, hi⟩ := ledger.account is i hi
  have r := account.right
  have mine (a : Word) (h : (Passed.memory x').Has a) : (Passed.memory x).Has a := r.part i last hi a (memory ▸ h)
  have lends (a : Word) : Passed.Lends x' a → Passed.Lends x a := fun ⟨l, hl, ha⟩ => ⟨l, loans l hl, ha⟩
  refine ⟨fun place back s call _ => ?_, fun a h => mine a (next.yours a h), next.over⟩
  have loan : ∀ a : Word, (Passed.memory x).Has a → ¬ Among (Passed.lent x) a := fun a ha => (call.apart a ha).2.1
  have room := w.rooms K call
  obtain ⟨c₁, m₁, M, off, l, ys, path₁, b₁, seen, after, sits, ok, le, level, fine⟩ := w.arrive K call (r.gets loan _ call.argument.memory call.argument.lent) (r.within loan)
  have short := w.placed.short
  have small := w.small
  have fok := (Bool.and_eq_true _ _ ▸ w.ok).1
  have countIs := w.count
  obtain ⟨⟨⟨-, evenPlace, comeBack⟩, even, ready⟩, -⟩ := K.called.1 call.called
  rw [treeCode, Chip.assemble_append] at sits
  generalize p.frame = F at *
  have same : (args.map (·.at_ P.limits F l)).map (·.eval ys (view l.regs gs)) = args.map (·.eval (Passed.words 64 x) gs) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => let ⟨_, h⟩ := new_ok fok ok a ha; at_eval seen (views' l.regs gs) a h
  rw [← same] at gives
  clear same
  have count : (Passed.words 64 x').length = F.count := by
    rw [← gives, List.length_map, List.length_map]
    simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.1
  obtain ⟨sits₂, sits₃⟩ := sits.split
  have bsp : P.sp (K.get c₁) = P.sp (K.get s.1) - BitVec.ofNat 64 (8 * F.size P.limits) := b₁.sp
  obtain ⟨goes, sp₂, k₂, looks, stores, va⟩ := leave_right fok rfl level le args ok (K.get c₁, m₁) bsp b₁.has b₁.got
  have own (a : Word) (h : row (P.sp (K.get s.1) + BitVec.ofNat 64 P.calls.slip) (8 * (F.count - P.limits.args)) a) : T.Free x s.1 n a :=
    .inr (by rw [K.over, P.args_is, countIs]; exact h)
  obtain ⟨path₂, loaded₂⟩ := go_on K room.own goes sits₂ b₁.at_ b₁.loaded b₁.pc (fun a h => (fine ys).looks a (looks a h)) fun a h => .inr (own a (stores a h))
  have pc₂ := Chip.run_pc goes
  rw [show P.pc (K.get c₁, m₁).1 = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have still (a : Word) (h : ¬ T.Free x s.1 n a) : (P.run (K.get c₁, m₁) (P.startOver F l args)).2 a = m₁ a := Chip.run_other fun h' => h (own a (stores a h'))
  have at₃ : P.even ∣ off + (P.assemble (P.startOver F l args)).length := Nat.dvd_add b₁.at_ (Chip.assemble_even _)
  generalize off + (P.assemble (P.startOver F l args)).length = from_ at *
  generalize args.map (·.at_ P.limits F l) = args' at *
  generalize P.run (K.get c₁, m₁) (P.startOver F l args) = u at *
  obtain ⟨k, m₂⟩ := u
  dsimp only at sp₂ k₂ va path₂ loaded₂ pc₂ still
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sits₃ : Sits p.bytes (P.bytes (P.jump p.at_ from_)) from_ := by simpa [Chip.assemble, startOf] using sits₃
  have long := sits₃.long
  obtain ⟨able, none_, does⟩ := P.jump_right (to := p.at_) (by have := w.placed.own.long; omega) (by omega) w.placed.even_ at₃ pc₂
  obtain ⟨m₃, sp₃, r₃, pc₃⟩ := does m₂
  obtain ⟨path₃, loaded₃⟩ := one_of K room.own (c := c₂) (m := m₂) (i := P.jump p.at_ from_) sits₃ at₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (by rw [e₂]; exact able) (fun a h => ((none_ a).1 (by rwa [e₂] at h)).elim) fun a h => ((none_ a).2 (by rwa [e₂] at h)).elim
  rw [e₂, K.set_set, m₃] at path₃
  rw [e₂, m₃] at loaded₃
  generalize (P.exec k m₂ (P.jump p.at_ from_)).1 = k₃ at *
  let c₃ := K.set c₁ k₃
  have e₃ : K.get c₃ = k₃ := K.get_set ..
  have sp : P.sp k₃ = P.sp (K.get s.1) := sp₃.trans sp₂
  have kept₃ (q : P.Reg) (hq : q ∈ K.keeps ∨ q ∈ P.calls.link) : P.r k₃ q = P.r (K.get s.1) q := (r₃ q).trans ((k₂ q (mine_theirs hq)).trans (b₁.kept q hq))
  have stack_ (a : Word) : T.Free x' c₃ n' a → T.Free x s.1 n a := by
    unfold Target.Free
    rw [K.over, K.over, countIs, count, K.stack, K.stack, e₃, sp, row_depth (Nat.le_refl _) (by omega), row_depth (Nat.le_refl _) (by omega)]
    exact Or.imp_left (by omega)
  have slip_ (a : Word) : T.slip c₃ a ↔ T.slip s.1 a := by rw [K.slip, K.slip, e₃, sp]
  -- It's as if somebody called the code with `x'`.
  have call' : Enters T p.entry place back x' (c₃, m₂) n' := by
    refine ⟨fun k hk => (K.code ..).trans (loaded₃.bytes k hk), by rw [K.pc, e₃]; exact pc₃, ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨⟨fun a ha => ?_, evenPlace, ?_⟩, ?_, ?_⟩, ?_⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => K.there .., K.enough ..⟩
    · have hi' : i < args'.length := by rw [← gives, List.length_map] at hi; exact hi
      have val : (Passed.words 64 x')[i] = args'[i].eval ys (view l.regs gs) := by simp only [← gives, List.getElem_map]
      by_cases h : i < P.limits.args
      · refine (K.number_reg (by rw [P.args_is]; exact h) _).trans ?_
        rw [val, ← (va i hi').1 h, e₃, P.argument_is i h]; exact congrArg some (r₃ _)
      · refine (K.number_mem (by rw [P.args_is]; omega) _).trans ?_
        rw [val, ← (va i hi').2 (by omega), e₃, P.args_is, sp]
    · have h := mine a (by rw [Piece.Has, hv]; nofun)
      exact (still a fun h' => (call.room a h').2.2.2 h).trans <| (b₁.off_ a fun h' => (call.room a h').2.2.2 h).trans (r.true_ _ M call.argument.memory after i last hi a v (memory ▸ hv))
    · have h : Passed.Lends x a := ⟨l, loans l hl, by rw [Piece.Has, hv]; nofun⟩
      exact (still a fun h' => (call.room a h').2.1 h).trans <| (b₁.off_ a fun h' => (call.room a h').2.1 h).trans (r.lent_still loan call.argument.lent after l (loans l hl) a v hv)
    · rw [e₃]; exact loaded₃.fresh a ha
    · rw [e₃]
      refine P.calls.back_same (fun q hq => kept₃ q (.inr hq)) sp (fun a h => (still a fun h' => ?_).trans (b₁.rest a ?_)) comeBack
      · exact (call.room a h').2.2.1 ((K.slip _ a).2 (.inl h))
      have h := (K.slip _ a).2 (.inl h)
      exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
    · rw [e₃, sp]; exact even
    · exact K.ready_set _ b₁.ready
    · exact b₁.text.along K room.text (path₂.trans path₃) fun a h => still a fun h' => h (.inr h')
    · exact (call.apart a (mine a ha)).1
    · exact fun h => (call.apart a (mine a ha)).2.1 (lends a h)
    · exact fun h => (call.apart a (mine a ha)).2.2 ((slip_ a).1 h)
    · exact (call.room a (stack_ a ha)).1
    · exact fun h => (call.room a (stack_ a ha)).2.1 (lends a h)
    · exact fun h => (call.room a (stack_ a ha)).2.2.1 ((slip_ a).1 h)
    · exact fun h => (call.room a (stack_ a ha)).2.2.2 (mine a h)
  obtain ⟨t, path₄, home, holds, rest, kept⟩ := next.runs place back _ call' nofun
  rw [K.takes] at path₄ ⊢
  refine ⟨t, path₁.trans (path₂.trans (path₃.trans (path₄.mono (fun _ h => h) (fun a h => h.imp (mine a) (stack_ a)) fun a h => .inr ?_))), home, holds,
    fun a h h' => (rest a (fun h'' => h (mine a h'')) fun h'' => h' (stack_ a h'')).trans ((still a h').trans (b₁.rest a fun h'' => h''.elim h h')), ?_⟩
  · exact h.imp id (Or.imp (lends a) (slip_ a).1)
  · obtain ⟨⟨sp₄, kept₄⟩, ready₄⟩ := K.kept.1 kept
    rw [e₃] at sp₄ kept₄
    exact K.kept.2 ⟨⟨by rw [sp₄, sp], fun q hq => (kept₄ q hq).trans (kept₃ q (.inl hq))⟩, ready₄⟩

end Pieces

/-! ## A function's own part, with gaps

A function's own part is the same wherever it stands, apart from its calls: each one says how far away the other function is. A jump inside of the function says how far it goes, too, so that one stays the same. So the bytes get worked out once, with a gap for each call. To put a function somewhere,
only the gaps have to be filled in. -/

namespace Pieces

/-- One instruction, or a gap for a call: which function, and where the gap is. -/
inductive Bit (P : Pieces) where
  | is (i : P.Instr)
  | call (f : Option Nat) (at_ : Nat)

variable (P : Pieces)

/-- Fill in where the functions start, if this one starts at byte `a`. -/
def Bit.fill {P : Pieces} (a : Nat) (start : Option Nat → Nat) : P.Bit → P.Instr
  | .is i => i
  | .call f at_ => P.call (start f) (a + at_)

/-- `stepCode`, with gaps. -/
def stepBits (n off g : Nat) : Step → List P.Bit
  | .call f args kept _ => (P.around.before n g args).map .is ++ (.call f (off + (P.assemble (P.around.before n g args)).length) :: (P.around.behind n g args kept).map .is)
  | s => (P.stepCode (fun _ => 0) n off g s).map .is

/-- How long that is. -/
def bitsLength (bs : List P.Bit) : Nat := (P.assemble (bs.map (Bit.fill 0 fun _ => 0))).length

/-- `treeCode`, with gaps. -/
def treeBits (F : Frame) : Nat → Nat → Live → Tree → List P.Bit
  | off, g, l, .step (.forget keep) rest =>
    (P.pack (F.regs P.limits) l.regs 0 keep).map .is ++ treeBits F (off + (P.assemble (P.pack (F.regs P.limits) l.regs 0 keep)).length) g { l with regs := keep } rest
  | off, g, l, .step (.save k at_) rest =>
    let put := P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf k))
    [put].map .is ++ treeBits F (off + (P.assemble [put]).length) g { l with put := l.put.set at_ (some k) } rest
  | off, g, l, .step s rest =>
    let first := P.stepBits (F.regs P.limits) off l.regs.length (s.at_ P.limits F l)
    first ++ treeBits F (off + P.bitsLength first) (s.after g) (s.live l g) rest
  | off, g, l, .choose c yes no =>
    let ask := P.condCode (F.regs P.limits) l.regs.length (c.at_ P.limits F l)
    let here := off + (P.assemble ask).length + P.skipLength
    let first := treeBits F here g l yes
    let long := P.bitsLength first
    ask.map .is ++ (.is (P.skip c.isSame long) :: (first ++ treeBits F (here + long) g l no))
  | _, _, l, .done answer => (P.answerCode (F.regs P.limits) l.regs.length (answer.map (·.at_ P.limits F l)) ++ (P.raise F ++ [P.ret])).map .is
  | off, _, l, .again args =>
    let moved := P.startOver F l args
    (moved ++ [P.jump 0 (off + (P.assemble moved).length)]).map .is

variable {P}

theorem fill_is (a : Nat) (start : Option Nat → Nat) (is : List P.Instr) : (is.map Bit.is).map (Bit.fill a start) = is := by
  rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id is)

/-- **English:** every call is equally long, so it doesn't matter where the functions are. -/
theorem fill_length (a a' : Nat) (start start' : Option Nat → Nat) (bs : List P.Bit) :
    (P.assemble (bs.map (Bit.fill a start))).length = (P.assemble (bs.map (Bit.fill a' start'))).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Chip.assemble, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    cases b with
    | is i => rfl
    | call f at_ => simp only [Bit.fill, P.call_length]

theorem stepBits_fill (a : Nat) (start : Option Nat → Nat) (n off g : Nat) (s : Step) : (P.stepBits n off g s).map (Bit.fill a start) = P.stepCode start n (a + off) g s := by
  cases s <;> simp only [stepBits, stepCode, List.map_append, List.map_cons, fill_is, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] <;> rfl

/-- **English:** the function starts at byte `a`, and all its jumps stay inside of it. So they're the same as at byte 0. -/
theorem treeBits_fill (start : Option Nat → Nat) (F : Frame) (t : Tree) : ∀ off g l, (P.treeBits F off g l t).map (Bit.fill (start none) start) = P.treeCode start F (start none + off) g l t := by
  have long (bs : List P.Bit) : P.bitsLength bs = (P.assemble (bs.map (Bit.fill (start none) start))).length := fill_length ..
  induction t with
  | step s rest ih =>
    intro off g l
    cases s <;> simp only [treeBits, treeCode, List.map_append, fill_is, ih, long, stepBits_fill, Nat.add_assoc]
  | choose c yes no ihy ihn =>
    intro off g l
    simp only [treeBits, treeCode, List.map_append, List.map_cons, fill_is, ihy, ihn, long, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc]; rfl
  | done answer => intro off g l; simp only [treeBits, treeCode, fill_is]
  | again args =>
    intro off g l
    have := P.jump_moved (start none) 0 (off + (P.assemble (P.startOver F l args)).length)
    rw [Nat.add_zero] at this
    simp only [treeBits, treeCode, fill_is, Nat.add_assoc, this]

end Pieces

/-- Bytes with gaps for calls: the bytes up to the first gap, and for each gap which function it's for, where it is and the bytes that come after it. -/
structure Shape where
  first : List Byte
  gaps  : List (Option Nat × Nat × List Byte)
  deriving Inhabited

namespace Pieces
variable (P : Pieces)

def shapeOf : List P.Bit → Shape
  | [] => ⟨[], []⟩
  | .is i :: bs => let s := shapeOf bs; ⟨P.bytes i ++ s.first, s.gaps⟩
  | .call f at_ :: bs => let s := shapeOf bs; ⟨[], (f, at_, s.first) :: s.gaps⟩

/-- Put in the calls, if the function starts at byte `a`. -/
def filled (a : Nat) (start : Option Nat → Nat) (s : Shape) : List Byte := s.first ++ s.gaps.flatMap fun (f, at_, more) => P.bytes (P.call (start f) (a + at_)) ++ more

/-- The function's own part. -/
def shape (F : Frame) (tree : Tree) : Shape :=
  let first := P.enter F
  P.shapeOf (first.map .is ++ P.treeBits F (P.assemble first).length 0 F.start tree)

variable {P}

theorem shapeOf_filled (a : Nat) (start : Option Nat → Nat) (bs : List P.Bit) : P.filled a start (P.shapeOf bs) = P.assemble (bs.map (Bit.fill a start)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [shapeOf, filled, List.map_cons, Chip.assemble, List.flatMap_cons, List.append_assoc, List.nil_append, Bit.fill] at ih ⊢ <;> rw [ih]

/-- **English:** filled in, that's the function's own code. -/
theorem shape_filled (p : Whole) : P.filled p.at_ p.start (P.shape p.frame p.tree) = P.assemble (P.own p p.start) := by
  simp only [shape, shapeOf_filled, List.map_append, fill_is]
  rw [show p.at_ = p.start none from rfl, treeBits_fill]; rfl

/-! ## Functions that share code -/

variable (P) in
/-- **English:** in the code `whole`, the function's own part stands at byte `at_`, and what it calls starts at the bytes that `begins` says. There can be anything in between, and other functions can use
the same ones. All of them come after this function, apart from those in `near`: these are the ones that call this one back, so they can't all come after each other. -/
structure Stands (s : Shape) (whole : List Byte) (at_ : Nat) (begins : Nat → Nat) (count : Nat) (near : List Nat) : Prop where
  own   : Sits whole (P.filled at_ (startOf at_ begins) s) at_
  even_ : P.even ∣ at_
  there : ∀ f < count, P.even ∣ begins f ∧ (near.contains f = false → at_ + (P.filled at_ (startOf at_ begins) s).length ≤ begins f) ∧ begins f ≤ whole.length
  short : whole.length < P.reach

/-- **English:** each of these is where `begins` says. -/
def AllAt (others : List (List Byte → Nat → Prop)) (whole : List Byte) (begins : Nat → Nat) : Prop := ∀ f (h : f < others.length), others[f] whole (begins f)

variable (P) in
/-- **English:** the function is there, and so is everything that it calls. `others` says the same about each of those. -/
def Linked (s : Shape) (others : List (List Byte → Nat → Prop)) (whole : List Byte) (at_ : Nat) (near : List Nat := []) : Prop :=
  ∃ begins, P.Stands s whole at_ begins others.length near ∧ AllAt others whole begins

variable {s : Shape} {whole : List Byte} {at_ : Nat} {begins : Nat → Nat} {fns : List Fn} {count : Nat} {near : List Nat}

/-- **English:** each of the other functions is where the proof wants it. `base` is where its own code starts, if somebody proved it by itself. -/
def Theres (whole : List Byte) (begins : Nat → Nat) (near : List Nat) (count : Nat) (fns : List Fn) : Prop :=
  ∀ f (h : f < fns.length), (fns[f].code = ⟨whole, begins (count + f)⟩ ∧ (fns[f].far = true → False)) ∨ (∃ code, fns[f] = ⟨⟨code, 0⟩, true⟩ ∧ near.contains (count + f) = false ∧ Sits whole code (begins (count + f)))

theorem theres_none : Theres whole begins near count [] := fun _ h => absurd h (Nat.not_lt_zero _)
/-- One that this compiler made. -/
theorem theres_shared (more : Theres whole begins near (count + 1) fns) : Theres whole begins near count (⟨⟨whole, begins count⟩, false⟩ :: fns)
  | 0, _ => .inl ⟨rfl, nofun⟩
  | f + 1, h => by have := more f (Nat.lt_of_succ_lt_succ h); rwa [show count + 1 + f = count + (f + 1) by omega] at this
/-- One with a proof of its own. -/
theorem theres_alone {code : List Byte} (far : near.contains count = false) (first : Sits whole code (begins count)) (more : Theres whole begins near (count + 1) fns) :
    Theres whole begins near count (⟨⟨code, 0⟩, true⟩ :: fns)
  | 0, _ => .inr ⟨code, rfl, far, first⟩
  | f + 1, h => by have := more f (Nat.lt_of_succ_lt_succ h); rwa [show count + 1 + f = count + (f + 1) by omega] at this

/-- **English:** a function that stands in shared code is where the proof about its own code wants it. -/
theorem Stands.placed {tree : Tree} {frame : Frame} (st : P.Stands s whole at_ begins fns.length near) (is : P.shape frame tree = s) (all : Theres whole begins near 0 fns) :
    P.Placed { fns, frame, tree, begins, at_, bytes := whole } := by
  subst is
  obtain ⟨own, even_, there, short⟩ := st
  have is := shape_filled (P := P) { fns, frame, tree, begins, at_, bytes := whole }
  simp only at is
  rw [is] at own there
  refine ⟨own, even_, fun f h => ?_, short⟩
  have ⟨e, after, le⟩ := there f h
  have := all f h
  rw [Nat.zero_add] at this
  rcases this with ⟨code, far⟩ | ⟨code, fn, far, sits⟩
  · refine ⟨?_, fun h => (far h).elim⟩
    unfold There
    simp only [code, Nat.sub_self]
    exact ⟨Nat.le_refl _, ⟨[], [], by simp, rfl⟩, Nat.dvd_zero _, e, by omega⟩
  · unfold There
    simp only [fn, Nat.sub_zero]
    exact ⟨⟨Nat.zero_le _, sits, e, e, by omega⟩, fun _ => after far⟩

/-! Now the code that has it all, function after function. -/

/-- Where each function starts, out of a list. -/
def pick (begins : List Nat) (f : Nat) : Nat := begins[f]?.getD 0

variable (P) in
/-- **English:** the function's own part at byte `at_`, with its calls to where the others begin. -/
def put (at_ : Nat) (begins : List Nat) (s : Shape) : List Byte := P.filled at_ (startOf at_ (pick begins)) s

/-! `put` is the compiler's own word, and no claim should need it. So the code in a claim is plain bytes, one piece after the other, and this proves that it's the same. -/

variable (P) in
/-- One call, in a function at byte `at_`. -/
def callAt (at_ : Nat) (begins : List Nat) (f : Option Nat) (gap : Nat) : List Byte := P.bytes (P.call (startOf at_ (pick begins) f) (at_ + gap))
variable (P) in
/-- The gaps, filled in, each with what comes after it. -/
def putGaps (at_ : Nat) (begins : List Nat) (gaps : List (Option Nat × Nat × List Byte)) : List Byte :=
  gaps.flatMap fun (f, gap, more) => P.callAt at_ begins f gap ++ more

theorem put_first {a : Nat} {bs : List Nat} {first rest all : List Byte} {gaps : List (Option Nat × Nat × List Byte)} (h : P.putGaps a bs gaps ++ rest = all) :
    P.put a bs ⟨first, gaps⟩ ++ rest = first ++ all := by rw [← h]; exact List.append_assoc ..
theorem put_gap {a gap : Nat} {bs : List Nat} {f : Option Nat} {call more rest all : List Byte} {gaps : List (Option Nat × Nat × List Byte)}
    (is : P.callAt a bs f gap = call) (h : P.putGaps a bs gaps ++ rest = all) :
    P.putGaps a bs ((f, gap, more) :: gaps) ++ rest = call ++ (more ++ all) := by
  rw [← h, ← is]; simp only [putGaps, List.flatMap_cons, List.append_assoc]
theorem put_done {a : Nat} {bs : List Nat} {rest all : List Byte} (h : rest = all) : P.putGaps a bs [] ++ rest = all := h
theorem put_other {code rest all : List Byte} (h : rest = all) : code ++ rest = code ++ all := h ▸ rfl
theorem size_same {code all : List Byte} {n : Nat} (h : code = all) (size : all.length = n) : code.length = n := h ▸ size

/-- Wherever it stands, it's equally long. -/
theorem filled_length (a a' : Nat) (start start' : Option Nat → Nat) (s : Shape) : (P.filled a start s).length = (P.filled a' start' s).length := by
  simp only [filled, List.length_append, List.length_flatMap, P.call_length]

theorem drop_next {a n b : Nat} {c rest : List Byte} (h : whole.drop a = c ++ rest) (size : c.length = n) (next : a + n = b) : whole.drop b = rest := by
  rw [← next, ← List.drop_drop, h, ← size, List.drop_left]

theorem sits_at {a n : Nat} {c rest : List Byte} (h : whole.drop a = c ++ rest) (size : c.length = n) (some_ : 0 < n) : Sits whole c a := by
  refine ⟨whole.take a, rest, by rw [← h, List.take_append_drop], ?_⟩
  rw [List.length_take]
  refine Nat.min_eq_left (Nat.le_of_not_lt fun lt => ?_)
  rw [List.drop_eq_nil_of_le (Nat.le_of_lt lt)] at h
  rw [← size, (List.append_eq_nil_iff.1 h.symm).1] at some_; exact Nat.lt_irrefl _ some_

theorem stands_at {a n total : Nat} {rest : List Byte} {bs near : List Nat} (h : whole.drop a = P.put a bs s ++ rest) (size : (P.put a bs s).length = n) (long : whole.length = total)
    (ok : (decide (0 < n) && decide (total < P.reach) && decide (a % P.even = 0) &&
      bs.zipIdx.all fun (b, f) => decide (b % P.even = 0) && ((near.contains f || Nat.ble (a + n) b) && Nat.ble b total)) = true) : P.Stands s whole a (pick bs) bs.length near := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨pos, short⟩, even_⟩, ok⟩ := ok
  refine ⟨sits_at h size pos, Nat.dvd_of_mod_eq_zero even_, fun f hf => ?_, by rw [long]; exact short⟩
  rw [show (P.filled a (startOf a (pick bs)) s).length = n from size, long, pick, List.getElem?_eq_getElem hf, Option.getD_some]
  have := ok (bs[f], f) (List.mem_zipIdx_iff_getElem?.2 (by simp [hf]))
  exact ⟨Nat.dvd_of_mod_eq_zero this.1, fun far => this.2.1.resolve_left (by rw [far]; nofun), this.2.2⟩

/-- Each of the others is where the list says. -/
inductive Each (whole : List Byte) : List (List Byte → Nat → Prop) → List Nat → Prop where
  | nil : Each whole [] []
  | cons {L : List Byte → Nat → Prop} {b : Nat} {Ls : List (List Byte → Nat → Prop)} {bs : List Nat} (first : L whole b) (more : Each whole Ls bs) : Each whole (L :: Ls) (b :: bs)

theorem Each.all_ {Ls : List (List Byte → Nat → Prop)} {bs : List Nat} (h : Each whole Ls bs) : bs.length = Ls.length ∧ ∀ f (hf : f < Ls.length), Ls[f] whole (pick bs f) := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons first more ih =>
    refine ⟨congrArg (· + 1) ih.1, fun f hf => ?_⟩
    cases f with
    | zero => exact first
    | succ f => exact ih.2 f (Nat.lt_of_succ_lt_succ hf)

theorem linked_at {a : Nat} {bs : List Nat} {others : List (List Byte → Nat → Prop)} (st : P.Stands s whole a (pick bs) bs.length near) (each : Each whole others bs) : P.Linked s others whole a near :=
  ⟨pick bs, each.all_.1 ▸ st, each.all_.2⟩

end Pieces

end LeanLean.Compile
