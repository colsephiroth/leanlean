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
- `work n d`: number `d` of the registers to work in, for an argument of `n` numbers.
- `rank n q`: 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`.
- `Own q`: a function may use this register for itself.
- `num`, `move`, `low`, `not`: put a number there, or a copy of a register, its lowest byte, or all its bits the other way around.
- `fixed op v d a`: put what comes out of `a` and the number `v` in `d`, with `v` inside of the instructions. Not every number fits there, so there may be no such way.
- `limits.inside op v`: is there such a way?
- `two op sure n d t a b`: put what comes out of `a` and `b` in `work n d`. The registers from `work n t` on are free. `sure` says that `b` isn't 0.
- `load`, `store`, `loadWord`, `storeWord`: one byte or eight, at the address in a register plus a number. -/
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

namespace Numbers
variable (N : Numbers)

/-- The register that ends up with the number, if `work n d` is the first free one. The argument stays where it is, and thing `k` that the
function got on the way is in `work n k`. -/
def reg (n : Nat) : Num → Nat → N.Reg
  | .arg i, _ => N.param i
  | .got k, _ => N.work n k
  | _, d => N.work n d

/-- The way to do this with a number that goes inside of the instructions, if there is one. -/
def brief (op : Op) : Num → Option (N.Reg → N.Reg → List N.Instr)
  | .lit v => N.fixed op v
  | _ => none

/-- The code that works the number out, using the registers from `work n d` on. -/
def code (n : Nat) : Num → Nat → List N.Instr
  | .arg _, _ | .got _, _ => []
  | .lit v, d => N.num (N.work n d) v
  | .two op a b, d =>
    match N.brief op b with
    | some f => code n a d ++ f (N.work n d) (N.reg n a d)
    | none => code n a d ++ code n b (d + 1) ++ N.two op b.sure n d (d + 1 + b.takes) (N.reg n a d) (N.reg n b (d + 1))
  | .byte a, d => code n a d ++ N.low (N.work n d) (N.reg n a d)
  | .not a, d => code n a d ++ N.not (N.work n d) (N.reg n a d)

/-- The argument's numbers are in their registers. -/
def Has (xs : List Word) (c : N.Core) : Prop := ∀ i (h : i < xs.length), N.r c (N.param i) = xs[i]

/-- The first `g` things that it got are in the registers to work in. -/
def HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : N.Core) : Prop := ∀ k < g, N.r c (N.work n k) = (gs[k]?.getD default).value.full

variable {N}

theorem brief_right {op : Op} {b : Num} {f : N.Reg → N.Reg → List N.Instr} (h : N.brief op b = some f) (small : ∀ v, b = .lit v → v < N.limits.number) {d a : N.Reg}
    (own : N.Own d) (own' : N.Own a) (xs : List Word) (gs : List (Got 64)) (s : N.Core × Mem 64) : N.Makes (f d a) s d (op.eval (N.r s.1 a) (b.eval xs gs)) := by
  cases b with
  | lit v => exact N.fixed_right h (small v rfl) own own' s
  | _ => cases h

/-- A number that's written in the code is small enough either way, whether it goes inside of the instructions or in a register. And if there's no way to put it inside, it has one. -/
theorem second_ok {op : Op} {b : Num} {n g room k : Nat} (ok : b.goesInside N.limits op = true ∨ b.ok N.limits n g room = true ∧ k ≤ room + 1) :
    (∀ v, b = .lit v → v < N.limits.number) ∧ (N.brief op b = none → b.ok N.limits n g room = true ∧ k ≤ room + 1) := by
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

/-- What stays the same below `d` keeps the argument and everything it got. -/
theorem Has.keep {xs : List Word} (few : xs.length ≤ N.limits.args) {c c' : N.Core} {d : Nat} (has : N.Has xs c) (same : ∀ q, N.rank xs.length q ≤ d → N.r c' q = N.r c q) : N.Has xs c' :=
  fun i hi => (same _ (by rw [N.rank_param _ few i hi]; omega)).trans (has i hi)
theorem HasGot.keep {n : Nat} (few : n ≤ N.limits.args) {gs : List (Got 64)} {g d : Nat} (le : g ≤ N.limits.room n) (le' : g ≤ d) {c c' : N.Core} (got : N.HasGot n gs g c)
    (same : ∀ q, N.rank n q ≤ d → N.r c' q = N.r c q) : N.HasGot n gs g c' :=
  fun k hk => (same _ (by rw [N.rank_work n few k (by omega)]; omega)).trans (got k hk)

theorem rank_ne {n d : Nat} (few : n ≤ N.limits.args) (hd : d < N.limits.room n) {q : N.Reg} (hq : N.rank n q ≤ d) : q ≠ N.work n d := by
  rintro rfl; rw [N.rank_work n few d hd] at hq; omega

/-- The register that a number ends up in, seen from the next free one. -/
theorem reg_rank {n g d room : Nat} (few : n ≤ N.limits.args) (le : g ≤ N.limits.room n) (_ : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (e : Num)
    (ok : e.ok N.limits n g room = true) : N.Own (N.reg n e d) ∧ (N.rank n (N.reg n e d) ≤ g ∨ (N.rank n (N.reg n e d) = d + 1 ∧ 1 ≤ room)) := by
  cases e with
  | arg i => have : i < n := by simpa [Num.ok] using ok
             exact ⟨N.param_own i (by omega), .inl (by rw [reg, N.rank_param n few i this]; omega)⟩
  | got k => have : k < g := by simpa [Num.ok] using ok
             exact ⟨N.work_own n few k (by omega), .inl (by rw [reg, N.rank_work n few k (by omega)]; omega)⟩
  | _ =>
    have : 1 ≤ room := by simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok; omega
    have := hi this; exact ⟨N.work_own n few d (by omega), .inr ⟨by rw [reg, N.rank_work n few d (by omega)]; all_goals nofun, by omega⟩⟩

/-- A number that's in a register already doesn't take a new one. -/
theorem reg_takes {n g d room : Nat} (few : n ≤ N.limits.args) (le : g ≤ N.limits.room n) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room n) (e : Num)
    (ok : e.ok N.limits n g room = true) : N.rank n (N.reg n e d) ≤ d + e.takes := by
  cases e with
  | arg i => rw [reg, N.rank_param _ few i (by simpa [Num.ok] using ok)]; omega
  | got j => have : j < g := by simpa [Num.ok] using ok
             rw [reg, N.rank_work _ few j (by omega)]; omega
  | _ => rcases (N.reg_rank few le lo hi _ ok).2 with h | h <;> simp only [Num.takes] <;> omega

/-- The code for a number works it out, loads and stores nothing, and touches only its own registers.

**Math:** the code for e puts the value of e in its register, stores nothing, and keeps every register in front of d

**English:** the code for a sum like `(a + 5) * b` leaves the right number in the right register, on every chip. It touches no memory, and it doesn't disturb any number that's still needed.

**Goal:** all code that the compiler writes works out numbers: the place to load from, what to store, what to compare. This says once, for all chips, that those numbers are the right ones.

**If:**
- `few`: no more values came in than there are registers for them.
- `le`, `lo`: the numbers that the function got before are in registers of their own, all in front of `d`.
- `hi`: if the sum needs registers to work in, there are enough from `d` on.
- `ok`: the chip can do each operation in the sum, and the registers are enough for it.
- `has`: what came in is in its registers.
- `got`: what the function got before is in its registers too.

**Proof:** a chip that says, for each single operation, which instructions do it, and that proves that they do. This proof doesn't know which chip it is.
- `Compile.Num`: go by how the sum is put together.
  Why: it's a number that's there already, a constant, or something made of smaller sums. So if it's right for the smaller ones, we only need to look at one operation.
- `rk`, `one`: everything before that is still there.
  Why: each piece only touches registers from its own place on. The proof keeps count of that for each of them.
- `arg`: a number that came in, or that the function got before, needs no code.
  Why: it's in its register already.
  - `hi`: the register is one that really holds something.
    Why: the compiler checked that before it wrote the code, and that check is in `ok`.
  - `part 1`: no code runs, so it touches no memory.
    Why: the code is empty.
  - `part 2`: the number is in that register.
    Why: `has` says so.
  - `part 3`: and it isn't one of the registers further on.
    Why: what came in has the first places.
  - `part 4`: and no other register changes.
    Why: again, the code is empty.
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
theorem code_right {xs : List Word} (few : xs.length ≤ N.limits.args) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : N.Core × Mem 64)
    (le : g ≤ N.limits.room xs.length) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room xs.length) (ok : e.ok N.limits xs.length g room = true)
    (has : N.Has xs s.1) (got : N.HasGot xs.length gs g s.1) :
    N.Calm s (N.code xs.length e d) ∧ N.r (N.run s (N.code xs.length e d)).1 (N.reg xs.length e d) = e.eval xs gs ∧ N.rank xs.length (N.reg xs.length e d) ≤ d + 1 ∧
      ∀ q, N.rank xs.length q ≤ d → N.r (N.run s (N.code xs.length e d)).1 q = N.r s.1 q := by
  have rk {d room : Nat} (e : Num) (lo : g ≤ d) (hi : 0 < room → d + room ≤ N.limits.room xs.length) (ok : e.ok N.limits xs.length g room = true) :=
    (reg_rank few le lo hi e ok).2
  -- One more thing with a number.
  have one {a : Num} {d : Nat} (s : N.Core × Mem 64) (hd : d < N.limits.room xs.length) {is : List N.Instr} {w : Word}
      (iha : N.Calm s (N.code xs.length a d) ∧ N.r (N.run s (N.code xs.length a d)).1 (N.reg xs.length a d) = a.eval xs gs ∧ N.rank xs.length (N.reg xs.length a d) ≤ d + 1 ∧
        ∀ q, N.rank xs.length q ≤ d → N.r (N.run s (N.code xs.length a d)).1 q = N.r s.1 q)
      (last : ∀ u : N.Core × Mem 64, N.r u.1 (N.reg xs.length a d) = a.eval xs gs → N.Makes is u (N.work xs.length d) w) :
      N.Calm s (N.code xs.length a d ++ is) ∧ N.r (N.run s (N.code xs.length a d ++ is)).1 (N.work xs.length d) = w ∧
        ∀ q, N.rank xs.length q ≤ d → N.r (N.run s (N.code xs.length a d ++ is)).1 q = N.r s.1 q := by
    obtain ⟨q, v, -, k⟩ := iha
    obtain ⟨q', v', k'⟩ := last _ v
    refine ⟨q.append q', ?_, fun q hq => ?_⟩
    · rw [Chip.run_append]; exact v'
    · rw [Chip.run_append]; exact (k' q (rank_ne few hd hq)).trans (k q hq)
  induction e generalizing d room s with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    exact ⟨Chip.calm_nil, (has i hi).trans (by simp [Num.eval, hi]), by rw [reg, N.rank_param _ few i hi]; omega, fun _ _ => rfl⟩
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    exact ⟨Chip.calm_nil, got k hk, by rw [reg, N.rank_work _ few k (by omega)]; omega, fun _ _ => rfl⟩
  | lit v =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd : d < N.limits.room xs.length := by have := hi (by omega); omega
    obtain ⟨q, v, k⟩ := N.num_right (N.work_own _ few d hd) ok.1 s
    exact ⟨q, v, by rw [reg, N.rank_work _ few d hd]; exact Nat.le_refl _; all_goals nofun, fun q hq => k q (rank_ne few hd hq)⟩
  | two op a b iha ihb =>
    simp only [Num.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨r1, oka⟩, okb⟩ := ok
    obtain ⟨small, okb⟩ := N.second_ok (k := 1 + b.takes + N.limits.extra op b.sure) (okb.imp_right fun h => ⟨h.1, by omega⟩)
    have hd := hi (by omega)
    have hd' : d < N.limits.room xs.length := by omega
    rw [code]; split
    · next f h =>
      obtain ⟨q, v, k⟩ := one s hd' (iha d room s lo hi oka has got) (is := f (N.work xs.length d) (N.reg xs.length a d)) (w := (Num.two op a b).eval xs gs)
        fun u va => by rw [Num.eval, ← va]; exact brief_right h small (N.work_own _ few d hd') (reg_rank few le lo hi a oka).1 xs gs u
      exact ⟨q, v, by rw [reg, N.rank_work _ few d hd']; exact Nat.le_refl _; all_goals nofun, k⟩
    obtain ⟨okb, enough⟩ := okb (by assumption)
    obtain ⟨qa, va, ra, ka⟩ := iha d room s lo hi oka has got
    obtain ⟨qb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (N.run s (N.code xs.length a d)) (by omega) (by omega) okb (has.keep few ka) (got.keep few le lo ka)
    have rkb := rk b (d := d + 1) (by omega) (by omega) okb
    -- The register of `b` isn't the one that the answer goes to.
    have ne : N.reg xs.length b (d + 1) ≠ N.work xs.length d := by
      intro e
      have e := congrArg (N.rank xs.length) e
      rw [N.rank_work _ few d hd'] at e
      rcases rkb with h | h <;> omega
    have rb' := N.reg_takes few le (Nat.le_succ_of_le lo) (by omega) b okb
    let u := N.run (N.run s (N.code xs.length a d)) (N.code xs.length b (d + 1))
    obtain ⟨ql, vl, kl⟩ := N.two_right (op := op) (sure := b.sure) (t := d + 1 + b.takes) few (by omega) (by have := b.takes_le; omega) (by omega) (reg_rank few le lo hi a oka).1 ra
      (reg_rank few le (by omega) (by omega) b okb).1 rb' ne u (fun h => by rw [vb]; exact Num.sure_right h)
    refine ⟨(qa.append qb).append (by rw [Chip.run_append]; exact ql), ?_, by rw [reg, N.rank_work _ few d hd']; exact Nat.le_refl _; all_goals nofun, fun q hq => ?_⟩
    · rw [Chip.run_append, Chip.run_append]
      exact vl.trans (by rw [Num.eval, vb, kb _ ra, va])
    · rw [Chip.run_append, Chip.run_append]
      exact (kl q hq).trans ((kb q (by omega)).trans (ka q hq))
  | byte a iha =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := hi (by omega)
    obtain ⟨q, v, k⟩ := one s (by omega) (iha d room s lo hi ok.2 has got) (is := N.low (N.work xs.length d) (N.reg xs.length a d)) (w := (Num.byte a).eval xs gs)
      fun u va => by rw [Num.eval, ← va]; exact N.low_right (N.work_own _ few d (by omega)) u
    exact ⟨q, v, by rw [reg, N.rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, k⟩
  | not a iha =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := hi (by omega)
    obtain ⟨q, v, k⟩ := one s (by omega) (iha d room s lo hi ok.2 has got) (is := N.not (N.work xs.length d) (N.reg xs.length a d)) (w := (Num.not a).eval xs gs)
      fun u va => by rw [Num.eval, ← va]; exact N.not_right (N.work_own _ few d (by omega)) u
    exact ⟨q, v, by rw [reg, N.rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, k⟩

end Numbers

/-! ## Everything else that a chip has to bring -/

/-- **English:** does the answer fit in the registers? An answer that's only memory has no numbers. With two numbers, both are worked out before one of them goes where it belongs. -/
def answerOk (L : Limits) (n g : Nat) : List Num → Bool
  | [a] => a.ok L n g (L.room n - g)
  | [a, .arg 1] => a.ok L n g (L.room n - g) && 1 < n
  | [a, .lit v] => a.ok L n g (L.room n - g) && v < L.number
  | [a, b] => g < L.room n && a.ok L n g (L.room n - g - 1) && b.ok L n g (L.room n - g - 1)
  | [] => true
  | _ => false

/-- **English:** what happens around a call, on some chip, and that it's right. `sp` is where the stack pointer was before all of it.

- `before n g args`: put away what has to survive the call, for a function with `n` numbers in its argument that got `g` things so far. Then work out `args`, and put them where the other
  function looks for them.
- `behind n g args kept`: put what the other function answered in the next free registers, and get everything back.
- `down`: how far that moves the stack pointer. `over`: how many boxes below that it uses on the way.
- `Saved n g m sp c`: what has to survive is in memory `m`, the way it was in the registers of `c`. -/
structure Around (N : Numbers) (R : Calls N.toChip) where
  before : Nat → Nat → List Num → List N.Instr
  behind : Nat → Nat → List Num → Nat → List N.Instr
  down   : Nat → Nat → List Num → Nat
  over   : Nat → Nat → List Num → Nat
  Saved  : Nat → Nat → Mem 64 → Word → N.Core → Prop
  down_even : ∀ {n g args}, n ≤ N.limits.args → g < N.limits.room n → args.length ≤ N.limits.args → (down n g args + R.slip) % 16 = 0
  saved_same : ∀ {n g args m m' sp c}, n ≤ N.limits.args → g < N.limits.room n → args.length ≤ N.limits.args → Saved n g m sp c →
    (∀ a, 0 < depth sp a → depth sp a ≤ down n g args → m' a = m a) → Saved n g m' sp c
  before_right : ∀ {xs : List Word} {gs : List (Got 64)} {g : Nat} {args : List Num} {s : N.Core × Mem 64}, xs.length ≤ N.limits.args → g < N.limits.room xs.length →
    args.length ≤ N.limits.args → args.all (·.ok N.limits xs.length g (N.limits.room xs.length - g - 1)) = true → N.Has xs s.1 → N.HasGot xs.length gs g s.1 → R.level (N.sp s.1) →
    let t := N.run s (before xs.length g args)
    N.Goes s (before xs.length g args) ∧ (∀ i (h : i < args.length), N.r t.1 (N.param i) = args[i].eval xs gs) ∧
      N.sp t.1 = N.sp s.1 - BitVec.ofNat 64 (down xs.length g args) ∧ (∀ q ∈ N.theirs, N.r t.1 q = N.r s.1 q) ∧
      (∀ a, N.Stores s (before xs.length g args) a → 0 < depth (N.sp s.1) a ∧ depth (N.sp s.1) a ≤ down xs.length g args + over xs.length g args) ∧
      (∀ a, N.Looks s (before xs.length g args) a → 0 < depth (N.sp s.1) a ∧ depth (N.sp s.1) a ≤ down xs.length g args + over xs.length g args) ∧
      Saved xs.length g t.2 (N.sp s.1) s.1
  behind_right : ∀ {n g : Nat} {args : List Num} {kept : Nat} {s : N.Core × Mem 64} {sp : Word} {c : N.Core}, n ≤ N.limits.args → g < N.limits.room n →
    args.length ≤ N.limits.args → kept ≤ 2 → g + kept ≤ N.limits.room n → N.sp s.1 = sp - BitVec.ofNat 64 (down n g args) → R.level sp → Saved n g s.2 sp c →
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
  answer_right : ∀ {xs : List Word} {gs : List (Got 64)} {g : Nat} {answer : List Num} {s : Core × Mem 64}, xs.length ≤ limits.args → g ≤ limits.room xs.length →
    answerOk limits xs.length g answer = true → toNumbers.Has xs s.1 → toNumbers.HasGot xs.length gs g s.1 →
    toChip.Calm s (answerCode xs.length g answer) ∧ ∀ i (h : i < answer.length), r (toChip.run s (answerCode xs.length g answer)).1 (calls.result i) = answer[i].eval xs gs

/-! ## The code -/

/-- A function where it stands: how many numbers its argument has, what it does, and the other functions that it calls. `bytes` is all the code, the function's own part is at byte `at_`, and
`begins` says where the others are. So two functions that call the same one can share it, and two functions can call each other. -/
structure Whole where
  fns    : List Fn := []
  count  : Nat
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

/-- Both numbers of a question go in registers, one after the other. -/
def pairOk (L : Limits) (n g : Nat) (a b : Num) : Bool := a.ok L n g (L.room n - g) && b.ok L n g (L.room n - g - 1)
/-- The second one goes inside of the instruction, and only the first one needs a register. -/
def withOk (L : Limits) (n g : Nat) (a : Num) (v : Nat) : Bool := L.compares v && v < L.number && a.ok L n g (L.room n - g)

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
def condOk (L : Limits) (n g : Nat) (q : Cond) : Bool :=
  q.lit?.any (fun (a, v) => L.compares v && v < L.number && a.ok L n g (L.room n - g)) || (q.first.ok L n g (L.room n - g) && q.second.ok L n g (L.room n - g - 1))

theorem condOk_is {L : Limits} {n g : Nat} {q : Cond} (h : condOk L n g q = true) :
    (∃ a v, q.lit? = some (a, v) ∧ L.compares v = true ∧ v < L.number ∧ a.ok L n g (L.room n - g) = true) ∨
      (q.first.ok L n g (L.room n - g) = true ∧ q.second.ok L n g (L.room n - g - 1) = true) := by
  simp only [condOk, Bool.or_eq_true, Bool.and_eq_true] at h
  refine h.imp_left fun h => ?_
  match e : q.lit?, h with
  | some (a, v), h =>
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, v, rfl, h.1.1, h.1.2, h.2⟩

/-- Each of the two numbers can be worked out by itself. -/
theorem condOk_each {L : Limits} {n g : Nat} {q : Cond} (h : condOk L n g q = true) : (∃ r, q.first.ok L n g r = true) ∧ ∃ r, q.second.ok L n g r = true := by
  rcases condOk_is h with ⟨a, v, e, _, small, ok⟩ | h
  · have lit : (Num.lit v).ok L n g 1 = true := by simp [Num.ok, small]
    rcases Cond.lit_is e with ⟨h, h'⟩ | ⟨h, h', _⟩ <;> rw [h, h']
    · exact ⟨⟨_, ok⟩, _, lit⟩
    · exact ⟨⟨_, lit⟩, _, ok⟩
  · exact ⟨⟨_, h.1⟩, _, h.2⟩

def movesOk (L : Limits) (n got : Nat) : Nat → List (Num × Nat) → Bool
  | _, [] => true
  | g, (.got k, _) :: more => k < got && movesOk L n got g more
  | g, (a, _) :: more => g < L.room n && a.ok L n got (L.room n - g) && movesOk L n got (g + 1) more

/-- The numbers that are different the next time around, each with its place. -/
def changed (args : List Num) : List (Num × Nat) := args.zipIdx.filter fun (a, i) => a ≠ .arg i

/-- Can the things in `keep` go to the front, one after the other? Each one is in `l`, and not further to the front than where it goes. -/
def packOk (l keep : List Nat) : Bool := keep.zipIdx.all fun (k, j) => j ≤ l.idxOf k && l.idxOf k < l.length

/-- Does it all fit in the registers? `f` is how many other functions there are to call. The function got `g` things so far, and `l` says which ones are in which registers. -/
def treeOk (L : Limits) (f n : Nat) : Nat → List Nat → Tree → Bool
  | g, l, .step (.forget keep) rest => packOk l keep && treeOk L f n g keep rest
  | g, l, .step s rest => (s.at_ l).ok L f n l.length && treeOk L f n (s.after g) (s.live l g) rest
  | g, l, .choose c yes no => condOk L n l.length (c.at_ l) && treeOk L f n g l yes && treeOk L f n g l no
  | _, l, .done answer => answerOk L n l.length (answer.map (·.at_ l))
  | _, l, .again args => args.length = n && movesOk L n l.length l.length (changed (args.map (·.at_ l)))

namespace Pieces
variable (P : Pieces)

/-- The code for a step that starts at byte `off` of the whole code. `start f` is the byte where function `f` starts, and `start none` is where this one does. -/
def stepCode (start : Option Nat → Nat) (n off g : Nat) : Step → List P.Instr
  | .load p => P.code n p.base g ++ [P.load (P.work n g) (P.reg n p.base g) (p.offset.getD 0)]
  | .store p v => P.code n v g ++ P.code n p.base (g + 1) ++ [P.store (P.reg n p.base (g + 1)) (p.offset.getD 0) (P.reg n v g)]
  | .loadWord p => P.code n p.base g ++ [P.loadWord (P.work n g) (P.reg n p.base g) (p.offset.getD 0)]
  | .storeWord p v => P.code n v g ++ P.code n p.base (g + 1) ++ [P.storeWord (P.reg n p.base (g + 1)) (p.offset.getD 0) (P.reg n v g)]
  | .note v => P.code n v g ++ P.move (P.work n g) (P.reg n v g)
  | .forget _ => []
  | .call f args kept _ => P.around.before n g args ++ [P.call (start f) (off + (P.assemble (P.around.before n g args)).length)] ++ P.around.behind n g args kept

/-- A question about one number and one that goes inside of the instruction: the first one, and the instruction. -/
def condWith (n g : Nat) (q : Cond) : Option (Num × P.Instr) := q.lit?.bind fun (a, v) => (P.compareWith (P.reg n a g) v).map (a, ·)

/-- Work out both numbers of a question, and compare them. -/
def condCode (n g : Nat) (q : Cond) : List P.Instr :=
  match P.condWith n g q with
  | some (a, i) => P.code n a g ++ [i]
  | none => P.code n (Cond.first q) g ++ P.code n (Cond.second q) (g + 1) ++ [P.compare (P.reg n (Cond.first q) g) (P.reg n (Cond.second q) (g + 1))]

/-- Work out all the new numbers first, and then put each one in its place. One that's in the code already, or in a register that isn't one of those places, can go there right away, when nobody needs what was there any more. -/
def moves (n : Nat) : Nat → List (Num × Nat) → List P.Instr
  | _, [] => []
  | g, (.lit v, i) :: more => moves n (g + 1) more ++ P.num (P.param i) v
  | g, (.got k, i) :: more => moves n g more ++ P.move (P.param i) (P.work n k)
  | g, (a, i) :: more => P.code n a g ++ P.move (P.work n g) (P.reg n a g) ++ moves n (g + 1) more ++ P.move (P.param i) (P.work n g)

/-- Move the things in `keep` to the front, one after the other, from register `j` on. -/
def pack (n : Nat) (l : List Nat) : Nat → List Nat → List P.Instr
  | _, [] => []
  | j, k :: keep => (if l.idxOf k = j then [] else P.move (P.work n j) (P.work n (l.idxOf k))) ++ pack n l (j + 1) keep

/-- The code for a whole tree. After a question comes the code for yes, and then the code for no. -/
def treeCode (start : Option Nat → Nat) (n : Nat) : Nat → Nat → List Nat → Tree → List P.Instr
  | off, g, l, .step (.forget keep) rest => P.pack n l 0 keep ++ treeCode start n (off + (P.assemble (P.pack n l 0 keep)).length) g keep rest
  | off, g, l, .step s rest =>
    P.stepCode start n off l.length (s.at_ l) ++ treeCode start n (off + (P.assemble (P.stepCode start n off l.length (s.at_ l))).length) (s.after g) (s.live l g) rest
  | off, g, l, .choose c yes no =>
    let here := off + (P.assemble (P.condCode n l.length (c.at_ l))).length + P.skipLength
    let first := treeCode start n here g l yes
    P.condCode n l.length (c.at_ l) ++ [P.skip c.isSame (P.assemble first).length] ++ first ++ treeCode start n (here + (P.assemble first).length) g l no
  | _, _, l, .done answer => P.answerCode n l.length (answer.map (·.at_ l)) ++ [P.ret]
  | off, _, l, .again args => P.moves n l.length (changed (args.map (·.at_ l))) ++ [P.jump (start none) (off + (P.assemble (P.moves n l.length (changed (args.map (·.at_ l))))).length)]

/-- Does every number fit in a register? -/
def ok (p : Whole) : Bool := p.count ≤ P.limits.args && treeOk P.limits p.fns.length p.count 0 [] p.tree

/-- The function's own code. -/
def own (p : Whole) (start : Option Nat → Nat) : List P.Instr := P.treeCode start p.count p.at_ 0 [] p.tree

/-- **English:** in this code, the function `f` starts at byte `begin`. Where the function's own code starts is somewhere before that, or right there. -/
def There (whole : List Byte) (f : Fn) (begin : Nat) : Prop :=
  f.code.at_ ≤ begin ∧ Sits whole f.code.bytes (begin - f.code.at_) ∧ P.even ∣ begin - f.code.at_ ∧ P.even ∣ begin ∧ begin < P.reach

/-- **English:** the function's own part is in the code, at byte `at_`, every function that it calls is there too, and it's all in reach of a call or a jump. -/
structure Placed (p : Whole) : Prop where
  own   : Sits p.bytes (P.assemble (P.own p p.start)) p.at_
  even_ : P.even ∣ p.at_
  there : ∀ f (h : f < p.fns.length), P.There p.bytes p.fns[f] (p.begins f) ∧ (p.fns[f].far = true → p.at_ + (P.assemble (P.own p p.start)).length ≤ p.begins f - p.fns[f].code.at_)
  short : p.bytes.length < P.reach

/-- How much of the stack a call needs before the other function gets any: what it saves, and then what it uses on the way, or the address to go back to and
what the other function needs. -/
def frame (n g : Nat) (args : List Num) (theirs : Nat) : Nat := P.around.down n g args + max (P.around.over n g args) (P.calls.slip + theirs)

/-- **English:** so much of the stack is enough for these steps. -/
def Enough (n : Nat) (gs : List (Got 64)) (stack : Nat) : Nat → List Nat → List Step → Prop
  | _, _, [] => True
  | g, l, .call f args kept info :: ss =>
    P.frame n l.length (args.map (·.at_ l)) (gs[info]?.getD default).stack ≤ stack ∧ Enough n gs stack (Step.after g (.call f args kept info)) (Step.live l g (.call f args kept info)) ss
  | g, l, s :: ss => Enough n gs stack (s.after g) (s.live l g) ss

variable {P}

theorem Enough.call {n : Nat} {gs : List (Got 64)} {stack g : Nat} {l : List Nat} {f : Option Nat} {args : List Num} {kept info : Nat} {ss : List Step}
    (h : P.frame n l.length (args.map (·.at_ l)) (gs[info]?.getD default).stack ≤ stack)
    (rest : P.Enough n gs stack (Step.after g (.call f args kept info)) (Step.live l g (.call f args kept info)) ss) :
    P.Enough n gs stack g l (.call f args kept info :: ss) := ⟨h, rest⟩

/-- A function that calls itself needs `f` boxes for each time that it's in the middle of a call, and `b` for the last time. `m` says how often that is at most. -/
theorem frame_deeper {n g : Nat} {args : List Num} {f b m m' : Nat} (h : m' < m) (hf : P.frame n g args 0 ≤ f) : P.frame n g args (f * m' + b) ≤ f * m + b := by
  have := Nat.mul_le_mul_left f h
  rw [Nat.mul_succ] at this
  unfold frame at *; omega
theorem frame_less {n g : Nat} {args : List Num} {f b m theirs : Nat} (h : P.frame n g args theirs ≤ b) : P.frame n g args theirs ≤ f * m + b :=
  Nat.le_trans h (Nat.le_add_left ..)
theorem frame_more {n g : Nat} {args : List Num} {c theirs : Nat} (h : P.frame n g args 0 ≤ c) : P.frame n g args theirs ≤ c + theirs := by
  unfold frame at *; omega
theorem frame_theirs {n g : Nat} {args : List Num} {theirs stack : Nat} (h : P.frame n g args theirs ≤ stack) (small : stack < 2 ^ 31) : theirs < 2 ^ 31 := by
  unfold frame at h; omega

/-! ## What holds between two steps -/

variable (K : Speaks P.toChip P.calls T) {α : Type} [Passed α] (x : α) (whole : List Byte) (place : Word) (n : Nat) (s₀ : T.chip.S)

/-- What the function may write to: what came with the argument, and its part of the stack. -/
abbrev Mine : Word → Prop := fun a => (Passed.memory x).Has a ∨ T.stack s₀.1 n a
/-- What it may only look at. -/
abbrev Loan : Word → Prop := fun a => row place whole.length a ∨ Passed.Lends x a ∨ T.slip s₀.1 a

/-- **English:** the function is at byte `off` of its code, and got `g` things so far. The stack pointer and the caller's registers are as they were
at the start, and so is all the memory that isn't its own. `M` is what memory should be. Only on its own part of the stack it may be something else. -/
structure Between (gs : List (Got 64)) (g off : Nat) (c : T.chip.Core) (m M : Mem 64) : Prop where
  loaded : Loaded P.toChip whole place (K.get c) m
  text   : Loaded P.toChip T.text T.base (K.get c) m
  at_    : P.even ∣ off
  pc     : P.pc (K.get c) = place + BitVec.ofNat 64 off
  sp     : P.sp (K.get c) = P.sp (K.get s₀.1)
  kept   : ∀ q, q ∈ K.keeps ∨ q ∈ P.calls.link → P.r (K.get c) q = P.r (K.get s₀.1) q
  ready  : K.ready c
  has    : P.Has (Passed.words 64 x) (K.get c)
  got    : P.HasGot (Passed.words 64 x).length gs g (K.get c)
  off_   : ∀ a, ¬ T.stack s₀.1 n a → m a = M a
  rest   : ∀ a, ¬ Mine x n s₀ a → m a = s₀.2 a

variable {K x whole place n s₀}

theorem mine_theirs {q : P.Reg} (h : q ∈ K.keeps ∨ q ∈ P.calls.link) : q ∈ P.theirs := h.elim (K.keeps_theirs q) (P.calls.link_theirs q)

/-- Some instructions that go on, one after the other. -/
theorem Between.go {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) {is : List P.Instr} (passes : P.Passes (K.get c, m) is)
    (sits : Sits whole (P.assemble is) off) (looks : ∀ a, P.Looks (K.get c, m) is a → (Passed.memory x).Has a ∨ Passed.Lends x a)
    (stores : ∀ a, P.Stores (K.get c, m) is a → (Passed.memory x).Has a) {g' : Nat} {M' : Mem 64}
    (has : P.Has (Passed.words 64 x) (P.run (K.get c, m) is).1) (got : P.HasGot (Passed.words 64 x).length gs g' (P.run (K.get c, m) is).1)
    (mem : ∀ a, ¬ T.stack s₀.1 n a → (P.run (K.get c, m) is).2 a = M' a) :
    ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs g' (off + (P.assemble is).length) c' m' M' ∧ (K.get c', m') = P.run (K.get c, m) is := by
  have goes := passes.goes
  obtain ⟨path, loaded⟩ := go_on K room.own goes sits b.at_ b.loaded b.pc
    (fun a h => (looks a h).imp .inl fun h => .inr (.inl h)) fun a h => .inl (stores a h)
  have e : K.get (K.set c (P.run (K.get c, m) is).1) = (P.run (K.get c, m) is).1 := K.get_set ..
  refine ⟨_, _, path, ⟨?_, b.text.along K room.text path fun a h => Chip.run_other fun h' => h (.inl (stores a h')), Nat.dvd_add b.at_ (Chip.assemble_even _), ?_, ?_, fun q hq => ?_,
    K.ready_set _ b.ready, ?_, ?_, mem, fun a h => ?_⟩, Prod.ext e rfl⟩
  · rw [e]; exact loaded
  · rw [e, Chip.run_pc goes, b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [e]; exact passes.sp.trans b.sp
  · rw [e]; exact (passes.kept q (mine_theirs hq)).trans (b.kept q hq)
  · rw [e]; exact has
  · rw [e]; exact got
  · exact (Chip.run_other fun h' => h (.inl (stores a h'))).trans (b.rest a h)

/-- A jump, inside the function's own code. `c'` is the core after it. -/
theorem Between.jump {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) {i : P.Instr} (sits : Sits whole (P.bytes i) off) {off' : Nat} (at_ : P.even ∣ off')
    (able : P.able (K.get c) i) (none_ : ∀ a, ¬ P.loads (K.get c) i a ∧ ¬ P.stores (K.get c) i a)
    (is : (P.exec (K.get c) m i).2 = m ∧ P.sp (P.exec (K.get c) m i).1 = P.sp (K.get c) ∧ ∀ q, P.r (P.exec (K.get c) m i).1 q = P.r (K.get c) q)
    (to : P.pc (P.exec (K.get c) m i).1 = place + BitVec.ofNat 64 off') :
    ∃ c', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ gs g off' c' m M ∧
      K.get c' = (P.exec (K.get c) m i).1 := by
  obtain ⟨path, loaded⟩ := one_of K room.own sits b.at_ b.loaded b.pc able (fun a h => ((none_ a).1 h).elim) fun a h => ((none_ a).2 h).elim
  obtain ⟨mem, sp, regs⟩ := is
  have e : K.get (K.set c (P.exec (K.get c) m i).1) = (P.exec (K.get c) m i).1 := K.get_set ..
  rw [mem] at path loaded
  refine ⟨_, path, ⟨by rw [e]; exact loaded, b.text.along K room.text path fun _ _ => rfl, at_, by rw [e]; exact to, by rw [e, sp]; exact b.sp, fun q hq => ?_, K.ready_set _ b.ready, ?_, ?_, b.off_, b.rest⟩, e⟩
  · rw [e, regs]; exact b.kept q hq
  · rw [e]; intro i hi; rw [regs]; exact b.has i hi
  · rw [e]; intro k hk; rw [regs]; exact b.got k hk

/-- **Calling a function**, another one or the same one. All that's used about it is what it promises.

**Math:** if the state is right before the call and the other code Works for its argument, then it's right after the call, one step further on

**English:** a function calls another one in the middle of its own work. Afterwards it has the answer, and everything that it still needs is where it was.

**Goal:** a function of Lean's is hardly ever alone, and most of what it does is calling others. With this, each function gets its proof once, and everybody who calls it goes by the promise.

**If:**
- `b`: before the call, everything is as it has to be between two steps.
- `room`, `free`: the code, the stack and the memory that came in don't share a box.
- `even`: the stack pointer is at a place that the chip allows.
- `count`: no more values came in than there are registers for them.
- `there`, `begins`, `aligned`, `inside`: the other function's code is in the same piece of code, from `begin` on, and it starts somewhere in there.
- `short`, `small`: the code and the stack are small enough, so every jump gets where it has to go.
- `at_`: the call goes to that place.
- `sits`: the instructions for this step are here.
- `later`: if the promise needs it, the other function's code comes behind this one's.
- `enough`: there's enough stack for the call.
- `lt0`, `le2`, `lt`: there are free registers for the answer, which is one or two numbers.
- `few`: the other function takes no more values than there are registers for them.
- `ok`: the compiler checked that the numbers for it can be worked out.
- `answers`: the other function keeps its promise.
- `true_`: the caller's account is right about the memory that it hands over.
- `within`: the caller only hands over what it has.

**Proof:** the other function's promise, and nothing else about it. The caller is somewhere in its code, and all is in order: its numbers are in their registers, and there's enough stack left.
- `giveIn, lentIn`, `giveMine, lentMine, backPart, noTwice`: what the other function gets is in memory, and it's the caller's to give.
  Why: the account has a line for this call, and that's what the line says.
- `csp`, `r31`, `down16`, `enough₁`, `enough₂`, `stackIs`: the call fits on the stack.
  Why: the compiler counted how much this function puts there and how much the other one needs. `omega` compares that with what there is.
- `goes₁, v₁, sp₁, k₁, w₁, l₁, saved₁`, `path₁, loaded₁`, `pc₁`, `at₁`, `mem₁`: put away what has to survive, and get the argument ready.
  Why: the other function may use the same registers. So the code puts what it still needs on its own part of the stack, and the argument in the registers where the other one looks for it. The chip
  has the proof that this works.
- `total`, `sits₁, sits`, `sits₂, sits₃`: a call is three pieces of code, one after the other: before it, the call itself, and behind it.
  Why: that's how the compiler writes it.
- `beginLt`, `callLong`, `callPos`, `able₂, l₂, w₂, does₂`, `e₁`, `path₂, loaded₂`, `mem₂`, `mem₂'`, `e₂`: the call instruction jumps there and leaves the address to come back to.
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
theorem Between.call {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (even : K.even (P.sp (K.get s₀.1))) (count : (Passed.words 64 x).length ≤ P.limits.args)
    {theirCode : Entry} {begin : Nat} (there : Sits whole theirCode.bytes begin) (begins : P.even ∣ begin) (short : whole.length < P.reach) (small : n < 2 ^ 31)
    {start : Option Nat → Nat} {f : Option Nat} (at_ : start f = begin + theirCode.at_) (aligned : P.even ∣ start f) (inside : start f < P.reach) {far : Prop} {args : List Num} {kept info : Nat}
    (sits : Sits whole (P.assemble (P.stepCode start (Passed.words 64 x).length off g (.call f args kept info))) off)
    (later : far → off + (P.assemble (P.stepCode start (Passed.words 64 x).length off g (.call f args kept info))).length < begin)
    (enough : P.frame (Passed.words 64 x).length g args (gs[info]?.getD default).stack ≤ n)
    (lt0 : g < P.limits.room (Passed.words 64 x).length) (le2 : kept ≤ 2) (lt : g + kept ≤ P.limits.room (Passed.words 64 x).length) (few : args.length ≤ P.limits.args)
    (ok : args.all (·.ok P.limits (Passed.words 64 x).length g (P.limits.room (Passed.words 64 x).length - g - 1)) = true)
    (answers : Answers T theirCode far (args.map (·.eval (Passed.words 64 x) gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept)
    (true_ : (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Right M)
    (within : (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (g + kept)
        (off + (P.assemble (P.stepCode start (Passed.words 64 x).length off g (.call f args kept info))).length) c' m' M' ∧
      (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Does M M' := by
  obtain ⟨β, γ, _, _, x', y', promise, words, answer, second, gave, lent, back⟩ := answers
  simp only [Step.act, ← gave, ← lent, ← back] at true_ within ⊢
  generalize (gs[info]?.getD default).stack = theirs_ at *
  obtain ⟨giveIn, lentIn⟩ := true_
  obtain ⟨giveMine, lentMine, backPart, noTwice⟩ := within
  classical
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = P.sp (K.get s₀.1) := ⟨_, rfl⟩
  have csp : P.sp (K.get c) = sp := b.sp.trans hsp.symm
  rw [← hsp] at even
  have r31 := P.reach_le
  -- Put away what has to survive, and get the argument ready.
  obtain ⟨goes₁, v₁, sp₁, k₁, w₁, l₁, saved₁⟩ := P.around.before_right (s := (K.get c, m)) (gs := gs) count lt0 few ok b.has b.got (by rw [csp]; exact K.even_level even)
  have down16 := P.around.down_even count lt0 few
  obtain ⟨N, hN⟩ : ∃ N, N = (Passed.words 64 x).length := ⟨_, rfl⟩
  rw [← hN] at count sits later enough lt lt0 ok down16 goes₁ v₁ sp₁ k₁ w₁ l₁ saved₁ ⊢
  simp only [csp] at sp₁ w₁ l₁ saved₁
  unfold frame at enough
  obtain ⟨p, hp⟩ : ∃ p, p = P.around.down N g args := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = P.around.over N g args := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = P.calls.slip := ⟨_, rfl⟩
  have downIs {a : Word} (h : ¬ (0 < depth sp a ∧ depth sp a ≤ P.around.down N g args)) : ¬ (0 < depth sp a ∧ depth sp a ≤ p) := by rwa [hp]
  rw [← hp, ← hk, ← hu] at enough
  rw [← hp, ← hu] at down16
  rw [← hp] at sp₁
  rw [← hp, ← hk] at w₁ l₁
  have enough₁ : p + k ≤ n := by omega
  have enough₂ : p + (u + theirs_) ≤ n := by omega
  let from_ := off + (P.assemble (P.around.before N g args)).length
  have total : P.assemble (P.stepCode start N off g (.call f args kept info)) = P.assemble (P.around.before N g args) ++
      (P.bytes (P.call (start f) from_) ++ P.assemble (P.around.behind N g args kept)) := by
    simp only [stepCode, Chip.assemble_append, List.append_assoc]; simp [Chip.assemble, from_]
  rw [total] at sits later ⊢
  obtain ⟨sits₁, sits⟩ := sits.split
  obtain ⟨sits₂, sits₃⟩ := sits.split
  have stackIs (a : Word) : T.stack s₀.1 n a ↔ 0 < depth sp a ∧ depth sp a ≤ n := by
    rw [K.stack, ← hsp, row_depth (Nat.le_refl _) (by omega)]; omega
  obtain ⟨path₁, loaded₁⟩ := go_on K room.own goes₁ sits₁ b.at_ b.loaded b.pc (fun a h => .inl (.inr ((stackIs a).2 (by have := l₁ a h; omega))))
    fun a h => .inr ((stackIs a).2 (by have := w₁ a h; omega))
  have pc₁ := Chip.run_pc goes₁
  rw [show P.pc (K.get c, m).1 = _ from b.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₁
  have at₁ : P.even ∣ from_ := Nat.dvd_add b.at_ (Chip.assemble_even _)
  have mem₁ (a : Word) (h : ¬ T.stack s₀.1 n a) : (P.run (K.get c, m) (P.around.before N g args)).2 a = m a :=
    Chip.run_other fun h' => h ((stackIs a).2 (by have := w₁ a h'; omega))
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
    (by rw [e₁]; exact able₂) (fun a h => by rw [e₁] at h; exact (l₂ a h).elim) (fun a h => .inr ((stackIs a).2 (by
      rw [e₁] at h; have h := w₂ a h
      rw [sp₁, sub_sub, row_depth (by omega) (by omega)] at h; omega)))
  rw [e₁, K.set_set] at path₂
  rw [e₁] at loaded₂
  have mem₂ (a : Word) (h : ¬ (p < depth sp a ∧ depth sp a ≤ n)) : (P.exec s₁.1 s₁.2 (P.call (start f) from_)).2 a = s₁.2 a := by
    refine P.exec_other fun h' => h ?_
    have h' := w₂ a h'
    rw [sp₁, sub_sub, row_depth (by omega) (by omega)] at h'; omega
  let next := place + BitVec.ofNat 64 (from_ + P.callLength)
  generalize P.exec s₁.1 s₁.2 (P.call (start f) from_) = s₂ at *
  obtain ⟨k₂, m₂⟩ := s₂
  dsimp only at sp₂ r₂ pc₂ back₂ path₂ loaded₂ mem₂
  have mem₂' (a : Word) (h : ¬ T.stack s₀.1 n a) : m₂ a = M a :=
    (mem₂ a fun h' => h ((stackIs a).2 (by omega))).trans ((mem₁ a h).trans (b.off_ a h))
  let c₂ := K.set c k₂
  have e₂ : K.get c₂ = k₂ := K.get_set ..
  -- It's a proper call of the other function.
  have theirStack (a : Word) : T.stack c₂ theirs_ a ↔ p + u < depth sp a ∧ depth sp a ≤ p + u + theirs_ := by
    rw [K.stack, e₂, sp₂, sub_sub, row_depth (by omega) (by omega)]; omega
  have theirSlip (a : Word) : T.slip c₂ a ↔ (p < depth sp a ∧ depth sp a ≤ p + u) ∨ T.Runs a := by
    rw [K.slip, ← hu, e₂, sp₂, row_depth (by omega) (by omega)]; exact or_congr (by omega) Iff.rfl
  have stackOk (a : Word) (h : T.stack c₂ theirs_ a) : T.stack s₀.1 n a := (stackIs a).2 (by have := (theirStack a).1 h; omega)
  have slipOk (a : Word) (h : T.slip c₂ a) : T.stack s₀.1 n a ∨ T.Runs a := ((theirSlip a).1 h).imp (fun h => (stackIs a).2 (by omega)) id
  have text₂ : Loaded P.toChip T.text T.base (K.get c₂) m₂ := b.text.along (s := (c, m)) K room.text (path₁.trans path₂) fun a h =>
    (mem₂ a fun h' => h (.inr ((stackIs a).2 (by omega)))).trans (mem₁ a fun h' => h (.inr h'))
  have nwords : (Passed.words 64 x').length = args.length := by rw [words, List.length_map]
  have call : Enters T theirCode (place + BitVec.ofNat 64 begin) next x' (c₂, m₂) theirs_ := by
    refine ⟨fun k hk => ?_, by rw [K.pc, e₂, pc₂, at_, BitVec.ofNat_add, BitVec.add_assoc], ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨⟨fun a ha => ?_, ?_, ?_⟩, ?_, ?_⟩, text₂⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => K.there .., K.enough ..⟩
    · rw [K.code]; show m₂ _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded₂.bytes _ (by have := there.long; omega)]; exact there.get k hk
    · have hi' : i < args.length := nwords ▸ hi
      have val : (Passed.words 64 x')[i] = args[i].eval (Passed.words 64 x) gs := by simp only [words, List.getElem_map]
      have lim : i < P.limits.args := by omega
      refine (K.argument i (by rw [P.args_is]; exact lim) c₂).trans ?_
      rw [val, ← v₁ i hi', e₂, P.argument_is i lim]
      exact congrArg some (r₂ _ (.inl (P.param_own i lim)) (P.few_link _ (P.param_own i lim)))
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
    · exact fun h => ((theirSlip a).1 h).elim (fun h => by have := (theirStack a).1 ha; omega) (room.text.apart a (.inr (stackOk a ha)))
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
  have mem₄ (a : Word) (h : ¬ (Passed.memory x').Has a) (h' : ¬ T.stack c₂ theirs_ a) : m₄ a = m₂ a := others a h h'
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
    refine P.around.saved_same count lt0 few saved₁ fun a h h' => ?_
    rw [← hp] at h'
    have inStack := (stackIs a).2 ⟨h, by omega⟩
    refine (mem₄ a (fun h => (free a inStack).1 (giveMine a h)) fun h => ?_).trans (mem₂ a (by omega))
    have := (theirStack a).1 h; omega
  -- Keep the answer, and get the registers back.
  obtain ⟨goes₅, w₅, l₅, sp₅, p₅, k₅, a₅, a₅', link₅, r₅⟩ := P.around.behind_right (s := (K.get c₄, m₄)) (args := args) (kept := kept) count lt0 few le2 lt (by rw [← hp]; exact sp₄)
    (K.even_level even) saved₄
  obtain ⟨path₅, loaded₅⟩ := go_on K room.own goes₅ sits₃ (Nat.dvd_add at₁ (P.call_length (start f) from_ ▸ P.bytes_even _)) loaded₄ pc₄
    (fun a h => .inl (.inr ((stackIs a).2 (by have := l₅ a h; omega)))) fun a h => (w₅ a h).elim
  have pc₅ := Chip.run_pc goes₅
  rw [show P.pc (K.get c₄, m₄).1 = _ from pc₄, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₅
  have m₅ : (P.run (K.get c₄, m₄) (P.around.behind N g args kept)).2 = m₄ := funext fun a => Chip.run_other (w₅ a)
  rw [m₅] at path₅ loaded₅
  generalize (P.run (K.get c₄, m₄) (P.around.behind N g args kept)).1 = k₆ at *
  have e₆ : K.get (K.set c₄ k₆) = k₆ := K.get_set ..
  let M' : Mem 64 := fun a => if T.stack s₀.1 n a then M a else m₄ a
  have off' (a : Word) (h : ¬ T.stack s₀.1 n a) : M' a = m₄ a := by simp only [M', h, ite_false]
  have all := path₁.trans (path₂.trans (path₄.trans path₅))
  have rest₄ (a : Word) (h : ¬ Mine x n s₀ a) : m₄ a = m a := (mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))).trans ((mem₂ a fun h' =>
      h (.inr ((stackIs a).2 (by omega)))).trans (mem₁ a fun h' => h (.inr h')))
  refine ⟨K.set c₄ k₆, m₄, M', all, ⟨by rw [e₆]; exact loaded₅, b.text.along K room.text all rest₄, ?_, ?_, by rw [e₆, ← hsp]; exact sp₅, fun q hq => ?_, K.ready_set _ ready₄, ?_, ?_, fun a h => (off' a h).symm, fun a h => ?_⟩,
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
  · rw [e₆]; intro i hi
    exact (p₅ i (hN ▸ hi)).trans (b.has i hi)
  · rw [e₆, ← hN]; intro k hk
    by_cases h : k < g
    · exact (k₅ k h).trans (hN ▸ b.got k h)
    · by_cases e : k = g
      · subst e; exact (a₅ (by omega)).trans (result₄ 0 (by decide) (answer (by omega)))
      · have h2 : 2 ≤ kept := by omega
        have : k = g + 1 := by omega
        subst this; exact (a₅' h2).trans (result₄ 1 (by decide) (second h2))
  · exact (rest₄ a h).trans (b.rest a h)
  · by_cases h' : T.stack s₀.1 n a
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
theorem Between.step {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (count : (Passed.words 64 x).length ≤ P.limits.args) {start : Option Nat → Nat} {fns : List Fn} (h : Step) (notCall : ∀ f args kept info, h ≠ .call f args kept info) (notForget : ∀ keep, h ≠ .forget keep)
    (sits : Sits whole (P.assemble (P.stepCode start (Passed.words 64 x).length off g h)) off)
    (le : g ≤ P.limits.room (Passed.words 64 x).length) (ok : h.ok P.limits fns.length (Passed.words 64 x).length g = true) (itself : Entry) (gets : Gets T itself fns (Passed.words 64 x) gs g [h])
    (true_ : (h.act (Passed.words 64 x) gs g).Right M) (within : (h.act (Passed.words 64 x) gs g).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (h.after g) (off + (P.assemble (P.stepCode start (Passed.words 64 x).length off g h)).length) c' m' M' ∧
      (h.act (Passed.words 64 x) gs g).Does M M' := by
  generalize hN : (Passed.words 64 x).length = N at *
  have hasx := b.has; have gotx := b.got
  rw [hN] at gotx
  have few : (Passed.words 64 x).length ≤ P.limits.args := hN ▸ count
  -- Working out a number, for this argument.
  have num (e : Num) (d room : Nat) (s : P.Core × Mem 64) (lo : g ≤ d) (hi : 0 < room → d + room ≤ P.limits.room N) (ok : e.ok P.limits N g room = true)
      (has : P.Has (Passed.words 64 x) s.1) (got : P.HasGot N gs g s.1) := by
    have := Numbers.code_right (N := P.toNumbers) few e d room s (hN ▸ le) lo (hN ▸ hi) (hN ▸ ok) has (hN ▸ got)
    rw [hN] at this; exact this
  -- Loading: a byte or eight, into the next free register.
  have load {i : P.Instr} {p : Place} (lt : g < P.limits.room N) (okb : p.base.ok P.limits N g (P.limits.room N - g) = true) (plain : P.Plain i) (none_ : ∀ c a, ¬ P.stores c i a)
      (looks : ∀ a, P.loads (P.run (K.get c, m) (P.code N p.base g)).1 i a → (Passed.memory x).Has a ∨ Passed.Lends x a)
      (gives : ∀ u : P.Core × Mem 64, u.2 = m → P.r u.1 (P.reg N p.base g) = p.base.eval (Passed.words 64 x) gs →
        P.r (P.exec u.1 u.2 i).1 (P.work N g) = (gs[g]?.getD default).value.full ∧ ∀ q, q ≠ P.work N g → P.r (P.exec u.1 u.2 i).1 q = P.r u.1 q)
      (sits : Sits whole (P.assemble (P.code N p.base g ++ [i])) off) :
      ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ gs (g + 1) (off + (P.assemble (P.code N p.base g ++ [i])).length) c' m' M := by
    obtain ⟨qb, vb, rb, kb⟩ := num p.base g _ (K.get c, m) (Nat.le_refl _) (by omega) okb hasx gotx
    have quiet (a : Word) : ¬ P.Stores (K.get c, m) (P.code N p.base g ++ [i]) a := by
      rw [Chip.stores_append]; rintro (h | h | h)
      · exact qb.stores _ h
      · exact none_ _ _ h
      · exact h
    obtain ⟨g1, g2⟩ := gives (P.run (K.get c, m) (P.code N p.base g)) qb.mem vb
    have all : P.run (K.get c, m) (P.code N p.base g ++ [i]) = P.exec (P.run (K.get c, m) (P.code N p.base g)).1 (P.run (K.get c, m) (P.code N p.base g)).2 i := by
      rw [Chip.run_append]; rfl
    have same (q : P.Reg) (hq : P.rank N q ≤ g) : P.r (P.run (K.get c, m) (P.code N p.base g ++ [i])).1 q = P.r (K.get c) q := by
      rw [all]; exact (g2 q (Numbers.rank_ne count lt hq)).trans (kb q hq)
    refine Exists.elim (b.go room (is := P.code N p.base g ++ [i]) (g' := g + 1) (M' := M) (qb.toPasses.append (plain.passes _)) sits ?_ (fun a h => (quiet a h).elim) ?_ ?_
      fun a h => (Chip.run_other (quiet a)).trans (b.off_ a h)) fun c' ⟨m', path, b', _⟩ => ⟨c', m', path, b'⟩
    · intro a ha
      rcases (Chip.looks_append ..).1 ha with ha | ha | ha
      · exact (qb.looks _ ha).elim
      · exact looks a ha
      · exact ha.elim
    · exact hasx.keep few (d := g) (hN ▸ same)
    · rw [hN]; intro k hk
      by_cases e : k = g
      · subst e; rw [all]; exact g1
      · exact (same _ (by rw [P.rank_work N count k (by omega)]; omega)).trans (gotx k (by omega))
  -- And storing.
  have store {i : P.Instr} {p : Place} {v : Num} (okv : v.ok P.limits N g (P.limits.room N - g) = true) (okb : p.base.ok P.limits N g (P.limits.room N - g - 1) = true)
      (plain : P.Plain i) (none_ : ∀ c a, ¬ P.loads c i a) (mem_ : Mem 64 → Mem 64) (off_ : ∀ a, m a = M a → mem_ m a = mem_ M a)
      (gives : ∀ u : P.Core × Mem 64, u.2 = m → P.r u.1 (P.reg N p.base (g + 1)) = p.base.eval (Passed.words 64 x) gs → P.r u.1 (P.reg N v g) = v.eval (Passed.words 64 x) gs →
        (∀ a, P.stores u.1 i a → (Passed.memory x).Has a) ∧ (∀ q, P.r (P.exec u.1 u.2 i).1 q = P.r u.1 q) ∧ (P.exec u.1 u.2 i).2 = mem_ m)
      (sits : Sits whole (P.assemble (P.code N v g ++ P.code N p.base (g + 1) ++ [i])) off) :
      ∃ c' m', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ gs g (off + (P.assemble (P.code N v g ++ P.code N p.base (g + 1) ++ [i])).length) c' m' (mem_ M) := by
    obtain ⟨qv, vv, rv, kv⟩ := num v g _ (K.get c, m) (Nat.le_refl _) (by omega) okv hasx gotx
    obtain ⟨qb, vb, rb, kb⟩ := num p.base (g + 1) _ (P.run (K.get c, m) (P.code N v g)) (by omega) (by omega) okb (hasx.keep few (d := g) (by rw [hN]; exact kv)) (gotx.keep count le (Nat.le_refl _) kv)
    have two : P.Calm (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1)) := qv.append qb
    have split : P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1)) = P.run (P.run (K.get c, m) (P.code N v g)) (P.code N p.base (g + 1)) := Chip.run_append ..
    obtain ⟨g1, g2, g3⟩ := gives (P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1))) two.mem (by rw [split]; exact vb) (by rw [split, kb _ (by omega)]; exact vv)
    have all : P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1) ++ [i]) = P.exec (P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1))).1
        (P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1))).2 i := by rw [Chip.run_append]; rfl
    have same : ∀ q, P.rank N q ≤ g → P.r (P.run (K.get c, m) (P.code N v g ++ P.code N p.base (g + 1) ++ [i])).1 q = P.r (K.get c) q := by
      intro q hq; rw [all, g2, split]; exact (kb q (by omega)).trans (kv q hq)
    refine Exists.elim (b.go room (is := P.code N v g ++ P.code N p.base (g + 1) ++ [i]) (g' := g) (M' := mem_ M) (two.toPasses.append (plain.passes _)) sits ?_ ?_ ?_ ?_ fun a h => ?_)
      fun c' ⟨m', path, b', _⟩ => ⟨c', m', path, b'⟩
    · intro a ha
      rcases (Chip.looks_append ..).1 ha with ha | ha | ha
      · exact (two.looks _ ha).elim
      · exact (none_ _ _ ha).elim
      · exact ha.elim
    · intro a ha
      rcases (Chip.stores_append ..).1 ha with ha | ha | ha
      · exact (two.stores _ ha).elim
      · exact g1 a ha
      · exact ha.elim
    · exact hasx.keep few (d := g) (by rw [hN]; exact same)
    · rw [hN]; exact gotx.keep count le (Nat.le_refl _) same
    · rw [all, g3]; exact off_ a (b.off_ a h)
  have ownWork (h : g < P.limits.room N) := P.work_own N count g h
  have ownBase {p : Place} {d room : Nat} (lo : g ≤ d) (hi : 0 < room → d + room ≤ P.limits.room N) (ok : p.base.ok P.limits N g room = true) : P.Own (P.reg N p.base d) :=
    (Numbers.reg_rank count le lo hi _ ok).1
  cases h with
  | call f args kept info => exact (notCall f args kept info rfl).elim
  | forget keep => exact (notForget keep rfl).elim
  | load p =>
    simp only [Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okb, near⟩ := ok
    obtain ⟨plain, none_, looks, does⟩ := P.load_right (ownWork lt) (ownBase (Nat.le_refl _) (by omega) okb) near
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : m (p.eval (Passed.words 64 x) gs) = v := by
      rw [b.off_ _ fun h => (within.elim (free _ h).1 (free _ h).2)]
      exact (show M _ = _ from true_).trans (by rw [is]; rfl)
    obtain ⟨-, vb, -⟩ := num p.base g _ (K.get c, m) (Nat.le_refl _) (by omega) okb hasx gotx
    obtain ⟨c', m', path, b'⟩ := load lt okb plain none_ (fun a ha => by rw [looks, place_right vb] at ha; rw [ha]; exact within) (fun u hu hb => by
      refine ⟨((does _ _).1).trans ?_, (does _ _).2⟩
      rw [place_right hb, hu, seen, is]; rfl) sits
    exact ⟨c', m', M, path, b', rfl⟩
  | loadWord p =>
    simp only [Step.ok, Place.wide, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okb, near⟩ := ok
    obtain ⟨plain, none_, looks, does⟩ := P.loadWord_right (ownWork lt) (ownBase (Nat.le_refl _) (by omega) okb) near
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : wordAt m (p.eval (Passed.words 64 x) gs) = v := by
      refine wordAt_is fun a ha => ?_
      rw [b.off_ _ fun h => ((within a ha).elim (free _ h).1 (free _ h).2)]
      exact (true_ a ha).trans (by rw [is]; rfl)
    obtain ⟨-, vb, -⟩ := num p.base g _ (K.get c, m) (Nat.le_refl _) (by omega) okb hasx gotx
    obtain ⟨c', m', path, b'⟩ := load lt okb plain none_ (fun a ha => by rw [looks, place_right vb] at ha; exact within a ha) (fun u hu hb => by
      refine ⟨((does _ _).1).trans ?_, (does _ _).2⟩
      rw [place_right hb, hu, seen, is]; rfl) sits
    exact ⟨c', m', M, path, b', rfl⟩
  | store p v =>
    simp only [Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨okv, okb, near⟩ := ok
    obtain ⟨plain, none_, stores, does⟩ := P.store_right (v := P.reg N v g) (ownBase (Nat.le_succ g) (by omega) okb) near
    obtain ⟨c', m', path, b'⟩ := store okv okb plain none_ (fun m a => if a = p.eval (Passed.words 64 x) gs then v.low (Passed.words 64 x) gs else m a)
      (fun a h => by rw [h]) (fun u hu hb hv => ⟨fun a ha => by rw [stores, place_right hb] at ha; rw [ha]; exact within, (does _ _).1, by
        rw [(does _ _).2, place_right hb, hv, hu, Num.low]⟩) sits
    exact ⟨c', m', _, path, b', rfl⟩
  | storeWord p v =>
    simp only [Step.ok, Place.wide, Bool.and_eq_true] at ok
    obtain ⟨okv, okb, near⟩ := ok
    obtain ⟨plain, none_, stores, does⟩ := P.storeWord_right (v := P.reg N v g) (ownBase (Nat.le_succ g) (by omega) okb) near
    obtain ⟨c', m', path, b'⟩ := store okv okb plain none_ (fun m => putWord m (p.eval (Passed.words 64 x) gs) (v.eval (Passed.words 64 x) gs))
      (fun a h => by simp only [putWord]; rw [h]) (fun u hu hb hv => ⟨fun a ha => by rw [stores, place_right hb] at ha; exact within a ha, (does _ _).1, by
        rw [(does _ _).2, place_right hb, hv, hu]⟩) sits
    exact ⟨c', m', _, path, b', rfl⟩

  | note v =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨lt, okv⟩ := ok
    obtain ⟨is, -⟩ := gets
    obtain ⟨qv, vv, -, kv⟩ := num v g _ (K.get c, m) (Nat.le_refl _) (by omega) okv hasx gotx
    obtain ⟨qm, vm, km⟩ := P.move_right (a := P.reg N v g) (ownWork lt) (P.run (K.get c, m) (P.code N v g))
    have q := qv.append qm
    have same (r : P.Reg) (hr : P.rank N r ≤ g) : P.r (P.run (K.get c, m) (P.code N v g ++ P.move (P.work N g) (P.reg N v g))).1 r = P.r (K.get c) r := by
      rw [Chip.run_append]; exact (km r (Numbers.rank_ne count lt hr)).trans (kv r hr)
    obtain ⟨c', m', path, b', -⟩ := b.go room (g' := g + 1) (M' := M) q.toPasses sits (fun a h => (q.looks _ h).elim) (fun a h => (q.stores _ h).elim)
      (hasx.keep few (d := g) (hN ▸ same)) (by
        rw [hN]; intro k hk
        by_cases e : k = g
        · subst e; rw [Chip.run_append]; exact vm.trans (vv.trans (by rw [is]; rfl))
        · exact (same _ (by rw [P.rank_work N count k (by omega)]; omega)).trans (gotx k (by omega)))
      (fun a h => by rw [q.mem]; exact b.off_ a h)
    exact ⟨c', m', M, path, b', fun _ _ => rfl, fun _ _ h => nomatch h⟩

/-! ## Choosing -/

/-- The code for a question compares two numbers that say the answer, and touches only its own registers. -/
theorem cond_right {xs : List Word} (few : xs.length ≤ P.limits.args) {gs : List (Got 64)} {g : Nat} (q : Cond) (s : P.Core × Mem 64) (le : g ≤ P.limits.room xs.length)
    (ok : condOk P.limits xs.length g q = true) (has : P.Has xs s.1) (got : P.HasGot xs.length gs g s.1) :
    P.Calm s (P.condCode xs.length g q) ∧
      (∃ v w, P.Compared (P.run s (P.condCode xs.length g q)).1 v w ∧ ((if q.isSame then v = w else v.toNat < w.toNat) ↔ q.holds xs gs)) ∧
      ∀ r, P.rank xs.length r ≤ g → P.r (P.run s (P.condCode xs.length g q)).1 r = P.r s.1 r := by
  -- One number that has to be worked out, and one that's inside of the instruction.
  have one {a : Num} {v room : Nat} {i : P.Instr} (h : P.compareWith (P.reg xs.length a g) v = some i) (hi : 0 < room → g + room ≤ P.limits.room xs.length)
      (oka : a.ok P.limits xs.length g room = true) (small : v < P.limits.number) :
      P.Calm s (P.code xs.length a g ++ [i]) ∧ P.Compared (P.run s (P.code xs.length a g ++ [i])).1 (a.eval xs gs) ((Num.lit v).eval xs gs) ∧
        ∀ r, P.rank xs.length r ≤ g → P.r (P.run s (P.code xs.length a g ++ [i])).1 r = P.r s.1 r := by
    obtain ⟨qa, va, -, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g room s le (Nat.le_refl _) hi oka has got
    obtain ⟨qc, does⟩ := P.compareWith_right h small (Numbers.reg_rank few le (Nat.le_refl _) hi a oka).1
    refine ⟨qa.append (qc.calm _), ?_, fun r hr => ?_⟩
    · rw [Chip.run_append]
      have := (does (P.run s (P.code xs.length a g)).1 (P.run s (P.code xs.length a g)).2).1
      rw [va] at this; exact this
    · rw [Chip.run_append]; exact ((does _ _).2 r).trans (ka r hr)
  unfold condCode
  split
  · next a i h =>
    obtain ⟨⟨a, v⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.1 h; cases h
    have ⟨small, room, few', oka⟩ : v < P.limits.number ∧ ∃ room, (0 < room → g + room ≤ P.limits.room xs.length) ∧ a.ok P.limits xs.length g room = true := by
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
    have ok : (Cond.first q).ok P.limits xs.length g (P.limits.room xs.length - g) = true ∧
        (Cond.second q).ok P.limits xs.length g (P.limits.room xs.length - g - 1) = true := by
      rcases condOk_is ok with ⟨a, v, e, fits, _⟩ | ok
      · have := P.compares_right (a := P.reg xs.length a g) fits
        simp only [condWith, e, Option.bind_some, Option.map_eq_none_iff] at none_
        rw [none_] at this; cases this
      · exact ok
    have is : (if q.isSame then (Cond.first q).eval xs gs = (Cond.second q).eval xs gs else ((Cond.first q).eval xs gs).toNat < ((Cond.second q).eval xs gs).toNat) ↔ q.holds xs gs := by
      cases q <;> exact Iff.rfl
    generalize Cond.first q = a at *
    generalize Cond.second q = b at *
    obtain ⟨qa, va, ra, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g (P.limits.room xs.length - g) s le (Nat.le_refl _) (by omega) ok.1 has got
    obtain ⟨qb, vb, rb, kb⟩ := Numbers.code_right (N := P.toNumbers) few b (g + 1) (P.limits.room xs.length - g - 1) (P.run s (P.code xs.length a g)) le (by omega) (by omega) ok.2
      (has.keep few ka) (got.keep few le (Nat.le_refl _) ka)
    obtain ⟨qc, does⟩ := P.compare_right (P.reg xs.length a g) (P.reg xs.length b (g + 1))
    refine ⟨(qa.append qb).append (qc.calm _), ⟨_, _, ?_, is⟩, fun r hr => ?_⟩
    · rw [Chip.run_append, Chip.run_append]
      have := (does (P.run (P.run s (P.code xs.length a g)) (P.code xs.length b (g + 1))).1 (P.run (P.run s (P.code xs.length a g)) (P.code xs.length b (g + 1))).2).1
      rw [kb _ (by omega), va, vb] at this; exact this
    · rw [Chip.run_append, Chip.run_append]
      exact ((does _ _).2 r).trans ((kb r (by omega)).trans (ka r hr))

/-- Every way through the code ends with an instruction. -/
theorem tree_pos (start : Option Nat → Nat) (N : Nat) (t : Tree) (off g : Nat) (l : List Nat) : 0 < (P.assemble (P.treeCode start N off g l t)).length := by
  have one (i : P.Instr) : P.assemble [i] = P.bytes i := List.append_nil _
  induction t generalizing off g l with
  | step s rest ih =>
    cases s <;> (simp only [treeCode, Chip.assemble_append, List.length_append]; exact Nat.lt_of_lt_of_le (ih _ _ _) (Nat.le_add_left ..))
  | choose c yes no ihy ihn =>
    simp only [treeCode, Chip.assemble_append, List.length_append]
    have := ihy (off + (P.assemble (P.condCode N l.length (c.at_ l))).length + P.skipLength) g l; omega
  | done => rw [treeCode, Chip.assemble_append, List.length_append, one]; have := P.bytes_pos P.ret; omega
  | again args =>
    rw [treeCode, Chip.assemble_append, List.length_append, one]
    have := P.bytes_pos (P.jump (start none) (off + (P.assemble (P.moves N l.length (changed (args.map (·.at_ l))))).length)); omega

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

/-- By its place or by its number, it's the same number. -/
theorem at_eval {L : Limits} {xs : List Word} {n room : Nat} {l : List Nat} {gs gs' : List (Got 64)} (v : Views l gs gs') (e : Num) (ok : (e.at_ l).ok L n l.length room = true) :
    (e.at_ l).eval xs gs' = e.eval xs gs := by
  induction e generalizing room with
  | arg | lit => rfl
  | got k =>
    have h : l.idxOf k < l.length := by simpa [Num.at_, Num.ok] using ok
    simp only [Num.at_, Num.eval]; rw [v _ h, List.getElem_idxOf h]
  | two op a b iha ihb =>
    simp only [Num.at_, Num.ok, Bool.and_eq_true, Bool.or_eq_true] at ok
    have same : (b.at_ l).eval xs gs' = b.eval xs gs := by
      rcases ok.2 with inside | ok
      · cases b <;> first | rfl | exact absurd inside Bool.false_ne_true
      · exact ihb ok.1
    simp only [Num.at_, Num.eval]; rw [iha ok.1.2, same]
  | byte a ih | not a ih =>
    simp only [Num.at_, Num.ok, Bool.and_eq_true] at ok
    simp only [Num.at_, Num.eval]; rw [ih ok.2]

theorem at_place {L : Limits} {xs : List Word} {n room : Nat} {l : List Nat} {gs gs' : List (Got 64)} (v : Views l gs gs') (p : Place) (ok : (p.at_ l).base.ok L n l.length room = true) :
    ((p.at_ l).eval xs gs' : Address 64) = p.eval xs gs := by
  have e := at_eval (xs := xs) v p.base ok
  unfold Place.eval Place.number; simp only [Place.at_] at *; rw [e]

/-- What matters of the things are their numbers. -/
theorem Between.view {gs gs' : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (same : ∀ k < g, (gs'[k]?.getD default).value.full = (gs[k]?.getD default).value.full) : Between K x whole place n s₀ gs' g off c m M :=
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

theorem at_cond {L : Limits} {xs : List Word} {n : Nat} {l : List Nat} {gs gs' : List (Got 64)} (v : Views l gs gs') (q : Cond) (ok : condOk L n l.length (q.at_ l) = true) :
    (q.at_ l).holds xs gs' ↔ q.holds xs gs := by
  obtain ⟨⟨_, a⟩, _, b⟩ := condOk_each ok
  cases q <;> (simp only [Cond.at_, Cond.first, Cond.second] at a b; simp only [Cond.at_, Cond.holds]; rw [at_eval v _ a, at_eval v _ b])
theorem at_same (l : List Nat) (q : Cond) : (q.at_ l).isSame = q.isSame := by cases q <;> rfl

/-- **From one point of the function to another**, whichever way it goes.

**Math:** if the function goes from tree t to tree e, then the code goes from the start of the code for t to the start of the code for e

**English:** at each question, the machine code goes on where the function does: at the code for yes, or at the code for no.

**Goal:** Lean's functions decide something nearly everywhere. This says once and for all that the code never takes the wrong branch, so nobody has to show it for each function.

**If:**
- `even`: the stack pointer is at a place that the chip allows.
- `count`: no more values came in than there are registers for them.
- `short`, `small`: the code and the stack are small enough, so every jump gets where it has to go.
- `room`, `free`: the code, the stack and the memory that came in don't share a box.
- `itself`, `there`: each function that this one calls is in the same code, and its place is known.
- `takes`: this is the way that the function goes in Lean.
- `b`, `le`: right now everything is as it has to be between two steps.
- `ok`: the compiler checked that everything fits.
- `gets`: what the function gets on that way is what the loads and the calls give.
- `true_`, `within`: the account of memory has a line for each load, store and call, and the line is right.
- `sits`: the code for this part of the function is here.
- `later`: the functions that it calls come behind it.
- `enough`: there's enough stack for each call on the way.

**Proof:** the function as a tree. Each fork in it has a question, whether two numbers are the same or one is below the other. The code for yes comes right after the question, and the code for no
after that.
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
- `yes`: if the answer is yes, it just goes on.
  Why: the jump does nothing then, and the next byte is the first one of the code for yes.
  - `c', path, b'`: we're at the code for yes.
    Why: `ask` says so, because the answer is yes.
  - `sits`: and that code is there.
    Why: it's one part of the code for the fork.
  - `c'', m'', M'', off', l', path', rest_`: on the way it's in, the rest goes the same way.
    Why: behind a question there's only a smaller tree. So the proof goes on with that one, down to an answer.
  - `part 1`: the two pieces of the run make one.
    Why: the second one begins where the first one ends.
- `no`: if it's no, it jumps over the code for yes.
  Why: the jump goes exactly as far as that code is long. So it lands on the first byte of the code for no.
  - `c', path, b'`: we're at the code for no.
    Why: `ask` says so, because the answer is no.
  - `sits`: and that code is there.
    Why: it's the other part of the code for the fork.
  - `c'', m'', M'', off', l', path', rest_`: on the way it's in, the rest goes the same way.
    Why: there's only a smaller tree left here too.
  - `part 1`: the two pieces of the run make one.
    Why: the second one begins where the first one ends.

Whichever way the function goes, the code goes too. `compile_def` then proves each way by itself. At each fork it has a proof for yes and one for no, and since the answer is one of the two, the claim
holds for everything that can come in. -/
theorem walk {gs : List (Got 64)} {start : Option Nat → Nat} {fns : List Fn} (even : K.even (P.sp (K.get s₀.1))) (count : (Passed.words 64 x).length ≤ P.limits.args)
    (short : whole.length < P.reach) (small : n < 2 ^ 31)
    (room : Rooms T whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (itself : P.even ∣ start none ∧ start none < P.reach) (there : ∀ f (h : f < fns.length), P.There whole fns[f] (start (some f)))
    {g g' : Nat} {t e : Tree} {ss : List Step} (takes : Takes (Passed.words 64 x) gs g t ss g' e) {off : Nat} {l : List Nat} {c : T.chip.Core} {m M : Mem 64}
    (b : Between K x whole place n s₀ (view l gs) l.length off c m M) (le : l.length ≤ P.limits.room (Passed.words 64 x).length)
    (ok : treeOk P.limits fns.length (Passed.words 64 x).length g l t = true)
    (gets : Gets T ⟨whole, start none⟩ fns (Passed.words 64 x) gs g ss) (true_ : AllTrue M (acts (Passed.words 64 x) gs g ss))
    (within : ∀ a ∈ acts (Passed.words 64 x) gs g ss, a.Within (Passed.memory x) (Passed.lent x))
    (sits : Sits whole (P.assemble (P.treeCode start (Passed.words 64 x).length off g l t)) off)
    (later : ∀ f (h : f < fns.length), fns[f].far = true → off + (P.assemble (P.treeCode start (Passed.words 64 x).length off g l t)).length ≤ start (some f) - fns[f].code.at_)
    (enough : P.Enough (Passed.words 64 x).length gs n g l ss) :
    ∃ c' m' M' off' l', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ (view l' gs) l'.length off' c' m' M' ∧ After M (acts (Passed.words 64 x) gs g ss) M' ∧
      Sits whole (P.assemble (P.treeCode start (Passed.words 64 x).length off' g' l' e)) off' ∧ treeOk P.limits fns.length (Passed.words 64 x).length g' l' e = true ∧
      l'.length ≤ P.limits.room (Passed.words 64 x).length := by
  have single (i : P.Instr) : P.assemble [i] = P.bytes i := List.append_nil _
  -- What happens at a question, for both answers.
  have ask {g off : Nat} {l : List Nat} {q : Cond} {yes no : Tree} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ (view l gs) l.length off c m M)
      (le : l.length ≤ P.limits.room (Passed.words 64 x).length) (ok : condOk P.limits (Passed.words 64 x).length l.length (q.at_ l) = true)
      (sits : Sits whole (P.assemble (P.treeCode start (Passed.words 64 x).length off g l (.choose q yes no))) off) (off' : Nat)
      (is : ((q.holds (Passed.words 64 x) gs) ∧ off' = off + (P.assemble (P.condCode (Passed.words 64 x).length l.length (q.at_ l))).length + P.skipLength) ∨
        (¬ (q.holds (Passed.words 64 x) gs) ∧ off' = off + (P.assemble (P.condCode (Passed.words 64 x).length l.length (q.at_ l))).length + P.skipLength +
          (P.assemble (P.treeCode start (Passed.words 64 x).length (off + (P.assemble (P.condCode (Passed.words 64 x).length l.length (q.at_ l))).length + P.skipLength) g l yes)).length)) :
      ∃ c', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ (view l gs) l.length off' c' m M := by
    simp only [treeCode, Chip.assemble_append, ← at_same l q] at sits
    have long := sits.long
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits₁, sits₂⟩ := sits.split
    have evenk := Chip.assemble_even (C := P.toChip) (P.treeCode start (Passed.words 64 x).length (off + (P.assemble (P.condCode (Passed.words 64 x).length l.length (q.at_ l))).length + P.skipLength) g l yes)
    generalize hk : (P.assemble (P.treeCode start (Passed.words 64 x).length (off + (P.assemble (P.condCode (Passed.words 64 x).length l.length (q.at_ l))).length + P.skipLength) g l yes)).length = k at *
    have kr : k < P.reach := by simp only [List.length_append, hk] at long; omega
    rw [single] at sits₂
    obtain ⟨qc, ⟨v, w, fl, means⟩, kc⟩ := cond_right count (q.at_ l) (K.get c, m) le ok b.has b.got
    obtain ⟨c₁, m₁, path₁, b₁, e₁⟩ := b.go room (is := P.condCode (Passed.words 64 x).length l.length (q.at_ l)) (g' := l.length) (M' := M) qc.toPasses sits₁
      (fun a h => (qc.looks _ h).elim) (fun a h => (qc.stores _ h).elim) (b.has.keep count kc) (b.got.keep count le (Nat.le_refl _) kc)
      (fun a h => by rw [qc.mem]; exact b.off_ a h)
    have mem₁ : m₁ = m := (congrArg Prod.snd e₁).trans qc.mem
    subst mem₁
    rw [← (congrArg Prod.fst e₁ : K.get c₁ = _)] at fl
    obtain ⟨able, none_, does⟩ := P.skip_right (same := (q.at_ l).isSame) kr evenk fl
    obtain ⟨mem, sp, regs, yes_, no_⟩ := does m₁
    rw [means, at_cond (views' l gs) q ok] at yes_ no_
    have at_ : P.even ∣ off' := by
      have := Nat.dvd_add b₁.at_ (skip_even (P := P))
      rcases is with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact this
      · exact Nat.dvd_add this evenk
    obtain ⟨c₂, path₂, b₂, -⟩ := b₁.jump room (i := P.skip (q.at_ l).isSame k) (off' := off') sits₂ at_ able none_ ⟨mem, sp, regs⟩ (by
        rcases is with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · rw [yes_ h, b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        · rw [no_ h, b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
    exact ⟨c₂, path₁.trans path₂, b₂⟩
  induction takes generalizing off l c m M with
  | here => exact ⟨c, m, M, off, l, .here, b, rfl, sits, ok, le⟩
  | @step g h rest ss g' e _ ih =>
    obtain ⟨N, hN⟩ : ∃ N, N = (Passed.words 64 x).length := ⟨_, rfl⟩
    -- A step that does something: it's the same step for the things in the registers.
    have go (gs₁ : List (Got 64)) (vs : Views l gs gs₁) (kept : Nat) (new : List Nat) (hl : h.live l g = l ++ new) (hn : new.length = kept) (hk : ∀ i (hi : i < kept), (gs₁[l.length + i]?.getD default).value.full = (gs[new[i]]?.getD default).value.full)
        (lt : l.length + kept ≤ P.limits.room (Passed.words 64 x).length)
        (done : ∃ c' m' M', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
          Between K x whole place n s₀ gs₁ (l.length + kept) (off + (P.assemble (P.stepCode start (Passed.words 64 x).length off l.length (h.at_ l))).length) c' m' M' ∧ (h.act (Passed.words 64 x) gs g).Does M M')
        (codeIs : ∀ off, P.treeCode start (Passed.words 64 x).length off g l (.step h rest) = P.stepCode start (Passed.words 64 x).length off l.length (h.at_ l) ++
          P.treeCode start (Passed.words 64 x).length (off + (P.assemble (P.stepCode start (Passed.words 64 x).length off l.length (h.at_ l))).length) (h.after g) (h.live l g) rest)
        (actsAre : acts (Passed.words 64 x) gs g (h :: ss) = h.act (Passed.words 64 x) gs g :: acts (Passed.words 64 x) gs (h.after g) ss)
        (ok' : treeOk P.limits fns.length (Passed.words 64 x).length (h.after g) (h.live l g) rest = true) (gets' : Gets T ⟨whole, start none⟩ fns (Passed.words 64 x) gs (h.after g) ss)
        (enough' : P.Enough (Passed.words 64 x).length gs n (h.after g) (h.live l g) ss) :
        ∃ c' m' M' off' l', Path T (Zone T place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
          Between K x whole place n s₀ (view l' gs) l'.length off' c' m' M' ∧ After M (acts (Passed.words 64 x) gs g (h :: ss)) M' ∧
          Sits whole (P.assemble (P.treeCode start (Passed.words 64 x).length off' g' l' e)) off' ∧ treeOk P.limits fns.length (Passed.words 64 x).length g' l' e = true ∧
          l'.length ≤ P.limits.room (Passed.words 64 x).length := by
      obtain ⟨c', m', M', path, b', does⟩ := done
      rw [codeIs, Chip.assemble_append] at sits later
      rw [List.length_append] at later
      rw [actsAre] at true_ within ⊢
      have len : (h.live l g).length = l.length + kept := by rw [hl, List.length_append, hn]
      have b'' : Between K x whole place n s₀ (view (h.live l g) gs) (h.live l g).length (off + (P.assemble (P.stepCode start (Passed.words 64 x).length off l.length (h.at_ l))).length) c' m' M' := by
        rw [len]
        refine b'.view fun k hk' => ?_
        rw [views' _ gs k (by omega)]
        simp only [hl]
        by_cases h₁ : k < l.length
        · rw [List.getElem_append_left h₁, vs k h₁]
        · rw [List.getElem_append_right (by omega)]
          have := hk (k - l.length) (by omega)
          rw [show l.length + (k - l.length) = k by omega] at this
          exact this.symm
      obtain ⟨c'', m'', M'', off', l', path', b₃, after, rest_⟩ := ih b'' (by omega) ok' gets' (true_.2 _ does) (fun a ha => within a (.tail _ ha)) sits.split.2
        (fun f hf far => by have := later f hf far; omega) enough'
      exact ⟨c'', m'', M'', off', l', path.trans path', b₃, ⟨M', does, after⟩, rest_⟩
    cases h with
    | forget keep =>
      rw [treeOk, Bool.and_eq_true] at ok
      rw [treeCode, Chip.assemble_append] at sits later
      rw [List.length_append] at later
      have pk : ∀ i (h : i < keep.length), 0 + i ≤ l.idxOf keep[i] ∧ l.idxOf keep[i] < l.length := fun i h => by
        have := List.all_eq_true.1 ok.1 (keep[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [h]))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
      have few : keep.length ≤ l.length := by
        cases e : keep.length with
        | zero => omega
        | succ k => have := pk k (by omega); omega
      obtain ⟨q, v, k⟩ := pack_right (gs := gs) count le keep 0 (K.get c, m) pk fun i h _ => by rw [b.got i h, views' l gs i h]
      have noParam (i : Nat) (hi : i < (Passed.words 64 x).length) (j : Nat) (hj : j < P.limits.room (Passed.words 64 x).length) : P.param i ≠ P.work (Passed.words 64 x).length j := fun e => by
        have e := congrArg (P.rank (Passed.words 64 x).length) e; rw [P.rank_param _ count i hi, P.rank_work _ count j hj] at e; omega
      have b₀ : Between K x whole place n s₀ (view keep gs) 0 off c m M := { b with got := fun _ h => absurd h (Nat.not_lt_zero _) }
      obtain ⟨c₁, m₁, path₁, b₁, -⟩ := b₀.go room (g' := keep.length) (M' := M) q.toPasses sits.split.1 (fun a h => (q.looks _ h).elim) (fun a h => (q.stores _ h).elim)
        (fun i hi => (k _ fun j hj _ => noParam i hi j hj).trans (b.has i hi)) (fun i hi => by
          have := v i hi; rw [Nat.zero_add] at this
          rw [views' keep gs i hi]; exact this) (fun a h => by rw [q.mem]; exact b.off_ a h)
      obtain ⟨c'', m'', M'', off', l', path', rest_⟩ := ih b₁ (by omega) ok.2 gets true_ within sits.split.2 (fun f hf far => by have := later f hf far; rw [← Nat.add_assoc] at this; exact this) enough
      exact ⟨c'', m'', M'', off', l', path₁.trans path', rest_⟩
    | load p =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l gs [gs[g]?.getD default]
      have vg : (view l gs ++ [gs[g]?.getD default])[l.length]?.getD default = gs[g]?.getD default := view_more l gs [gs[g]?.getD default] 0
      have act : (Step.load (p.at_ l)).act (Passed.words 64 x) (view l gs ++ [gs[g]?.getD default]) l.length = (Step.load p).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place vs p o.2.1, vg]
      refine go _ vs 1 [g] rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      obtain ⟨c', m', M', path, b', does⟩ := (b.view (gs' := view l gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l gs k h]).step room free count (fns := fns) (.load (p.at_ l)) nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.length (.load (p.at_ l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg]; exact gets.1, trivial⟩ (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | store p v =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have act : (Step.store (p.at_ l) (v.at_ l)).act (Passed.words 64 x) (view l gs) l.length = (Step.store p v).act (Passed.words 64 x) gs g := by
        simp only [Step.act, Num.low]; rw [at_place (views' l gs) p o.2.1, at_eval (views' l gs) v o.1]
      refine go _ (views' l gs) 0 [] (List.append_nil _).symm rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) le ?_ (fun _ => rfl) rfl ok.2 gets enough
      obtain ⟨c', m', M', path, b', does⟩ := b.step room free count (fns := fns) (.store (p.at_ l) (v.at_ l)) nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.length (.store (p.at_ l) (v.at_ l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        trivial (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | loadWord p =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.wide, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l gs [gs[g]?.getD default]
      have vg : (view l gs ++ [gs[g]?.getD default])[l.length]?.getD default = gs[g]?.getD default := view_more l gs [gs[g]?.getD default] 0
      have act : (Step.loadWord (p.at_ l)).act (Passed.words 64 x) (view l gs ++ [gs[g]?.getD default]) l.length = (Step.loadWord p).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place vs p o.2.1, vg]
      refine go _ vs 1 [g] rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      obtain ⟨c', m', M', path, b', does⟩ := (b.view (gs' := view l gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l gs k h]).step room free count (fns := fns) (.loadWord (p.at_ l)) nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.length (.loadWord (p.at_ l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg]; exact gets.1, trivial⟩ (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | storeWord p v =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Place.wide, Bool.and_eq_true] at o
      have act : (Step.storeWord (p.at_ l) (v.at_ l)).act (Passed.words 64 x) (view l gs) l.length = (Step.storeWord p v).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [at_place (views' l gs) p o.2.1, at_eval (views' l gs) v o.1]
      refine go _ (views' l gs) 0 [] (List.append_nil _).symm rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) le ?_ (fun _ => rfl) rfl ok.2 gets enough
      obtain ⟨c', m', M', path, b', does⟩ := b.step room free count (fns := fns) (.storeWord (p.at_ l) (v.at_ l)) nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.length (.storeWord (p.at_ l) (v.at_ l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        trivial (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
      exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
    | note v =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      have vs := views l gs [gs[g]?.getD default]
      have vg : (view l gs ++ [gs[g]?.getD default])[l.length]?.getD default = gs[g]?.getD default := view_more l gs [gs[g]?.getD default] 0
      refine go _ vs 1 [g] rfl rfl (fun i hi => ?_) o.1 ?_ (fun _ => rfl) rfl ok.2 gets.2 enough
      · obtain rfl : i = 0 := by omega
        rw [Nat.add_zero, vg]; rfl
      exact (b.view (gs' := view l gs ++ [gs[g]?.getD default]) fun k h => by rw [vs k h, views' l gs k h]).step room free count (fns := fns) (.note (v.at_ l)) nofun nofun
        ((Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start _ off l.length (.note (v.at_ l))) ++ _) off).split.1) le ok.1 ⟨whole, start none⟩
        ⟨by rw [vg, at_eval vs v o.2]; exact gets.1, trivial⟩ true_.1 (within _ (.head _))
    | call f args kept info =>
      have ok := (Bool.and_eq_true _ _).mp ok
      have o := ok.1
      simp only [Step.at_, Step.ok, Bool.and_eq_true, decide_eq_true_eq] at o
      obtain ⟨⟨⟨⟨⟨lt0, le2⟩, lt⟩, hf⟩, few⟩, oka⟩ := o
      let more := [gs[g]?.getD default, gs[g + 1]?.getD default, gs[info]?.getD default]
      have vs := views l gs more
      have v₀ : (view l gs ++ more)[l.length]?.getD default = gs[g]?.getD default := view_more l gs more 0
      have v₁ : (view l gs ++ more)[l.length + 1]?.getD default = gs[g + 1]?.getD default := view_more l gs more 1
      have v₂ : (view l gs ++ more)[l.length + 2]?.getD default = gs[info]?.getD default := view_more l gs more 2
      have nums : (args.map (·.at_ l)).map (·.eval (Passed.words 64 x) (view l gs ++ more)) = args.map (·.eval (Passed.words 64 x) gs) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => at_eval vs a (List.all_eq_true.1 oka _ (List.mem_map_of_mem ha))
      have act : (Step.call f (args.map (·.at_ l)) kept (l.length + 2)).act (Passed.words 64 x) (view l gs ++ more) l.length = (Step.call f args kept info).act (Passed.words 64 x) gs g := by
        simp only [Step.act]; rw [v₂]
      have b₁ := b.view (gs' := view l gs ++ more) fun k h => by rw [vs k h, views' l gs k h]
      have sits₁ := (Chip.assemble_append .. ▸ sits : Sits whole (P.assemble (P.stepCode start (Passed.words 64 x).length off l.length (.call f (args.map (·.at_ l)) kept (l.length + 2))) ++ _) off).split.1
      have en : P.frame (Passed.words 64 x).length l.length (args.map (·.at_ l)) ((view l gs ++ more)[l.length + 2]?.getD default).stack ≤ n := by rw [v₂]; exact enough.1
      refine go _ vs kept ((List.range kept).map (g + ·)) rfl (by simp) (fun i hi => ?_) lt ?_ (fun _ => rfl) rfl ok.2 gets.2 enough.2
      · simp only [List.getElem_map, List.getElem_range]
        match i, hi with
        | 0, _ => rw [Nat.add_zero, v₀]; rfl
        | 1, _ => rw [v₁]
        | i + 2, _ => omega
      cases f with
      | none =>
        obtain ⟨c', m', M', path, b', does⟩ := b₁.call room free even count (theirCode := ⟨whole, start none⟩) (begin := 0) (far := False) ⟨[], [], by simp, rfl⟩ (Nat.dvd_zero _) short small (Nat.zero_add _).symm
          itself.1 itself.2 sits₁ nofun en lt0 le2 lt few oka (by rw [nums, v₀, v₁, v₂]; exact gets.1) (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
        exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
      | some f =>
        have hf : f < fns.length := by simpa using hf
        have get : fns[f]?.getD default = fns[f] := by rw [List.getElem?_eq_getElem hf]; rfl
        have ans := gets.1
        rw [codeOf, isFar, get] at ans
        have inThere := there f hf
        have pos := tree_pos (P := P) start (Passed.words 64 x).length rest
        obtain ⟨c', m', M', path, b', does⟩ := b₁.call room free even count inThere.2.1 inThere.2.2.1 short small (Nat.sub_add_cancel inThere.1).symm inThere.2.2.2.1 inThere.2.2.2.2 sits₁
          (far := fns[f].far = true) (fun far => by
            have := later f hf far
            have this := Nat.le_trans (Nat.le_of_eq (congrArg (off + ·) (List.length_append.symm.trans (congrArg List.length (Chip.assemble_append ..).symm)))) this
            exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (pos _ _ _)) (Nat.le_of_eq (Nat.add_assoc ..))) this)
          en lt0 le2 lt few oka (by rw [nums, v₀, v₁, v₂]; exact ans) (by rw [act]; exact true_.1) (by rw [act]; exact within _ (.head _))
        exact ⟨c', m', M', path, b', by rw [← act]; exact does⟩
  | @yes g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b le ok.1.1 sits _ (.inl ⟨h, rfl⟩)
    simp only [treeCode, Chip.assemble_append, List.length_append, single, P.skip_length] at sits later
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨-, sits⟩ := sits.split
    rw [List.length_append, P.skip_length, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', l', path', rest_⟩ := ih b' le ok.1.2 gets true_ within sits (fun f hf far => by have := later f hf far; omega) enough
    exact ⟨c'', m'', M'', off', l', path.trans path', rest_⟩
  | @no g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b le ok.1.1 sits _ (.inr ⟨h, rfl⟩)
    simp only [treeCode, Chip.assemble_append, List.length_append, single, P.skip_length] at sits later
    obtain ⟨-, sits⟩ := sits.split
    rw [List.length_append, List.length_append, P.skip_length, ← Nat.add_assoc, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', l', path', rest_⟩ := ih b' le ok.2 gets true_ within sits (fun f hf far => by have := later f hf far; omega) enough
    exact ⟨c'', m'', M'', off', l', path.trans path', rest_⟩

/-! ## Starting all over -/

theorem moves_right {xs : List Word} (few : xs.length ≤ P.limits.args) {gs : List (Got 64)} {had : Nat} (todo : List (Num × Nat)) (g : Nat) (s : P.Core × Mem 64)
    (le : had ≤ g) (ok : movesOk P.limits xs.length had g todo = true) (once : (todo.map (·.2)).Nodup) (inside : ∀ v ∈ todo, v.2 < xs.length)
    (has : P.Has xs s.1) (got : P.HasGot xs.length gs had s.1) (le' : had ≤ P.limits.room xs.length) :
    P.Calm s (P.moves xs.length g todo) ∧ (∀ v ∈ todo, P.r (P.run s (P.moves xs.length g todo)).1 (P.param v.2) = v.1.eval xs gs) ∧
      ∀ q, P.rank xs.length q ≤ g → (∀ v ∈ todo, q ≠ P.param v.2) → P.r (P.run s (P.moves xs.length g todo)).1 q = P.r s.1 q := by
  induction todo generalizing g s with
  | nil => exact ⟨Chip.calm_nil, nofun, fun _ _ _ => rfl⟩
  | cons v todo ih =>
    obtain ⟨a, i⟩ := v
    simp only [List.map_cons, List.nodup_cons] at once
    have hi : i < xs.length := inside _ (.head _)
    by_cases got_ : ∃ k, a = .got k
    · obtain ⟨k, rfl⟩ := got_
      simp only [movesOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [moves]
      obtain ⟨qm, vm, km⟩ := ih g s le ok.2 once.2 (fun v hv => inside v (.tail _ hv)) has got
      obtain ⟨ql, l1, l2⟩ := P.move_right (a := P.work xs.length k) (P.param_own i (by omega)) (P.run s (P.moves xs.length g todo))
      have rk := P.rank_work _ few k (by omega)
      refine ⟨qm.append ql, fun v hv => ?_, fun q hq no => ?_⟩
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
      obtain ⟨qm, vm, km⟩ := ih (g + 1) s (by omega) okm once.2 (fun v hv => inside v (.tail _ hv)) has got
      obtain ⟨ql, l1, l2⟩ := P.num_right (P.param_own i (by omega)) oka.1 (P.run s (P.moves xs.length (g + 1) todo))
      refine ⟨qm.append ql, fun v hv => ?_, fun q hq no => ?_⟩
      · rw [Chip.run_append]
        rcases List.mem_cons.1 hv with rfl | hv
        · exact l1
        · refine (l2 _ (P.param_ne _ (by have := inside v (.tail _ hv); omega) _ (by omega) fun e => ?_)).trans (vm v hv)
          exact once.1 (List.mem_map.2 ⟨v, hv, e⟩)
      · rw [Chip.run_append]
        exact (l2 _ (no _ (.head _))).trans (km q (by omega) fun v hv => no v (.tail _ hv))
    have split : P.moves xs.length g ((a, i) :: todo) =
        P.code xs.length a g ++ P.move (P.work xs.length g) (P.reg xs.length a g) ++ P.moves xs.length (g + 1) todo ++ P.move (P.param i) (P.work xs.length g) := by
      rw [moves]
      · exact fun v e => lit ⟨v, e⟩
      · exact fun v e => got_ ⟨v, e⟩
    rw [split]
    have rg := P.rank_work _ few g lt
    obtain ⟨qa, va, -, ka⟩ := Numbers.code_right (N := P.toNumbers) few a g (P.limits.room xs.length - g) s le' le (by omega) oka has got
    obtain ⟨qc, c1, c2⟩ := P.move_right (a := P.reg xs.length a g) (P.work_own _ few g lt) (P.run s (P.code xs.length a g))
    let s₂ := P.run (P.run s (P.code xs.length a g)) (P.move (P.work xs.length g) (P.reg xs.length a g))
    have k₂ (q : P.Reg) (hq : P.rank xs.length q ≤ g) : P.r s₂.1 q = P.r s.1 q := (c2 q (Numbers.rank_ne few lt hq)).trans (ka q hq)
    obtain ⟨qm, vm, km⟩ := ih (g + 1) s₂ (by omega) okm once.2 (fun v hv => inside v (.tail _ hv)) (has.keep few k₂) (got.keep few le' le k₂)
    obtain ⟨ql, l1, l2⟩ := P.move_right (a := P.work xs.length g) (P.param_own i (by omega)) (P.run s₂ (P.moves xs.length (g + 1) todo))
    have all : P.run s (P.code xs.length a g ++ P.move (P.work xs.length g) (P.reg xs.length a g) ++ P.moves xs.length (g + 1) todo ++ P.move (P.param i) (P.work xs.length g)) =
        P.run (P.run s₂ (P.moves xs.length (g + 1) todo)) (P.move (P.param i) (P.work xs.length g)) := by
      rw [Chip.run_append, Chip.run_append, Chip.run_append]
    have ne (j : Nat) (hj : j < xs.length) : P.work xs.length g ≠ P.param j := by
      intro e; rw [e, P.rank_param _ few j hj] at rg; omega
    refine ⟨((qa.append qc).append (by rw [Chip.run_append]; exact qm)).append (by rw [Chip.run_append, Chip.run_append]; exact ql), fun v hv => ?_, fun q hq no => ?_⟩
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
theorem again_right {xs : List Word} (few : xs.length ≤ P.limits.args) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : P.Core × Mem 64) (le : g ≤ P.limits.room xs.length)
    (all : args.length = xs.length) (ok : movesOk P.limits xs.length g g (changed args) = true) (has : P.Has xs s.1) (got : P.HasGot xs.length gs g s.1) :
    P.Calm s (P.moves xs.length g (changed args)) ∧
      ∀ i (h : i < args.length), P.r (P.run s (P.moves xs.length g (changed args))).1 (P.param i) = args[i].eval xs gs := by
  have inside : ∀ v ∈ changed args, v.2 < xs.length := fun v hv => all ▸ (List.getElem?_eq_some_iff.1 (mem_changed hv).1).1
  obtain ⟨q, v, k⟩ := moves_right few (changed args) g s (Nat.le_refl _) ok (changed_once args) inside has got le
  refine ⟨q, fun i hi => ?_⟩
  by_cases same : args[i] = .arg i
  · refine (k _ (by rw [P.rank_param _ few i (by omega)]; omega) fun v hv e => ?_).trans ((has i (by omega)).trans ?_)
    · have ⟨at_, ne⟩ := mem_changed hv
      have : i = v.2 := Classical.byContradiction fun h => P.param_ne i (by omega) v.2 (by have := inside v hv; omega) h e
      subst this
      rw [List.getElem?_eq_getElem hi] at at_
      exact ne ((Option.some.inj at_).symm.trans same)
    · rw [same]; simp [Num.eval, show i < xs.length by omega]
  · refine v (args[i], i) ?_
    simp only [changed, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_zipIdx_iff_getElem?.2 (by simp), same⟩

/-! ## The whole function -/

/-- Every number of an answer fits in the registers. -/
theorem answer_ok {L : Limits} {n g : Nat} {answer : List Num} (ok : answerOk L n g answer = true) : ∀ a ∈ answer, ∃ room, a.ok L n g room = true := by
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
theorem moves_ok {L : Limits} {n had : Nat} {todo : List (Num × Nat)} : ∀ {g : Nat}, movesOk L n had g todo = true → ∀ v ∈ todo, ∃ room, v.1.ok L n had room = true := by
  induction todo with
  | nil => nofun
  | cons v todo ih =>
    intro g ok w hw
    by_cases got_ : ∃ k i, v = (.got k, i)
    · obtain ⟨k, i, rfl⟩ := got_
      simp only [movesOk, Bool.and_eq_true] at ok
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨0, ok.1⟩
      · exact ih ok.2 w hw
    rw [movesOk] at ok
    rotate_left
    · exact fun k e => got_ ⟨k, v.2, Prod.ext e rfl⟩
    simp only [Bool.and_eq_true] at ok
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨_, ok.1.2⟩
    · exact ih ok.2 w hw

/-- What the command in `Compile.lean` has to know about one way through a function, and all that it has to know: which steps that takes, what they do with
memory, what the function got on the way, and that the stack is enough. -/
structure Way (P : Pieces) (T : Target 64) (p : Whole) {α : Type} [Passed α] (x : α) (gs : List (Got 64)) (n : Nat) (ws : List (Act 64)) (g : Nat) (e : Tree) : Prop where
  steps : ∃ ss, Takes (Passed.words 64 x) gs 0 p.tree ss g e ∧ acts (Passed.words 64 x) gs 0 ss = ws ∧ Gets T p.entry p.fns (Passed.words 64 x) gs 0 ss ∧
    P.Enough p.count gs n 0 [] ss
  count : (Passed.words 64 x).length = p.count
  ok : P.ok p = true
  placed : P.Placed p
  small : n < 2 ^ 31

theorem Way.of {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} (ss : List Step) {g : Nat} {e : Tree} (takes : Takes (Passed.words 64 x) gs 0 p.tree ss g e)
    (acted : acts (Passed.words 64 x) gs 0 ss = ws) (gets : Gets T p.entry p.fns (Passed.words 64 x) gs 0 ss) (enough : P.Enough p.count gs n 0 [] ss)
    (count : (Passed.words 64 x).length = p.count) (ready : P.ok p = true ∧ P.Placed p) (small : n < 2 ^ 31) : Way P T p x gs n ws g e :=
  ⟨⟨ss, takes, acted, gets, enough⟩, count, ready.1, ready.2, small⟩

theorem Way.rooms (K : Speaks P.toChip P.calls T) {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (_ : Way P T p x gs n ws g e) {place back : Word} {s : T.chip.S}
    (call : Enters T p.entry place back x s n) : Rooms T p.bytes place (Mine x n s) (Loan x p.bytes place s) :=
  have runs (a : Word) (h : T.Runs a) : T.slip s.1 a := (K.slip _ a).2 (.inr h)
  ⟨⟨fun _ h => .inl h, fun a h => h.elim (fun h => mt K.row.2 (call.apart a h).1) fun h => mt K.row.2 (call.room a h).1⟩,
    fun a h => .inr (.inr (runs a h)), fun a h h' => h.elim (fun h => (call.apart a h).2.2 (runs a h')) fun h => (call.room a h).2.2.1 (runs a h')⟩

theorem Way.few {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (w : Way P T p x gs n ws g e) :
    (Passed.words 64 x).length ≤ P.limits.args := by
  have := w.ok; simp only [Pieces.ok, Bool.and_eq_true, decide_eq_true_eq] at this; rw [w.count]; exact this.1

/-- From the call to the last thing that the function does. -/
theorem Way.arrive (K : Speaks P.toChip P.calls T) {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (w : Way P T p x gs n ws g e)
    {place back : Word} {s : T.chip.S} (call : Enters T p.entry place back x s n) (true_ : AllTrue s.2 ws)
    (within : ∀ a ∈ ws, a.Within (Passed.memory x) (Passed.lent x)) :
    ∃ c m M off l, Path T (Zone T place p.bytes.length) (Mine x n s) (Loan x p.bytes place s) s (c, m) ∧ Between K x p.bytes place n s (view l gs) l.length off c m M ∧
      After s.2 ws M ∧ Sits p.bytes (P.assemble (P.treeCode p.start (Passed.words 64 x).length off g l e)) off ∧
      treeOk P.limits p.fns.length (Passed.words 64 x).length g l e = true ∧ l.length ≤ P.limits.room (Passed.words 64 x).length := by
  have room := w.rooms K call
  have few := w.few
  obtain ⟨⟨ss, takes, rfl, gets, enough⟩, count, ok, fit, small⟩ := w
  rw [← count] at enough
  simp only [Pieces.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨own, even_, there, short⟩ := fit
  obtain ⟨⟨⟨fresh, evenPlace, comeBack⟩, even, ready⟩, text⟩ := K.called.1 call.called
  have has : P.Has (Passed.words 64 x) (K.get s.1) := fun i hi => by
    have e := call.argument.words i hi
    rw [K.argument i (by rw [P.args_is]; omega), P.argument_is i (by omega)] at e
    exact Option.some.inj e
  have b₀ : Between K x p.bytes place n s (view [] gs) 0 p.at_ s.1 s.2 s.2 :=
    ⟨⟨fun k hk => (K.code ..).symm.trans (call.loaded k hk), fresh, evenPlace⟩, text, even_, by rw [← K.pc, call.begins], rfl, fun _ _ => rfl, ready, has, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have code_ : P.assemble (P.treeCode p.start (Passed.words 64 x).length p.at_ 0 [] p.tree) = P.assemble (P.own p p.start) := by rw [count]; rfl
  exact walk (start := p.start) (fns := p.fns) even few short small room (fun a h => ⟨(call.room a h).2.2.2, (call.room a h).2.1⟩)
    ⟨even_, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) own.long) short⟩ (fun f hf => (there f hf).1)
    takes b₀ (Nat.zero_le _) (by rw [count]; exact ok.2) gets true_ within (by rw [code_]; exact own)
    (fun f hf => by rw [code_]; exact (there f hf).2) enough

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
  Why: the core is at the right place in the code. What came in is still in its registers, and so is everything that the function got on the way. The stack pointer and the caller's registers are as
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
  have few := w.few
  obtain ⟨c₁, m₁, M, off, l, path₁, b₁, after, sits, ok, le⟩ := w.arrive K call true_ within
  obtain ⟨⟨⟨-, -, comeBack⟩, -, -⟩, -⟩ := K.called.1 call.called
  rw [treeCode, Chip.assemble_append] at sits
  rw [treeOk] at ok
  have same : (answer.map (·.at_ l)).map (·.eval (Passed.words 64 x) (view l gs)) = answer.map (·.eval (Passed.words 64 x) gs) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => let ⟨_, h⟩ := answer_ok ok _ (List.mem_map_of_mem ha); at_eval (views' l gs) a h
  rw [← same] at gives
  clear same
  generalize answer.map (·.at_ l) = answer at *
  have two : answer.length ≤ 2 := by
    unfold answerOk at ok; split at ok <;> first | decide | cases ok | (simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨sits₂, sits₃⟩ := sits.split
  obtain ⟨qa, va⟩ := P.answer_right (s := (K.get c₁, m₁)) few le ok b₁.has b₁.got
  obtain ⟨path₂, loaded₂⟩ := go_on K room.own qa.goes sits₂ b₁.at_ b₁.loaded b₁.pc
    (fun a h => (qa.looks _ h).elim) fun a h => (qa.stores _ h).elim
  have pc₂ := Chip.run_pc qa.goes
  rw [show P.pc (K.get c₁, m₁).1 = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have sp₂ := qa.sp
  have k₂ := qa.kept
  have m₂ : (P.run (K.get c₁, m₁) (P.answerCode (Passed.words 64 x).length l.length answer)).2 = m₁ := qa.mem
  rw [m₂] at path₂ loaded₂
  generalize (P.run (K.get c₁, m₁) (P.answerCode (Passed.words 64 x).length l.length answer)).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sp : P.sp k = P.sp (K.get s.1) := sp₂.trans b₁.sp
  have slip (a : Word) (h : row (P.sp (K.get s.1)) P.calls.slip a) : ¬ Mine x n s a := by
    have h := (K.slip _ a).2 (.inl h)
    exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
  have home : P.calls.Back k m₁ back := P.calls.back_same (fun q hq => (k₂ q (P.calls.link_theirs q hq)).trans (b₁.kept q (.inr hq))) sp
    (fun a h => b₁.rest a (slip a h)) comeBack
  obtain ⟨able, l₃, w₃, pc₃, m₃, sp₃, r₃⟩ := P.ret_right home
  obtain ⟨path₃, -⟩ := one_of K room.own (c := c₂) (m := m₁) (i := P.ret) (by simpa [Chip.assemble] using sits₃) (Nat.dvd_add b₁.at_ (Chip.assemble_even _)) (by rw [e₂]; exact loaded₂)
    (by rw [e₂]; exact pc₂) (by rw [e₂]; exact able) (fun a h => .inr (.inr (.inr (by rw [e₂] at h; rw [K.slip, ← sp]; exact .inl (l₃ a h))))) fun a h => (w₃ a (by rwa [e₂] at h)).elim
  rw [e₂, K.set_set, m₃] at path₃
  have e₃ : K.get (K.set c₁ (P.exec k m₁ P.ret).1) = (P.exec k m₁ P.ret).1 := K.get_set ..
  refine ⟨(K.set c₁ (P.exec k m₁ P.ret).1, m₁), M, by rw [K.takes]; exact path₁.trans (path₂.trans path₃), ?_, fun i hi => ?_, after, b₁.off_, K.kept.2 ⟨⟨?_, fun q hq => ?_⟩, K.ready_set _ b₁.ready⟩⟩
  · show T.pc (K.set c₁ _) = back
    rw [K.pc, e₃]; exact pc₃
  · have hi' : i < answer.length := by rw [← gives, List.length_map] at hi; exact hi
    have val : (Passed.words 64 y)[i] = answer[i].eval (Passed.words 64 x) (view l gs) := by simp only [← gives, List.getElem_map]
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
  Why: it works out all the new numbers first, and only then puts each one in its register. So no number gets lost while another one still needs it. A jump changes nothing but the place in the code.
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
  have few := w.few
  obtain ⟨c₁, m₁, M, off, l, path₁, b₁, after, sits, ok, le⟩ := w.arrive K call (r.gets loan _ call.argument.memory call.argument.lent) (r.within loan)
  have short := w.placed.short
  have small := w.small
  obtain ⟨⟨⟨-, evenPlace, comeBack⟩, even, ready⟩, -⟩ := K.called.1 call.called
  rw [treeCode, Chip.assemble_append] at sits
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  have same : (args.map (·.at_ l)).map (·.eval (Passed.words 64 x) (view l gs)) = args.map (·.eval (Passed.words 64 x) gs) := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    by_cases h : args[i].at_ l = .arg i
    · cases e : args[i] <;> rw [e] at h <;> simp only [Num.at_, reduceCtorEq] at h
      cases h; rfl
    · obtain ⟨_, h⟩ := moves_ok ok.2 (args[i].at_ l, i) (by
        simp only [changed, List.mem_filter, decide_eq_true_eq]; exact ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using ⟨_, List.getElem?_eq_getElem hi, rfl⟩), h⟩)
      exact at_eval (views' l gs) _ h
  rw [← same] at gives
  have ok : (args.map (·.at_ l)).length = (Passed.words 64 x).length ∧ movesOk P.limits (Passed.words 64 x).length l.length l.length (changed (args.map (·.at_ l))) = true := ⟨by rw [List.length_map]; exact ok.1, ok.2⟩
  clear same
  generalize args.map (·.at_ l) = args at *
  obtain ⟨sits₂, sits₃⟩ := sits.split
  obtain ⟨qa, va⟩ := again_right few args (K.get c₁, m₁) le ok.1 ok.2 b₁.has b₁.got
  obtain ⟨path₂, loaded₂⟩ := go_on K room.own qa.goes sits₂ b₁.at_ b₁.loaded b₁.pc
    (fun a h => (qa.looks _ h).elim) fun a h => (qa.stores _ h).elim
  have pc₂ := Chip.run_pc qa.goes
  rw [show P.pc (K.get c₁, m₁).1 = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have sp₂ := qa.sp
  have k₂ := qa.kept
  have m₂ : (P.run (K.get c₁, m₁) (P.moves (Passed.words 64 x).length l.length (changed args))).2 = m₁ := qa.mem
  rw [m₂] at path₂ loaded₂
  have at₃ : P.even ∣ off + (P.assemble (P.moves (Passed.words 64 x).length l.length (changed args))).length := Nat.dvd_add b₁.at_ (Chip.assemble_even _)
  generalize off + (P.assemble (P.moves (Passed.words 64 x).length l.length (changed args))).length = from_ at *
  generalize (P.run (K.get c₁, m₁) (P.moves (Passed.words 64 x).length l.length (changed args))).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sits₃ : Sits p.bytes (P.bytes (P.jump p.at_ from_)) from_ := by simpa [Chip.assemble, startOf] using sits₃
  have long := sits₃.long
  obtain ⟨able, none_, does⟩ := P.jump_right (to := p.at_) (by have := w.placed.own.long; omega) (by omega) w.placed.even_ at₃ pc₂
  obtain ⟨m₃, sp₃, r₃, pc₃⟩ := does m₁
  obtain ⟨path₃, loaded₃⟩ := one_of K room.own (c := c₂) (m := m₁) (i := P.jump p.at_ from_) sits₃ at₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (by rw [e₂]; exact able) (fun a h => ((none_ a).1 (by rwa [e₂] at h)).elim) fun a h => ((none_ a).2 (by rwa [e₂] at h)).elim
  rw [e₂, K.set_set, m₃] at path₃
  rw [e₂, m₃] at loaded₃
  generalize (P.exec k m₁ (P.jump p.at_ from_)).1 = k₃ at *
  let c₃ := K.set c₁ k₃
  have e₃ : K.get c₃ = k₃ := K.get_set ..
  have sp : P.sp k₃ = P.sp (K.get s.1) := sp₃.trans (sp₂.trans b₁.sp)
  have kept₃ (q : P.Reg) (hq : q ∈ K.keeps ∨ q ∈ P.calls.link) : P.r k₃ q = P.r (K.get s.1) q := (r₃ q).trans ((k₂ q (mine_theirs hq)).trans (b₁.kept q hq))
  have stack_ (a : Word) : T.stack c₃ n' a → T.stack s.1 n a := by
    rw [K.stack, K.stack, e₃, sp, row_depth (Nat.le_refl _) (by omega), row_depth (Nat.le_refl _) (by omega)]; omega
  have slip_ (a : Word) : T.slip c₃ a ↔ T.slip s.1 a := by rw [K.slip, K.slip, e₃, sp]
  have count : (Passed.words 64 x').length = args.length := by rw [← gives, List.length_map]
  -- It's as if somebody called the code with `x'`.
  have call' : Enters T p.entry place back x' (c₃, m₁) n' := by
    refine ⟨fun k hk => (K.code ..).trans (loaded₃.bytes k hk), by rw [K.pc, e₃]; exact pc₃, ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨⟨fun a ha => ?_, evenPlace, ?_⟩, ?_, ?_⟩, ?_⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => K.there .., K.enough ..⟩
    · have hi' : i < args.length := count ▸ hi
      have val : (Passed.words 64 x')[i] = args[i].eval (Passed.words 64 x) (view l gs) := by simp only [← gives, List.getElem_map]
      refine (K.argument i (by rw [P.args_is]; omega) c₃).trans ?_
      rw [val, ← va i hi', e₃, P.argument_is i (by omega)]; exact congrArg some (r₃ _)
    · have h := mine a (by rw [Piece.Has, hv]; nofun)
      exact (b₁.off_ a fun h' => (call.room a h').2.2.2 h).trans (r.true_ _ M call.argument.memory after i last hi a v (memory ▸ hv))
    · have h : Passed.Lends x a := ⟨l, loans l hl, by rw [Piece.Has, hv]; nofun⟩
      exact (b₁.off_ a fun h' => (call.room a h').2.1 h).trans (r.lent_still loan call.argument.lent after l (loans l hl) a v hv)
    · rw [e₃]; exact loaded₃.fresh a ha
    · rw [e₃]
      refine P.calls.back_same (fun q hq => kept₃ q (.inr hq)) sp (fun a h => b₁.rest a ?_) comeBack
      have h := (K.slip _ a).2 (.inl h)
      exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
    · rw [e₃, sp]; exact even
    · exact K.ready_set _ b₁.ready
    · exact b₁.text.along K room.text (path₂.trans path₃) fun _ _ => rfl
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
    fun a h h' => (rest a (fun h'' => h (mine a h'')) fun h'' => h' (stack_ a h'')).trans (b₁.rest a fun h'' => h''.elim h h'), ?_⟩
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
def treeBits (n : Nat) : Nat → Nat → List Nat → Tree → List P.Bit
  | off, g, l, .step (.forget keep) rest => (P.pack n l 0 keep).map .is ++ treeBits n (off + (P.assemble (P.pack n l 0 keep)).length) g keep rest
  | off, g, l, .step s rest =>
    let first := P.stepBits n off l.length (s.at_ l)
    first ++ treeBits n (off + P.bitsLength first) (s.after g) (s.live l g) rest
  | off, g, l, .choose c yes no =>
    let ask := P.condCode n l.length (c.at_ l)
    let here := off + (P.assemble ask).length + P.skipLength
    let first := treeBits n here g l yes
    let long := P.bitsLength first
    ask.map .is ++ (.is (P.skip c.isSame long) :: (first ++ treeBits n (here + long) g l no))
  | _, _, l, .done answer => (P.answerCode n l.length (answer.map (·.at_ l)) ++ [P.ret]).map .is
  | off, _, l, .again args =>
    let moved := P.moves n l.length (changed (args.map (·.at_ l)))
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
theorem treeBits_fill (start : Option Nat → Nat) (n : Nat) (t : Tree) : ∀ off g l, (P.treeBits n off g l t).map (Bit.fill (start none) start) = P.treeCode start n (start none + off) g l t := by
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
    have := P.jump_moved (start none) 0 (off + (P.assemble (P.moves n l.length (changed (args.map (·.at_ l))))).length)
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
def shape (count : Nat) (tree : Tree) : Shape := P.shapeOf (P.treeBits count 0 0 [] tree)

variable {P}

theorem shapeOf_filled (a : Nat) (start : Option Nat → Nat) (bs : List P.Bit) : P.filled a start (P.shapeOf bs) = P.assemble (bs.map (Bit.fill a start)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [shapeOf, filled, List.map_cons, Chip.assemble, List.flatMap_cons, List.append_assoc, List.nil_append, Bit.fill] at ih ⊢ <;> rw [ih]

/-- **English:** filled in, that's the function's own code. -/
theorem shape_filled (p : Whole) : P.filled p.at_ p.start (P.shape p.count p.tree) = P.assemble (P.own p p.start) := by
  rw [shape, shapeOf_filled, show p.at_ = p.start none from rfl, treeBits_fill]; rfl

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
theorem Stands.placed {tree : Tree} {args : Nat} (st : P.Stands s whole at_ begins fns.length near) (is : P.shape args tree = s) (all : Theres whole begins near 0 fns) :
    P.Placed { fns, count := args, tree, begins, at_, bytes := whole } := by
  subst is
  obtain ⟨own, even_, there, short⟩ := st
  have is := shape_filled (P := P) { fns, count := args, tree, begins, at_, bytes := whole }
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
