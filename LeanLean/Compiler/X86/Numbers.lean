import LeanLean.Compiler.X86.Straight
import LeanLean.Compiler.Code

/-! # Layer 5: how x86-64 works out a number

Which registers the compiler uses on x86-64, and which instructions work out a number there, with the proofs that they do. `Code.lean` goes on from here. -/

namespace LeanLean.X86
open Compile

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-! ## Registers -/

/-- The registers to work in, for an argument of `n` numbers: the ones that a function may change, apart from the argument's. There are seven of them for one or two
numbers, and three for six. -/
def free (n : Nat) : List Reg := [rax, rcx, rdx, 8, 9, 10, 11].filter fun q => q ∉ params.take n

/-- Number `d` of those. -/
def work (n d : Nat) : Reg := (free n)[d]?.getD rax

/-- An argument has at most six numbers in registers, and an answer two. A function that keeps things on the stack leaves the first two where they are, and then there are seven registers to work in. `mov` has room for 32 bits. So have `load` and `store`, but there the highest bit is
for going back. -/
abbrev limits : Limits where
  args   := 6
  stay   := 2
  above  := 1
  number := 2 ^ 32
  offset := 2 ^ 31
  wide   := (· < 2 ^ 31)
  room n := (free n).length
  extra
    | .shl, _ | .shr, _ => 1
    | .div, sure | .mod, sure => if sure then 1 else 2
    | _, _ => 0
  inside op v := match op.easier v with
    | (.add, v) | (.sub, v) | (.or, v) => v < 2 ^ 31
    | (.and, v) => v = 2 ^ 32 - 1 ∨ v < 2 ^ 31
    | (.shl, v) | (.shr, v) => v < 64
    | _ => false
  compares := (· < 2 ^ 31)

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`. -/
def rank (n : Nat) (q : Reg) : Nat := (free n).idxOf? q |>.elim 0 (· + 1)

/-- A function may use this register for itself. -/
def Own (q : Reg) : Prop := q ≠ rsp ∧ q ∉ theirs
instance (q : Reg) : Decidable (Own q) := by unfold Own; infer_instance

theorem rank_work : ∀ n ≤ 6, ∀ d < limits.room n, rank n (work n d) = d + 1 := by decide
theorem rank_param : ∀ n ≤ 6, ∀ i < n, rank n (param i) = 0 := by decide
theorem work_own : ∀ n ≤ 6, ∀ d < limits.room n, Own (work n d) := by decide
theorem param_own : ∀ i < 6, Own (param i) := by decide
theorem param_ne : ∀ i < 6, ∀ j < 6, i ≠ j → param i ≠ param j := by decide

/-! ## Numbers -/

/-- **Math:** d := s

**English:** copy a register, unless it's the same one. -/
def copy (d s : Reg) : List Instr := if d = s then [] else [.mov d s]

/-- What it takes to be quiet, one instruction at a time. -/
theorem quiet_one {i : Instr} (h : match i with | .mov d _ | .num d _ | .add d _ | .sub d _ | .low d _ | .mul d _ | .and d _ | .or d _ | .xor d _ | .not d | .shl d | .shr d | .addNum d _ | .subNum d _ | .andNum d _ | .orNum d _ | .shlNum d _ | .shrNum d _ | .low32 d _ => Own d | .cmp .. | .cmpNum .. => True | _ => False) : asChip.Quiet i := by
  have keep {c : Core} {d q : Reg} {v : Word} (h : Own d) (hq : q ∈ theirs) : (c.set d v).r q = c.r q := set_other _ _ (by rintro rfl; exact h.2 hq)
  have sp {c : Core} {d : Reg} {v : Word} (h : Own d) : (c.set d v).r rsp = c.r rsp := set_other _ _ h.1.symm
  cases i <;> first
    | exact h.elim
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => sp h, fun _ _ _ hq => keep h hq⟩, fun _ _ => id, fun _ _ => id⟩
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id, fun _ _ => id⟩

theorem makes_one {i : Instr} {s : Core × Mem 64} {d : Reg} {v : Word} (q : asChip.Quiet i) (h : (s.1.exec s.2 i).1.r = (s.1.set d v).r) : asChip.Makes [i] s d v where
  calm := q.calm s
  has := (congrFun h d).trans (set_same ..)
  same p hp := (congrFun h p).trans (set_other _ _ hp)

theorem copy_right {d a : Reg} (own : Own d) (s : Core × Mem 64) : asChip.Makes (copy d a) s d (s.1.r a) := by
  unfold copy; split
  · subst d; exact ⟨Chip.calm_nil, rfl, fun _ _ => rfl⟩
  · exact makes_one (quiet_one own) rfl

/-- First a copy, then one instruction on it. -/
theorem copy_then {d a : Reg} {i : Instr} (own : Own d) (s : Core × Mem 64) (q : asChip.Quiet i) {f : Core → Word}
    (does : ∀ t : Core × Mem 64, (t.1.exec t.2 i).1.r = (t.1.set d (f t.1)).r) {v : Word}
    (is : ∀ c : Core, c.r d = s.1.r a → (∀ p, p ≠ d → c.r p = s.1.r p) → f c = v) : asChip.Makes (copy d a ++ [i]) s d v := by
  obtain ⟨q₁, h₁, k₁⟩ := copy_right (a := a) own s
  obtain ⟨q₂, h₂, k₂⟩ := makes_one (s := asChip.run s (copy d a)) q (does _)
  refine ⟨q₁.append q₂, ?_, fun p hp => ?_⟩
  · rw [asChip.run_append]; exact h₂.trans (is _ h₁ k₁)
  · rw [asChip.run_append]; exact (k₂ p hp).trans (k₁ p hp)

/-! ### Something with a number that's inside of the instruction

There it has 32 bits, and the chip takes the highest one for a sign. So only numbers below 2³¹ go in. -/

theorem short_right {k : Nat} (h : k < 2 ^ 31) : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- **Math:** d := op(a, v)

**English:** the same with a number `v` that's inside of the instruction, if there is one for that. To keep the lowest byte, or the lowest four, it takes only one instruction, because those can copy. -/
def with_ : Op × Nat → Option (Reg → Reg → List Instr)
  | (.add, v) => if v < 2 ^ 31 then some fun d a => copy d a ++ [.addNum d (BitVec.ofNat 32 v)] else none
  | (.sub, v) => if v < 2 ^ 31 then some fun d a => copy d a ++ [.subNum d (BitVec.ofNat 32 v)] else none
  | (.and, v) =>
    if v = 2 ^ 8 - 1 then some fun d a => [.low d a]
    else if v = 2 ^ 32 - 1 then some fun d a => [.low32 d a]
    else if v < 2 ^ 31 then some fun d a => copy d a ++ [.andNum d (BitVec.ofNat 32 v)] else none
  | (.or, v) => if v < 2 ^ 31 then some fun d a => copy d a ++ [.orNum d (BitVec.ofNat 32 v)] else none
  | (.shl, v) => if v < 64 then some fun d a => copy d a ++ [.shlNum d (BitVec.ofNat 6 v)] else none
  | (.shr, v) => if v < 64 then some fun d a => copy d a ++ [.shrNum d (BitVec.ofNat 6 v)] else none
  | _ => none

/-- There's a way for just the ones that `limits` says there is. -/
theorem with_some {op : Op} {v : Nat} (h : limits.inside op v = true) : (with_ (op.easier v)).isSome = true := by
  revert h
  show (match op.easier v with
    | (.add, v) | (.sub, v) | (.or, v) => decide (v < 2 ^ 31)
    | (.and, v) => decide (v = 2 ^ 32 - 1 ∨ v < 2 ^ 31)
    | (.shl, v) | (.shr, v) => decide (v < 64)
    | _ => false) = true → _
  rcases op.easier v with ⟨op, v⟩
  cases op
  case and =>
    simp only [with_, decide_eq_true_eq]; intro h
    split <;> try rfl
    split <;> try rfl
    split <;> first | rfl | omega
  all_goals simp +contextual [with_]

theorem with_right {o : Op × Nat} {f : Reg → Reg → List Instr} (h : with_ o = some f) {d a : Reg} (own : Own d) (s : Core × Mem 64) :
    asChip.Makes (f d a) s d (o.1.eval (s.1.r a) (BitVec.ofNat 64 o.2)) := by
  -- One instruction after a copy.
  have plain {i : Instr} {f : Word → Word} {v : Word} (q : asChip.Quiet i) (does : ∀ t : Core × Mem 64, (t.1.exec t.2 i).1.r = (t.1.set d (f (t.1.r d))).r) (is : f (s.1.r a) = v) :
      asChip.Makes (copy d a ++ [i]) s d v := copy_then own s q (f := fun c => f (c.r d)) does fun _ h _ => by rw [h, is]
  have low {n : Nat} (hn : n ≤ 64) (x : Word) : (x.setWidth n).setWidth 64 = x &&& BitVec.ofNat 64 (2 ^ n - 1) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn
    have := Nat.two_pow_pos n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ this) (by omega))]
  have six {v : Nat} (h : v < 64) : (BitVec.ofNat 64 v % 64#64).toNat = (BitVec.ofNat 6 v).toNat := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; show v % 2 ^ 64 % 64 = v % 64; omega
  obtain ⟨op, v⟩ := o
  cases op <;> simp only [with_, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case add => obtain ⟨h, rfl⟩ := h; exact plain (f := (· + (BitVec.ofNat 32 v).signExtend 64)) (quiet_one own) (fun _ => rfl) (by rw [short_right h]; rfl)
  case sub => obtain ⟨h, rfl⟩ := h; exact plain (f := (· - (BitVec.ofNat 32 v).signExtend 64)) (quiet_one own) (fun _ => rfl) (by rw [short_right h]; rfl)
  case or => obtain ⟨h, rfl⟩ := h; exact plain (f := (· ||| (BitVec.ofNat 32 v).signExtend 64)) (quiet_one own) (fun _ => rfl) (by rw [short_right h]; rfl)
  case and =>
    split at h
    · subst v; cases h
      exact makes_one (quiet_one own) (congrArg (fun w => (s.1.set d w).r) (low (n := 8) (by decide) _))
    split at h
    · subst v; cases h
      exact makes_one (quiet_one own) (congrArg (fun w => (s.1.set d w).r) (low (n := 32) (by decide) _))
    split at h
    · cases h; rename_i h; exact plain (f := (· &&& (BitVec.ofNat 32 v).signExtend 64)) (quiet_one own) (fun _ => rfl) (by rw [short_right h]; rfl)
    · cases h
  case shl =>
    obtain ⟨h, rfl⟩ := h
    exact plain (f := (· <<< (BitVec.ofNat 6 v).toNat)) (quiet_one own) (fun _ => rfl) (by show _ = _ <<< (BitVec.ofNat 64 v % 64#64); rw [BitVec.shiftLeft_eq', six h])
  case shr =>
    obtain ⟨h, rfl⟩ := h
    exact plain (f := (· >>> (BitVec.ofNat 6 v).toNat)) (quiet_one own) (fun _ => rfl) (by show _ = _ >>> (BitVec.ofNat 64 v % 64#64); rw [BitVec.ushiftRight_eq', six h])

/-! ### Two numbers that go into one

Most instructions put the answer where their first number was, so that one is copied to the right place first. Dividing and moving bits are different: they work only in certain registers, `rax`
and `rdx`, or `rcx`. Whatever is in the way there gets copied somewhere else for a moment. There are many ways that the registers can lie, but not too many to go through all of them, and that's
how it's proved: Lean checks each one. -/

/-- **Math:** d₁ := s₁, then d₂ := s₂, …

**English:** some copies, one after the other, each with where it goes and where it comes from. -/
def copies (cs : List (Reg × Reg)) : List Instr := cs.map fun c => .mov c.1 c.2

/-- **Math:** before(q) is the register with run(s, copies)(q) = s(before(q))

**English:** what's in `q` after these copies was in this register before. -/
def before_ : List (Reg × Reg) → Reg → Reg
  | [], q => q
  | c :: cs, q => if before_ cs q = c.1 then c.2 else before_ cs q

theorem copies_right (cs : List (Reg × Reg)) (own : ∀ c ∈ cs, Own c.1) (s : Core × Mem 64) :
    asChip.Calm s (copies cs) ∧ ∀ q, (asChip.run s (copies cs)).1.r q = s.1.r (before_ cs q) := by
  induction cs generalizing s with
  | nil => exact ⟨Chip.calm_nil, fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨calm, is⟩ := ih (fun c hc => own c (.tail _ hc)) (asChip.run s [.mov c.1 c.2])
    refine ⟨((quiet_one (i := .mov c.1 c.2) (own c (.head _))).calm s).append calm, fun q => (is q).trans ?_⟩
    simp only [before_]; split
    · next h => rw [h]; exact set_same ..
    · next h => exact set_other _ _ h

def all : List Reg := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem all_there : ∀ q : Reg, q ∈ all := by decide

/-- **Math:** before(pre, c) = c′ for every (c, c′) ∈ needs, before(post, work n d) = out, and for every q with rank(q) ≤ d: before(post, q) ∉ busy and before(pre, before(post, q)) = q

**English:** some copies, then instructions that change only the registers in `busy`, then some more copies. This says that it all fits: the instructions find what they need (`needs` has
pairs: the register where they look for something, and the one where it was in the beginning), the answer ends up in `work n d` if they left it in `out`, and everything up to there is as it
was. -/
def Fit (n d : Nat) (pre post : List (Reg × Reg)) (busy : List Reg) (needs : List (Reg × Reg)) (out : Reg) : Bool :=
  pre.all (fun c => Own c.1) && post.all (fun c => Own c.1) && needs.all (fun c => before_ pre c.1 = c.2) && before_ post (work n d) = out &&
    all.all fun q => d < rank n q || (!busy.contains (before_ post q) && before_ pre (before_ post q) = q)

theorem fit_right {n d : Nat} {pre post : List (Reg × Reg)} {busy : List Reg} {needs : List (Reg × Reg)} {out : Reg} (fit : Fit n d pre post busy needs out = true) {mid : List Instr}
    {v : Word} (s : Core × Mem 64)
    (does : ∀ u : Core × Mem 64, (∀ c ∈ needs, u.1.r c.1 = s.1.r c.2) → asChip.Calm u mid ∧ (asChip.run u mid).1.r out = v ∧ ∀ q, q ∉ busy → (asChip.run u mid).1.r q = u.1.r q) :
    asChip.Calm s (copies pre ++ mid ++ copies post) ∧ (asChip.run s (copies pre ++ mid ++ copies post)).1.r (work n d) = v ∧
      ∀ q, rank n q ≤ d → (asChip.run s (copies pre ++ mid ++ copies post)).1.r q = s.1.r q := by
  simp only [Fit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at fit
  obtain ⟨⟨⟨⟨own, own'⟩, need⟩, answer⟩, rest⟩ := fit
  obtain ⟨c₁, k₁⟩ := copies_right pre own s
  obtain ⟨c₂, v₂, k₂⟩ := does (asChip.run s (copies pre)) fun c hc => (k₁ _).trans (by rw [need c hc])
  obtain ⟨c₃, k₃⟩ := copies_right post own' (asChip.run (asChip.run s (copies pre)) mid)
  refine ⟨(c₁.append c₂).append (by rw [asChip.run_append]; exact c₃), ?_, fun q hq => ?_⟩ <;> rw [asChip.run_append, asChip.run_append, k₃]
  · rw [answer, v₂]
  · obtain ⟨free, same⟩ := (rest q (all_there q)).resolve_left (by omega)
    rw [k₂ _ free, k₁, same]

/-- Registers that are free from `work n t` on, and that no instruction insists on. -/
def spare (n t i : Nat) : Reg := (((free n).drop t).filter fun q => q ≠ rcx && q ≠ rdx)[i]?.getD rbx

/-- How to divide, if the answer goes to `work n d`: the copies before that, the register that has the second number then, and the copies afterwards. The first number goes to `rax`. What was there
waits where the answer goes, and what was in `rdx` waits in a spare register. -/
def dividing (n d t : Nat) (a b out : Reg) : List (Reg × Reg) × Reg × List (Reg × Reg) :=
  let to := work n d
  let s := spare n t 0
  let wait := if to = rdx then s else to
  let first := (if rank n rdx ≤ d ∨ b = rdx then [(s, rdx)] else []) ++
    if to = rax then (if a = rax then [] else [(rax, a)])
    else if a = rax then [(wait, rax)]
    else if a = wait then [(rdx, rax), (rax, a), (wait, rdx)]
    else [(wait, rax), (rax, a)]
  let last := (if to = rax then (if out = rax then [] else [(rax, rdx)])
      else if to = rdx then (if out = rax then [(rdx, rax)] else []) ++ [(rax, s)]
      else if out = rax then [(rdx, rax), (rax, to), (to, rdx)]
      else [(rax, to), (to, rdx)]) ++
    if rank n rdx ≤ d then [(rdx, s)] else []
  (first, if b = rax then wait else if b = rdx then s else b, last)

/-- **Math:** rax := ⌊rax / b⌋ and rdx := rax mod b, for b ≠ 0

**English:** divide `rax` by `b`, which isn't 0. The answer is in `rax`, and what's left over is in `rdx`. -/
def divide (b : Reg) : List Instr := [.num rdx 0, .div b]

/-- **Math:** rdx := ⌊rax / b⌋, or for what's left over rax := rax mod b, with ⌊x / 0⌋ = 0 and x mod 0 = x

**English:** the same for a `b` that could be 0. The chip can't do that, so then `t` has a 1 instead, and dividing by that leaves the first number in `rax` and a 0 in `rdx`. In Lean it's the other way around:
dividing by 0 gives 0 and leaves everything over. So here the answer is in `rdx` if `b` was 0, and the last instruction copies it there if it wasn't. For what's left over, it's `rax`. -/
def divideAny (div : Bool) (t b : Reg) : List Instr :=
  [.num t 1, .num rdx 0, .cmp b rdx, .movne t b, .div t, .num t 0, .cmp b t, if div then .movne rdx rax else .movne rax rdx]

/-- How to move bits: the copies before that, the register that has the bits then, and the copies afterwards. -/
def shifting (n d t : Nat) (a b : Reg) : List (Reg × Reg) × Reg × List (Reg × Reg) :=
  let to := work n d
  let s := spare n t 0
  let first := if a = to then [] else [(to, a)]
  if b = rcx then (first, to, [])
  else if to = rcx then ([(s, a), (rcx, b)], s, [(rcx, s)])
  else if rank n rcx ≤ d then ((s, rcx) :: first ++ [(rcx, b)], to, [(rcx, s)])
  else (first ++ [(rcx, b)], to, [])

/-- **Math:** work n d := op(a, b)

**English:** put what comes out of `a` and `b` in `work n d`. -/
def two (op : Op) (sure : Bool) (n d t : Nat) (a b : Reg) : List Instr :=
  let to := work n d
  let divided (div : Bool) :=
    let out := if div = sure then rax else rdx
    let (pre, by_, post) := dividing n d t a b out
    copies pre ++ (if sure then divide by_ else divideAny div (spare n t 1) by_) ++ copies post
  let moved (i : Reg → Instr) :=
    let (pre, at_, post) := shifting n d t a b
    copies pre ++ [i at_] ++ copies post
  match op with
  | .add => copy to a ++ [.add to b]
  | .sub => copy to a ++ [.sub to b]
  | .mul => copy to a ++ [.mul to b]
  | .and => copy to a ++ [.and to b]
  | .or  => copy to a ++ [.or to b]
  | .xor => copy to a ++ [.xor to b]
  | .div => divided true
  | .mod => divided false
  | .shl => moved .shl
  | .shr => moved .shr

/-- All the ways that this can go: what `n`, `d`, `t`, `a` and `b` can be for the compiler. -/
def ways (k : Nat) (p : Nat → Nat → Nat → Reg → Reg → Bool) : Bool :=
  (List.range 7).all fun n => (List.range (limits.room n)).all fun d => (List.range (limits.room n + 1 - k)).all fun t => t ≤ d || d + 2 < t ||
    all.all fun a => !(Own a && rank n a ≤ d + 1) || all.all fun b => !(Own b && rank n b ≤ t && b ≠ work n d) || p n d t a b

theorem ways_right {k : Nat} {p : Nat → Nat → Nat → Reg → Reg → Bool} (h : ways k p = true) {n d t : Nat} {a b : Reg} (hn : n ≤ 6) (hd : d < t) (ht : t ≤ d + 2)
    (enough : t + k ≤ limits.room n) (oa : Own a) (ra : rank n a ≤ d + 1) (ob : Own b) (rb : rank n b ≤ t) (ne : b ≠ work n d) : p n d t a b = true := by
  simp only [ways, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  have len : limits.room n = (free n).length := rfl
  have := h n (by omega) d (by omega) t (by omega)
  rcases this with (h | h) | h
  · omega
  · omega
  rcases h a (all_there a) with h | h
  · exact (h.elim (· oa) (· ra)).elim
  rcases h b (all_there b) with h | h
  · exact (h.elim (·.elim (· ob) (· rb)) (· ne)).elim
  exact h

theorem dividing_fits (out : Reg) (ho : out = rax ∨ out = rdx) : ways 1 (fun n d t a b =>
    let (pre, by_, post) := dividing n d t a b out
    Fit n d pre post [rax, rdx] [(rax, a), (by_, b)] out && by_ ≠ rax && by_ ≠ rdx) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem dividing_any_fits (out : Reg) (ho : out = rax ∨ out = rdx) : ways 2 (fun n d t a b =>
    let (pre, by_, post) := dividing n d t a b out
    let u := spare n t 1
    Fit n d pre post [rax, rdx, u] [(rax, a), (by_, b)] out && by_ ≠ rax && by_ ≠ rdx && by_ ≠ u && u ≠ rax && u ≠ rdx && Own u) = true := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem shifting_fits : ways 1 (fun n d t a b =>
    let (pre, at_, post) := shifting n d t a b
    Fit n d pre post [at_] [(at_, a), (rcx, b)] at_ && at_ ≠ rcx && Own at_) = true := by decide +kernel

/-! Now what the instructions between the copies do. -/

theorem quotient (a b : Word) : BitVec.ofNat 64 ((2 ^ 64 * (0 : Word).toNat + a.toNat) / b.toNat) = a / b := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.lt_of_le_of_lt (Nat.div_le_self a.toNat b.toNat) a.isLt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_udiv]; simp; omega
theorem remainder (a b : Word) : BitVec.ofNat 64 ((2 ^ 64 * (0 : Word).toNat + a.toNat) % b.toNat) = a % b := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.lt_of_le_of_lt (Nat.mod_le a.toNat b.toNat) a.isLt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_umod]; simp; omega

/-- One instruction that leaves alone everything but the register that it's for, in a state where the core can run it. -/
theorem calm_one {i : Instr} {s : Core × Mem 64} (able : s.1.Able i) (h : ∀ q, q ≠ rax ∧ q ≠ rdx ∧ (∀ d b, i = .movne d b → q ≠ d) → (s.1.exec s.2 i).1.r q = s.1.r q)
    (kind : match i with | .div _ => True | .movne d _ => Own d | _ => False) : asChip.Calm s [i] := by
  have sp : rsp ≠ rax ∧ rsp ≠ rdx := by decide
  have own : ∀ q ∈ theirs, q ≠ rax ∧ q ≠ rdx := by decide
  cases i <;> first | exact kind.elim | skip
  · exact ⟨⟨⟨⟨able, rfl⟩, trivial⟩, h rsp ⟨sp.1, sp.2, nofun⟩, fun q hq => h q ⟨(own q hq).1, (own q hq).2, nofun⟩⟩, fun _ l => l.elim id id, fun _ l => l.elim id id⟩
  · rename_i d b
    refine ⟨⟨⟨⟨able, ?_⟩, trivial⟩, h rsp ⟨sp.1, sp.2, fun _ _ e => ?_⟩, fun q hq => h q ⟨(own q hq).1, (own q hq).2, fun _ _ e => ?_⟩⟩, fun _ l => l.elim id id, fun _ l => l.elim id id⟩
    · simp only [Core.exec]; split <;> rfl
    · cases e; exact kind.1.symm
    · cases e; rintro rfl; exact kind.2 hq

theorem div_right {b : Reg} {x y : Word} (u : Core × Mem 64) (h0 : u.1.r rdx = 0) (hx : u.1.r rax = x) (hy : u.1.r b = y) (not0 : y ≠ 0) :
    asChip.Calm u [.div b] ∧ (asChip.run u [.div b]).1.r rax = x / y ∧ (asChip.run u [.div b]).1.r rdx = x % y ∧
      ∀ q, q ≠ rax → q ≠ rdx → (asChip.run u [.div b]).1.r q = u.1.r q := by
  have regs (q : Reg) : (Core.exec u.1 u.2 (.div b)).1.r q = if q = rdx then x % y else if q = rax then x / y else u.1.r q := by
    simp only [Core.exec, Core.set]
    rw [h0, hx, hy, quotient, remainder]
  refine ⟨calm_one ?_ (fun q h => (regs q).trans (by rw [ite_eq_right h.2.1, ite_eq_right h.1])) trivial, (regs rax).trans ?_, (regs rdx).trans (ite_eq_left rfl), fun q h h' => (regs q).trans ?_⟩
  · show (u.1.r rdx).toNat < (u.1.r b).toNat
    rw [h0, hy]; exact Nat.pos_of_ne_zero fun h => not0 (BitVec.eq_of_toNat_eq h)
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right h', ite_eq_right h]

theorem divide_right {b : Reg} {x y : Word} (hd : b ≠ rdx) (u : Core × Mem 64) (hx : u.1.r rax = x) (hy : u.1.r b = y) (not0 : y ≠ 0) :
    asChip.Calm u (divide b) ∧ (asChip.run u (divide b)).1.r rax = x / y ∧ (asChip.run u (divide b)).1.r rdx = x % y ∧
      ∀ q, q ≠ rax → q ≠ rdx → (asChip.run u (divide b)).1.r q = u.1.r q := by
  obtain ⟨c, v, w, k⟩ := div_right (asChip.run u [.num rdx 0]) (set_same ..) ((set_other _ _ (by decide)).trans hx) ((set_other _ _ hd).trans hy) not0
  exact ⟨((quiet_one (i := .num rdx 0) (by decide : Own rdx)).calm u).append c, v, w, fun q h h' => (k q h h').trans (set_other _ _ h')⟩

/-- Compare with 0, and copy only if it isn't that. `z` is a register that has a 0. -/
theorem unless_zero {b z d c : Reg} {y : Word} (own : Own d) (u : Core × Mem 64) (hy : u.1.r b = y) (hz : u.1.r z = 0) :
    asChip.Calm u [.cmp b z, .movne d c] ∧ (asChip.run u [.cmp b z, .movne d c]).1.r d = (if y = 0 then u.1.r d else u.1.r c) ∧
      ∀ q, q ≠ d → (asChip.run u [.cmp b z, .movne d c]).1.r q = u.1.r q := by
  let u₁ := asChip.run u [.cmp b z]
  have fl : u₁.1.flags.zero = some (decide (y = 0)) := by show some (decide (u.1.r b = u.1.r z)) = _; rw [hy, hz]
  have regs (q : Reg) : (Core.exec u₁.1 u₁.2 (.movne d c)).1.r q = if y = 0 then u.1.r q else if q = d then u.1.r c else u.1.r q := by
    simp only [Core.exec, fl, Option.some.injEq, decide_eq_true_eq]
    split <;> rfl
  have same (q : Reg) (h : q ≠ d) : (Core.exec u₁.1 u₁.2 (.movne d c)).1.r q = u.1.r q := by
    rw [regs, ite_eq_right h]; exact ite_self _
  refine ⟨((quiet_one (i := .cmp b z) trivial).calm u).append (calm_one (i := .movne d c) (by show u₁.1.flags.zero ≠ none; rw [fl]; nofun) (fun q h => same q (h.2.2 d c rfl)) own), ?_, same⟩
  exact (regs d).trans (by rw [ite_eq_left (rfl : d = d)])

/-- **Math:** after divideAny(t, b) with x in rax and y in b, the answer is ⌊x / y⌋, or x mod y if that's what was asked for, with ⌊x / 0⌋ = 0 and x mod 0 = x

**English:** dividing gives what Lean says, for every two numbers. The other registers that somebody still needs stay as they were.

**Goal:** with it, the claim for a function that divides is good for all numbers. Otherwise each `/` in Lean's source would need a proof that it never gets a 0.

**If:**
- `own`: the spare register `t` is one that the code may change without asking.
- `ta`, `td`, `ba`, `bd`: neither `t` nor `b` is one of the two registers that the divide instruction uses.
- `bt`: `b` and `t` are two registers, not one.
- `hx`: `x` is in `rax`.
- `hy`: `y` is in `b`.

**Proof:** `x` in one register and `y` in another one. And eight instructions, the same ones for every `x` and `y`: they never jump.
- `c₁`, `k₁`, `t₁`: the spare register gets a 1, and `rdx` a 0.
  Why: those are the first two instructions, and each one says what it writes.
- `c₂, v₂, k₂`: then `y` goes there too, but only if it isn't 0.
  Why: the code compares `y` with 0, and copies only if they aren't the same.
- `not0`: so what we divide by is never 0.
  Why: it's 1 if `y` is 0, and `y` otherwise.
  Math: `if y = 0 then 1 else y` is d = 1 if y = 0, and d = y if not
- `c₃, q₃, r₃, k₃`: so the chip can divide.
  Why: the number isn't 0, so this instruction has a meaning. It leaves two numbers: how often `d` fits in `x`, and what's left over.
- `k₄`, `z₄`: the spare register gets a 0, and nothing else changes.
  Why: that's one instruction. The 0 is for comparing `y` with it once more.
- `calm`: none of these instructions touches memory, and none of them stops the program.
  Why: each one says so by itself. The one that divides could stop it, but only for a 0.
- `false`: for what's left over, the right number ends up in `rax`.
  Why: then `d` is `y`, and Lean says the same. Dividing by 1 gives `x`, with 0 left over. In Lean it's the other way around: 0 is the answer, and `x` is left over. So the right number is there, only
  in the other register.
  - `c₅, v₅, k₅`: the last instruction puts the right one in its place.
    Why: the code compares `y` with 0 once more, and copies only if it isn't 0. After that, the answer is in the same register for both cases.
    Math: `if div then x / y else x % y` is ⌊x / y⌋, or x mod y, with ⌊x / 0⌋ = 0 and x mod 0 = x
  - `part 2`: that's what Lean says, zero included.
    Why: dividing by 1 leaves 0 over, and the other register has `x`. In Lean `x % 0` is `x`.
- `true`: for how often it fits, it ends up in `rdx`.
  Why: it goes the same way, with the two registers swapped.
  - `c₅, v₅, k₅`: the last instruction puts the right number in its place.
    Why: again it copies only if `y` isn't 0.
  - `part 2`: that's what Lean says, zero included.
    Why: dividing by 1 gives `x`, and the other register has 0. In Lean `x / 0` is 0.

No other register changes. Each instruction says which registers it writes to, and those are only the three from above.

For every `x` and `y`, zero included, the code gives Lean's answer. An Arm chip gives 0 by itself when it divides by 0, so there it takes less. What the divide instruction does is our description of
the chip, and we compare that with real ones. -/
theorem any_right (div : Bool) {t b : Reg} {x y : Word} (own : Own t) (ta : t ≠ rax) (td : t ≠ rdx) (bt : b ≠ t) (ba : b ≠ rax) (bd : b ≠ rdx) (u : Core × Mem 64)
    (hx : u.1.r rax = x) (hy : u.1.r b = y) :
    asChip.Calm u (divideAny div t b) ∧ (asChip.run u (divideAny div t b)).1.r (if div then rdx else rax) = (if div then x / y else x % y) ∧
      ∀ q, q ≠ rax → q ≠ rdx → q ≠ t → (asChip.run u (divideAny div t b)).1.r q = u.1.r q := by
  -- Put a 1 there, unless it's something else.
  let u₁ := asChip.run u [.num t 1, .num rdx 0]
  have c₁ : asChip.Calm u [.num t 1, .num rdx 0] := ((quiet_one (i := .num t 1) own).calm u).append ((quiet_one (i := .num rdx 0) (by decide : Own rdx)).calm _)
  have k₁ (q : Reg) (h : q ≠ t) (h' : q ≠ rdx) : u₁.1.r q = u.1.r q := (set_other _ _ h').trans (set_other _ _ h)
  have t₁ : u₁.1.r t = 1 := (set_other _ _ td).trans (set_same ..)
  have b₁ : u₁.1.r b = y := (k₁ b bt bd).trans hy
  obtain ⟨c₂, v₂, k₂⟩ := unless_zero (c := b) own u₁ b₁ (set_same .. : u₁.1.r rdx = 0)
  let u₂ := asChip.run u₁ [.cmp b rdx, .movne t b]
  have not0 : (if y = 0 then 1 else y) ≠ 0 := by split <;> first | decide | assumption
  -- Divide by that.
  obtain ⟨c₃, q₃, r₃, k₃⟩ := div_right u₂ ((k₂ _ td.symm).trans (set_same ..)) ((k₂ _ ta.symm).trans ((k₁ _ ta.symm (by decide)).trans hx)) (v₂.trans (by rw [t₁, b₁])) not0
  let u₃ := asChip.run u₂ [.div t]
  -- And take the right one of the two answers.
  let u₄ := asChip.run u₃ [.num t 0]
  have k₄ (q : Reg) (h : q ≠ t) : u₄.1.r q = u₃.1.r q := set_other _ _ h
  have b₄ : u₄.1.r b = y := (k₄ b bt).trans ((k₃ b ba bd).trans ((k₂ b bt).trans b₁))
  have z₄ : u₄.1.r t = 0 := set_same ..
  have calm {d c : Reg} (h : asChip.Calm u₄ [.cmp b t, .movne d c]) : asChip.Calm u ([.num t 1, .num rdx 0] ++ [.cmp b rdx, .movne t b] ++ [.div t] ++ [.num t 0] ++ [.cmp b t, .movne d c]) :=
    (((c₁.append c₂).append c₃).append ((quiet_one (i := .num t 0) own).calm _)).append h
  cases div with
  | true =>
    obtain ⟨c₅, v₅, k₅⟩ := unless_zero (d := rdx) (c := rax) (by decide) u₄ b₄ z₄
    refine ⟨calm c₅, v₅.trans ?_, fun q h h' h'' => (k₅ q h').trans ((k₄ q h'').trans ((k₃ q h h').trans ((k₂ q h'').trans (k₁ q h'' h'))))⟩
    rw [k₄ _ ta.symm, k₄ _ td.symm, q₃, r₃]
    by_cases h : y = 0
    · simp [h]
    · simp only [ite_eq_right h, ite_true]
  | false =>
    obtain ⟨c₅, v₅, k₅⟩ := unless_zero (d := rax) (c := rdx) (by decide) u₄ b₄ z₄
    refine ⟨calm c₅, v₅.trans ?_, fun q h h' h'' => (k₅ q h).trans ((k₄ q h'').trans ((k₃ q h h').trans ((k₂ q h'').trans (k₁ q h'' h'))))⟩
    rw [k₄ _ ta.symm, k₄ _ td.symm, q₃, r₃]
    by_cases h : y = 0
    · simp [h]
    · simp only [ite_eq_right h, Bool.false_eq_true, ite_false]

/-- **Every operation is right**, whichever registers it's about. -/
theorem two_right {op : Op} {sure : Bool} {n d t k : Nat} {a b : Reg} (few : n ≤ 6) (extra : limits.extra op sure = k) (lt : d < t) (near : t ≤ d + 2) (enough : t + k ≤ limits.room n)
    (oa : Own a) (ra : rank n a ≤ d + 1) (ob : Own b) (rb : rank n b ≤ t) (ne : b ≠ work n d) (s : Core × Mem 64) (not0 : sure = true → s.1.r b ≠ 0) :
    asChip.Calm s (two op sure n d t a b) ∧ (asChip.run s (two op sure n d t a b)).1.r (work n d) = op.eval (s.1.r a) (s.1.r b) ∧
      ∀ q, rank n q ≤ d → (asChip.run s (two op sure n d t a b)).1.r q = s.1.r q := by
  have hd : d < limits.room n := by omega
  have own := work_own n few d hd
  -- The ones that are one instruction, after a copy.
  have plain {i : Instr} {f : Word → Word → Word} (q : asChip.Quiet i) (does : ∀ t : Core × Mem 64, (t.1.exec t.2 i).1.r = (t.1.set (work n d) (f (t.1.r (work n d)) (t.1.r b))).r) :
      asChip.Calm s (copy (work n d) a ++ [i]) ∧ (asChip.run s (copy (work n d) a ++ [i])).1.r (work n d) = f (s.1.r a) (s.1.r b) ∧
        ∀ q, rank n q ≤ d → (asChip.run s (copy (work n d) a ++ [i])).1.r q = s.1.r q := by
    obtain ⟨c, v, k⟩ := copy_then own s q (f := fun c => f (c.r (work n d)) (c.r b)) does (v := f (s.1.r a) (s.1.r b)) fun _ h k => by rw [h, k b ne]
    exact ⟨c, v, fun q hq => k q (by rintro rfl; rw [rank_work n few d hd] at hq; omega)⟩
  -- Dividing.
  have divided (div : Bool) (hk : k = if sure then 1 else 2) (is : two (if div then .div else .mod) sure n d t a b =
      copies (dividing n d t a b (if div = sure then rax else rdx)).1 ++ (if sure then divide (dividing n d t a b (if div = sure then rax else rdx)).2.1 else
        divideAny div (spare n t 1) (dividing n d t a b (if div = sure then rax else rdx)).2.1) ++ copies (dividing n d t a b (if div = sure then rax else rdx)).2.2) :
      asChip.Calm s (two (if div then .div else .mod) sure n d t a b) ∧
        (asChip.run s (two (if div then .div else .mod) sure n d t a b)).1.r (work n d) = (if div then s.1.r a / s.1.r b else s.1.r a % s.1.r b) ∧
        ∀ q, rank n q ≤ d → (asChip.run s (two (if div then .div else .mod) sure n d t a b)).1.r q = s.1.r q := by
    rw [is]
    have side : (if div = sure then rax else rdx) = rax ∨ (if div = sure then rax else rdx) = rdx := by split <;> simp
    cases sure with
    | true =>
      have fit := ways_right (dividing_fits _ side) few lt near (by simpa [hk] using enough) oa ra ob rb ne
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
      refine fit_right fit.1.1 s fun u hu => ?_
      obtain ⟨c, q, r, k⟩ := divide_right fit.2 u (hu _ (.head _)) (hu _ (.tail _ (.head _))) (not0 rfl)
      refine ⟨c, ?_, fun p hp => ?_⟩
      · cases div <;> assumption
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp; exact k p hp.1 hp.2
    | false =>
      have fit := ways_right (dividing_any_fits _ side) few lt near (by simpa [hk] using enough) oa ra ob rb ne
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
      obtain ⟨⟨⟨⟨⟨⟨fit, ba⟩, bd⟩, bu⟩, ua⟩, ud⟩, uo⟩ := fit
      refine fit_right fit s fun u hu => ?_
      obtain ⟨c, v, k⟩ := any_right div uo ua ud bu ba bd u (hu _ (.head _)) (hu _ (.tail _ (.head _)))
      refine ⟨c, ?_, fun p hp => ?_⟩
      · cases div <;> exact v
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp; exact k p hp.1 hp.2.1 hp.2.2
  -- Moving bits.
  have moved (i : Reg → Instr) (f : Word → Word → Word) (hk : k = 1) (quiet : ∀ {r}, Own r → asChip.Quiet (i r))
      (does : ∀ (u : Core × Mem 64) (r : Reg), (u.1.exec u.2 (i r)).1.r = (u.1.set r (f (u.1.r r) (u.1.r rcx))).r) :
      let p := shifting n d t a b
      asChip.Calm s (copies p.1 ++ [i p.2.1] ++ copies p.2.2) ∧ (asChip.run s (copies p.1 ++ [i p.2.1] ++ copies p.2.2)).1.r (work n d) = f (s.1.r a) (s.1.r b) ∧
        ∀ q, rank n q ≤ d → (asChip.run s (copies p.1 ++ [i p.2.1] ++ copies p.2.2)).1.r q = s.1.r q := by
    have fit := ways_right shifting_fits few lt near (by omega) oa ra ob rb ne
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
    refine fit_right fit.1.1 s fun u hu => ⟨(quiet fit.2).calm u, ?_, fun p hp => ?_⟩
    · refine (congrFun (does u _) _).trans ((set_same ..).trans ?_)
      rw [hu _ (.head _), hu _ (.tail _ (.head _))]
    · exact (congrFun (does u _) _).trans (set_other _ _ (by simpa using hp))
  have six (v w : Word) : v <<< (w % 64) = v <<< (w.toNat % 64) := by rw [BitVec.shiftLeft_eq', BitVec.toNat_umod]; rfl
  have six' (v w : Word) : v >>> (w % 64) = v >>> (w.toNat % 64) := by rw [BitVec.ushiftRight_eq', BitVec.toNat_umod]; rfl
  cases op with
  | add => exact plain (f := (· + ·)) (quiet_one own) fun _ => rfl
  | sub => exact plain (f := (· - ·)) (quiet_one own) fun _ => rfl
  | mul => exact plain (f := (· * ·)) (quiet_one own) fun _ => rfl
  | and => exact plain (f := (· &&& ·)) (quiet_one own) fun _ => rfl
  | or  => exact plain (f := (· ||| ·)) (quiet_one own) fun _ => rfl
  | xor => exact plain (f := (· ^^^ ·)) (quiet_one own) fun _ => rfl
  | div => exact divided true extra.symm rfl
  | mod => exact divided false extra.symm rfl
  | shl =>
    obtain ⟨c, v, k⟩ := moved .shl (fun v w => v <<< (w.toNat % 64)) extra.symm (fun h => quiet_one h) fun _ _ => rfl
    exact ⟨c, v.trans (six _ _).symm, k⟩
  | shr =>
    obtain ⟨c, v, k⟩ := moved .shr (fun v w => v >>> (w.toNat % 64)) extra.symm (fun h => quiet_one h) fun _ _ => rfl
    exact ⟨c, v.trans (six' _ _).symm, k⟩

end LeanLean.X86
