import LeanLean.X86.Straight
import LeanLean.Middle

/-! # Layer 5: from the middle to x86-64 code, with the proof -/

namespace LeanLean.X86
open Compile

/-! ## The code -/

/-- The registers that the argument's numbers come in, in order. -/
def params : List Reg := [rdi, rsi, rdx, rcx, 8, 9]

/-- The register of the argument's number `i`. -/
def param (i : Nat) : Reg := params[i]?.getD rdi

/-- The registers to work in, for an argument of `n` numbers: the ones that a function may change, apart from the argument's. There are seven of them for one or two
numbers, and three for six. -/
def free (n : Nat) : List Reg := [rax, rcx, rdx, 8, 9, 10, 11].filter fun q => q ∉ params.take n

/-- Number `d` of those. -/
def work (n d : Nat) : Reg := (free n)[d]?.getD rax

/-- An argument has at most six numbers in registers, and an answer two. `mov` has room for 32 bits. So have `load` and `store`, but there the highest bit is
for going back. -/
abbrev limits : Limits := { args := 6, number := 2 ^ 32, offset := 2 ^ 31, room := fun n => (free n).length, more := true }

/-- The register that ends up with the number, if `work n d` is the first free one. The argument stays where it is, and thing `k` that the
function got on the way is in `work n k`. -/
def reg (n : Nat) : Num → Nat → Reg
  | .arg i, _ => param i
  | .got k, _ => work n k
  | _, d => work n d

/-- Copy a register, unless it's the same one. -/
def copy (d s : Reg) : List Instr := if d = s then [] else [.mov d s]

/-- The code that works the number out, using the registers from `work n d` on. `add` puts the answer where its first number was, so that one
is copied to the right place first. -/
def code (n : Nat) : Num → Nat → List Instr
  | .arg _, _ | .got _, _ => []
  | .lit v, d => [.num (work n d) (BitVec.ofNat 32 v)]
  | .add a b, d => code n a d ++ code n b (d + 1) ++ copy (work n d) (reg n a d) ++ [.add (work n d) (reg n b (d + 1))]
  | .sub a b, d => code n a d ++ code n b (d + 1) ++ copy (work n d) (reg n a d) ++ [.sub (work n d) (reg n b (d + 1))]
  | .byte a, d => code n a d ++ [.low (work n d) (reg n a d)]

/-- The part of the address that goes into the instruction itself. -/
def rest (p : Place) : BitVec 32 := BitVec.ofNat 32 (p.offset.getD 0)

/-- How far it is from byte `from_` of the code to byte `to`. That can be backwards. -/
def far (to from_ : Nat) : BitVec 32 := BitVec.ofNat 32 (to + 2 ^ 32 - from_)

/-- What has to survive a call: the argument, and everything that the function got so far. Any function may use those registers for itself. There's
always an odd number of them, so `rdi` may be in there twice. That's how `rsp` ends up at a multiple of 16, as Linux wants it at a call. -/
def saved (n g : Nat) : List Reg :=
  params.take (max n 2) ++ (List.range g).map (work n) ++ if (max n 2 + g) % 2 = 0 then [rdi] else []

/-- Work out some numbers, and put each of them on the stack. -/
def pushes (n g : Nat) (args : List Num) : List Instr := args.flatMap fun a => code n a g ++ [.push (reg n a g)]

/-- Put the numbers for another function where it looks for them. With two, the second one is worked out before the first one goes to `rdi`, because it may
need what's in there. With more than two, they all go over the stack: the registers where they have to go may be in use until the last one is worked out. -/
def argCode (n g : Nat) : List Num → List Instr
  | [] => []
  | [a] => code n a g ++ copy rdi (reg n a g)
  | [a, b] => code n a g ++ copy (work n g) (reg n a g) ++ code n b (g + 1) ++ copy rsi (reg n b (g + 1)) ++ copy rdi (work n g)
  | args => pushes n g args ++ (params.take args.length).reverse.map .pop

/-- How many of them go over the stack. -/
def spill (args : List Num) : Nat := if args.length ≤ 2 then 0 else args.length

/-- What comes before a call: save the registers, and get the argument ready. -/
def before (n g : Nat) (args : List Num) : List Instr := (saved n g).map .push ++ argCode n g args

/-- Put the answer in the next free registers, or as much of it as anybody needs. -/
def keep (n g kept : Nat) : List Instr := (if 2 ≤ kept then copy (work n (g + 1)) rdx else []) ++ if 1 ≤ kept then copy (work n g) rax else []

/-- What comes after a call: keep the answer, and get the others back. -/
def behind (n g kept : Nat) : List Instr := keep n g kept ++ (saved n g).reverse.map .pop

/-- The code for a step that starts at byte `off` of the whole code. `start f` is the byte where function `f` starts, and `start none` is where this one does. -/
def stepCode (start : Option Nat → Nat) (n off g : Nat) : Step → List Instr
  | .load p => code n p.base g ++ [.load (work n g) (reg n p.base g) (rest p)]
  | .store p v => code n v g ++ code n p.base (g + 1) ++ [.store (reg n p.base (g + 1)) (rest p) (reg n v g)]
  | .loadWord p => code n p.base g ++ [.loadWord (work n g) (reg n p.base g) (rest p)]
  | .storeWord p v => code n v g ++ code n p.base (g + 1) ++ [.storeWord (reg n p.base (g + 1)) (rest p) (reg n v g)]
  | .call f args kept _ => before n g args ++ [.call (far (start f) (off + (assemble (before n g args)).length + 5))] ++ behind n g kept

/-- Work out both numbers of a question, and compare them. -/
def condCode (n g : Nat) : Cond → List Instr
  | .same a b | .below a b => code n a g ++ code n b (g + 1) ++ [.cmp (reg n a g) (reg n b (g + 1))]

/-- If the answer is no, skip so many bytes. -/
def skip (by_ : Nat) : Cond → Instr
  | .same .. => .jne (BitVec.ofNat 32 by_)
  | .below .. => .jae (BitVec.ofNat 32 by_)

/-- Put the numbers of the answer where they go: `rax`, and `rdx` for a second one. -/
def answerCode (n g : Nat) : List Num → List Instr
  | [a] => code n a g ++ copy rax (reg n a g)
  | [a, .arg 1] => code n a g ++ copy rax (reg n a g) ++ [.mov rdx rsi]
  | [a, .lit v] => code n a g ++ copy rax (reg n a g) ++ [.num rdx (BitVec.ofNat 32 v)]
  | [a, b] => argCode n g [a, b] ++ [.mov rax rdi, .mov rdx rsi]
  | _ => []

/-- The numbers that are different the next time around, each with its place. -/
def changed (args : List Num) : List (Num × Nat) := args.zipIdx.filter fun (a, i) => a ≠ .arg i

/-- Work all of them out first, and then put each one in its place. -/
def moves (n : Nat) : Nat → List (Num × Nat) → List Instr
  | _, [] => []
  | g, (a, i) :: more => code n a g ++ copy (work n g) (reg n a g) ++ moves n (g + 1) more ++ [.mov (param i) (work n g)]

/-- The code for a whole tree. After a question comes the code for yes, and then the code for no. -/
def treeCode (start : Option Nat → Nat) (n : Nat) : Nat → Nat → Tree → List Instr
  | off, g, .step s rest => stepCode start n off g s ++ treeCode start n (off + (assemble (stepCode start n off g s)).length) (s.after g) rest
  | off, g, .choose c yes no =>
    let here := off + (assemble (condCode n g c)).length + 6
    let first := treeCode start n here g yes
    condCode n g c ++ [skip (assemble first).length c] ++ first ++ treeCode start n (here + (assemble first).length) g no
  | _, g, .done answer => answerCode n g answer ++ [.ret]
  | off, g, .again args => moves n g (changed args) ++ [.jmp (far 0 (off + (assemble (moves n g (changed args))).length + 5))]

/-! ### Does it fit in the registers? -/

def condOk (n g : Nat) : Cond → Bool
  | .same a b | .below a b => a.ok limits n g (limits.room n - g) && b.ok limits n g (limits.room n - g - 1)

def answerOk (n g : Nat) : List Num → Bool
  | [a] => a.ok limits n g (limits.room n - g)
  | [a, .arg 1] => a.ok limits n g (limits.room n - g) && 1 < n
  | [a, .lit v] => a.ok limits n g (limits.room n - g) && v < limits.number
  | [a, b] => g < limits.room n && a.ok limits n g (limits.room n - g - 1) && b.ok limits n g (limits.room n - g - 1)
  | _ => false

def movesOk (n got : Nat) : Nat → List (Num × Nat) → Bool
  | _, [] => true
  | g, (a, _) :: more => g < limits.room n && a.ok limits n got (limits.room n - g) && movesOk n got (g + 1) more

/-- `f` is how many other functions there are to call. -/
def treeOk (f n : Nat) : Nat → Tree → Bool
  | g, .step s rest => s.ok limits f n g && treeOk f n (s.after g) rest
  | g, .choose c yes no => condOk n g c && treeOk f n g yes && treeOk f n g no
  | g, .done answer => answerOk n g answer
  | g, .again args => args.length = n && movesOk n g g (changed args)

/-- A function, ready to become bytes: how many numbers its argument has, what it does, and the other functions that it calls. -/
structure Whole where
  fns   : List Fn := []
  count : Nat
  tree  : Tree
  deriving Lean.ToExpr, Inhabited

def Whole.ok (p : Whole) : Bool := p.count ≤ 6 && treeOk p.fns.length p.count 0 p.tree

/-- The function's own code. After it come the functions that it calls, one after the other. -/
def own (p : Whole) (start : Option Nat → Nat) : List Instr := treeCode start p.count 0 0 p.tree

/-- How long the function's own code is. That doesn't depend on where the others start, because every `call` is five bytes. -/
def ownLength (p : Whole) : Nat := (assemble (own p fun _ => 0)).length

/-- Where function `f` starts. -/
def start (p : Whole) : Option Nat → Nat
  | none => 0
  | some f => ownLength p + ((p.fns.take f).flatMap Fn.code).length

/-- The whole function, as bytes, with everything that it calls. -/
def bytes (p : Whole) : List Byte := assemble (own p (start p)) ++ p.fns.flatMap Fn.code

/-- Everything has to fit in what a `call` or a jump can reach. -/
def fits (p : Whole) : Bool := (assemble (own p (start p))).length = ownLength p && (bytes p).length < 2 ^ 31

/-- How much of the stack a call needs before the other function gets any: what it saves, and then the numbers that go over the stack, or the address to go back to and
what the other function needs. -/
def frame (n g : Nat) (args : List Num) (theirs : Nat) : Nat := 8 * (saved n g).length + max (8 * spill args) (8 + theirs)

/-- **English:** so much of the stack is enough for these steps. -/
def Enough (n : Nat) (gs : List (Got 64)) (stack : Nat) : Nat → List Step → Prop
  | _, [] => True
  | g, .call f args kept info :: ss => frame n g args (gs[info]?.getD default).stack ≤ stack ∧ Enough n gs stack (Step.after g (.call f args kept info)) ss
  | g, s :: ss => Enough n gs stack (s.after g) ss

theorem Enough.call {n : Nat} {gs : List (Got 64)} {stack g : Nat} {f : Option Nat} {args : List Num} {kept info : Nat} {ss : List Step}
    (h : frame n g args (gs[info]?.getD default).stack ≤ stack) (rest : Enough n gs stack (Step.after g (.call f args kept info)) ss) :
    Enough n gs stack g (.call f args kept info :: ss) := ⟨h, rest⟩

/-- A function that calls itself needs `f` boxes for each time that it's in the middle of a call, and `b` for the last time. `m` says how often that is at most. -/
theorem frame_deeper {n g : Nat} {args : List Num} {f b m m' : Nat} (h : m' < m) (hf : frame n g args 0 ≤ f) : frame n g args (f * m' + b) ≤ f * m + b := by
  have := Nat.mul_le_mul_left f h
  rw [Nat.mul_succ] at this
  unfold frame at *; omega
theorem frame_less {n g : Nat} {args : List Num} {f b m theirs : Nat} (h : frame n g args theirs ≤ b) : frame n g args theirs ≤ f * m + b :=
  Nat.le_trans h (Nat.le_add_left ..)
theorem frame_more {n g : Nat} {args : List Num} {c theirs : Nat} (h : frame n g args 0 ≤ c) : frame n g args theirs ≤ c + theirs := by
  unfold frame at *; omega
theorem frame_theirs {n g : Nat} {args : List Num} {theirs stack : Nat} (h : frame n g args theirs ≤ stack) (small : stack < 2 ^ 31) : theirs < 2 ^ 31 := by
  unfold frame at h; omega

/-! ## The proof -/

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`. -/
def rank (n : Nat) (q : Reg) : Nat := (free n).idxOf? q |>.elim 0 (· + 1)

theorem rank_work : ∀ n ≤ 6, ∀ d < limits.room n, rank n (work n d) = d + 1 := by decide
theorem rank_param : ∀ n ≤ 6, ∀ i < n, rank n (param i) = 0 := by decide
theorem rank_first : ∀ n ≤ 6, rank n rdi = 0 ∧ rank n rsi = 0 := by decide
theorem work_plain : ∀ n ≤ 6, ∀ d < limits.room n, work n d ≠ rsp ∧ work n d ∉ theirs := by decide
theorem param_plain : ∀ i, param i ≠ rsp ∧ param i ∉ theirs := by
  have : ∀ i < 6, param i ≠ rsp ∧ param i ∉ theirs := by decide
  intro i
  by_cases h : i < 6
  · exact this i h
  · rw [param, List.getElem?_eq_none (by simp [params]; omega)]; decide
theorem param_ne : ∀ i < 6, ∀ j < 6, i ≠ j → param i ≠ param j := by decide
theorem room_le : ∀ n ≤ 6, limits.room n ≤ 7 := by decide

/-- The argument's numbers are in their registers. -/
def Has (xs : List Word) (c : Core) : Prop := ∀ i (h : i < xs.length), c.r (param i) = xs[i]

/-- The first `g` things that it got are in the registers to work in. -/
def HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : Core) : Prop := ∀ k < g, c.r (work n k) = (gs[k]?.getD default).value.full

/-- What stays the same below `d` keeps the argument and everything it got. -/
theorem Has.keep {xs : List Word} (few : xs.length ≤ 6) {c c' : Core} {d : Nat} (has : Has xs c) (same : ∀ q, rank xs.length q ≤ d → c'.r q = c.r q) : Has xs c' :=
  fun i hi => (same _ (by rw [rank_param _ few i hi]; omega)).trans (has i hi)
theorem HasGot.keep {n : Nat} (few : n ≤ 6) {gs : List (Got 64)} {g d : Nat} (le : g ≤ limits.room n) (le' : g ≤ d) {c c' : Core} (got : HasGot n gs g c)
    (same : ∀ q, rank n q ≤ d → c'.r q = c.r q) : HasGot n gs g c' :=
  fun k hk => (same _ (by rw [rank_work n few k (by omega)]; omega)).trans (got k hk)

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .mov d _ | .num d _ | .add d _ | .sub d _ | .low d _ => d ≠ rsp ∧ d ∉ theirs
  | .cmp .. => True
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.stores {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) (a : Word) : ¬ Stores s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.looks {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) (a : Word) : ¬ Looks s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.mem {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) : (run s is).2 = s.2 :=
  funext fun a => run_other (Quiet.stores h s a)

theorem copy_quiet {d s : Reg} (h : d ≠ rsp ∧ d ∉ theirs) : ∀ i ∈ copy d s, Quiet i := by
  unfold copy; split
  · nofun
  · intro i hi; cases List.mem_singleton.1 hi; exact h

theorem copy_right (d q : Reg) (s : Core × Mem 64) :
    (run s (copy d q)).1.r d = s.1.r q ∧ ∀ p, p ≠ d → (run s (copy d q)).1.r p = s.1.r p := by
  unfold copy; split
  · subst d; exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨set_same .., fun _ => set_other _ _⟩

theorem rank_ne {n d : Nat} (few : n ≤ 6) (hd : d < limits.room n) {q : Reg} (hq : rank n q ≤ d) : q ≠ work n d := by
  rintro rfl; rw [rank_work n few d hd] at hq; omega

/-- The register that a number ends up in, seen from the next free one. -/
theorem reg_rank {n g d room : Nat} (few : n ≤ 6) (le : g ≤ limits.room n) (_ : g ≤ d) (hi : 0 < room → d + room ≤ limits.room n) (e : Num)
    (ok : e.ok limits n g room = true) : rank n (reg n e d) ≤ g ∨ (rank n (reg n e d) = d + 1 ∧ 1 ≤ room) := by
  cases e with
  | arg i => have : i < n := by simpa [Num.ok] using ok
             left; rw [reg, rank_param n few i this]; omega
  | got k => have : k < g := by simpa [Num.ok] using ok
             left; rw [reg, rank_work n few k (by omega)]; omega
  | _ =>
    have : 1 ≤ room := by simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok; omega
    right; have := hi this; exact ⟨by rw [reg, rank_work n few d (by omega)]; all_goals nofun, by omega⟩

/-- The code for a number works it out, loads and stores nothing, and touches only its own registers. -/
theorem code_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem 64)
    (le : g ≤ limits.room xs.length) (lo : g ≤ d) (hi : 0 < room → d + room ≤ limits.room xs.length) (ok : e.ok limits xs.length g room = true)
    (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ code xs.length e d, Quiet i) ∧ (run s (code xs.length e d)).1.r (reg xs.length e d) = e.eval xs gs ∧ rank xs.length (reg xs.length e d) ≤ d + 1 ∧
      ∀ q, rank xs.length q ≤ d → (run s (code xs.length e d)).1.r q = s.1.r q := by
  have rk {d room : Nat} (e : Num) (lo : g ≤ d) (hi : 0 < room → d + room ≤ limits.room xs.length) (ok : e.ok limits xs.length g room = true) :=
    reg_rank few le lo hi e ok
  -- Two numbers that go into one.
  have both {a b : Num} {d room : Nat} (s : Core × Mem 64) (lo : g ≤ d) (r1 : 1 ≤ room) (hi : d + room ≤ limits.room xs.length)
      (oka : a.ok limits xs.length g room = true) (okb : b.ok limits xs.length g (room - 1) = true)
      (iha : (∀ i ∈ code xs.length a d, Quiet i) ∧ (run s (code xs.length a d)).1.r (reg xs.length a d) = a.eval xs gs ∧ rank xs.length (reg xs.length a d) ≤ d + 1 ∧
        ∀ q, rank xs.length q ≤ d → (run s (code xs.length a d)).1.r q = s.1.r q)
      (ihb : (∀ i ∈ code xs.length b (d + 1), Quiet i) ∧ (run (run s (code xs.length a d)) (code xs.length b (d + 1))).1.r (reg xs.length b (d + 1)) = b.eval xs gs ∧
        rank xs.length (reg xs.length b (d + 1)) ≤ d + 1 + 1 ∧
        ∀ q, rank xs.length q ≤ d + 1 → (run (run s (code xs.length a d)) (code xs.length b (d + 1))).1.r q = (run s (code xs.length a d)).1.r q) :
      let u := run s (code xs.length a d ++ code xs.length b (d + 1) ++ copy (work xs.length d) (reg xs.length a d))
      (∀ i ∈ code xs.length a d ++ code xs.length b (d + 1) ++ copy (work xs.length d) (reg xs.length a d), Quiet i) ∧
        u.1.r (work xs.length d) = a.eval xs gs ∧ u.1.r (reg xs.length b (d + 1)) = b.eval xs gs ∧ ∀ q, rank xs.length q ≤ d → u.1.r q = s.1.r q := by
    obtain ⟨qa, va, ra, ka⟩ := iha
    obtain ⟨qb, vb, rb, kb⟩ := ihb
    have hd : d < limits.room xs.length := by omega
    -- The register of `b` isn't the one that `a` is copied to.
    have ne : reg xs.length b (d + 1) ≠ work xs.length d := by
      intro e
      have e := congrArg (rank xs.length) e
      rw [rank_work _ few d hd] at e
      rcases rk b (d := d + 1) (by omega) (by omega) okb with h | h <;> omega
    obtain ⟨c1, c2⟩ := copy_right (work xs.length d) (reg xs.length a d) (run (run s (code xs.length a d)) (code xs.length b (d + 1)))
    refine ⟨fun i hi => ?_, ?_, ?_, fun q hq => ?_⟩
    · simp only [List.mem_append] at hi
      rcases hi with (hi | hi) | hi
      · exact qa i hi
      · exact qb i hi
      · exact copy_quiet (work_plain _ few d hd) i hi
    · rw [run_append, run_append, c1, kb _ (by omega), va]
    · rw [run_append, run_append, c2 _ ne, vb]
    · rw [run_append, run_append]
      exact (c2 q (rank_ne few hd hq)).trans ((kb q (by omega)).trans (ka q hq))
  induction e generalizing d room s with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    exact ⟨nofun, (has i hi).trans (by simp [Num.eval, hi]), by rw [reg, rank_param _ few i hi]; omega, fun _ _ => rfl⟩
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    exact ⟨nofun, got k hk, by rw [reg, rank_work _ few k (by omega)]; omega, fun _ _ => rfl⟩
  | lit v =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd : d < limits.room xs.length := by have := hi (by omega); omega
    refine ⟨?_, (set_same ..).trans ?_, by rw [reg, rank_work _ few d hd]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi; cases List.mem_singleton.1 hi; exact work_plain _ few d hd
    · apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
    · intro q hq; exact set_other _ _ (rank_ne few hd hq)
  | add a b iha ihb | sub a b iha ihb =>
    simp only [Num.ok, limits, Bool.and_eq_true, decide_eq_true_eq, true_and] at ok
    have hd := hi (by omega)
    have ha := iha d room s lo hi ok.1.2 has got
    obtain ⟨q, va, vb, k⟩ := both s lo ok.1.1 hd ok.1.2 ok.2 ha
      (ihb (d + 1) (room - 1) (run s (code xs.length a d)) (by omega) (by omega) ok.2 (has.keep few ha.2.2.2) (got.keep few le lo ha.2.2.2))
    refine ⟨?_, ?_, by rw [reg, rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact q i hi
      · cases List.mem_singleton.1 hi; exact work_plain _ few d (by omega)
    · rw [code, run_append]
      refine (set_same ..).trans ?_
      rw [va, vb]; rfl
    · intro q hq
      rw [code, run_append]
      exact (set_other _ _ (rank_ne few (by omega) hq)).trans (k q hq)
  | byte a iha =>
    simp only [Num.ok, limits, Bool.and_eq_true, decide_eq_true_eq, true_and] at ok
    have hd := hi (by omega)
    obtain ⟨q, v, r, k⟩ := iha d room s lo hi ok.2 has got
    refine ⟨?_, ?_, by rw [reg, rank_work _ few d (by omega)]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact q i hi
      · cases List.mem_singleton.1 hi; exact work_plain _ few d (by omega)
    · rw [code, run_append]
      refine (set_same ..).trans ?_
      rw [v]; rfl
    · intro q hq
      rw [code, run_append]
      exact (set_other _ _ (rank_ne few (by omega) hq)).trans (k q hq)

/-- The address that the instruction works out is the one we mean. -/
theorem place_right {xs : List Word} {gs : List (Got 64)} {n g room : Nat} {p : Place} (ok : p.ok limits n g room = true) {v : Word}
    (base : v = p.base.eval xs gs) : v + (rest p).signExtend 64 = p.eval xs gs := by
  simp only [Place.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  subst base
  rw [Place.eval, BitVec.setWidth_eq]; unfold Place.number rest
  cases e : p.offset with
  | none => simp
  | some i =>
    rw [e] at ok; dsimp only; congr 1
    have small : i < 2 ^ 31 := by simpa using ok.2
    have : (BitVec.ofNat 32 i).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
    simp only [Option.getD_some]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false this]
    apply BitVec.eq_of_toNat_eq; simp; omega

/-- And so is the place that a call or a jump goes to, forwards or backwards. -/
theorem far_right (place : Word) {to from_ : Nat} (ht : to < 2 ^ 31) (hf : from_ < 2 ^ 31) :
    place + BitVec.ofNat 64 from_ + (far to from_).signExtend 64 = place + BitVec.ofNat 64 to := by
  rw [BitVec.add_assoc]; congr 1
  have fn : (far to from_).toNat = (to + 2 ^ 32 - from_) % 2 ^ 32 := BitVec.toNat_ofNat ..
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide, fn]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fn]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-! ### Getting an argument ready -/

/-- Two numbers go where a function looks for them. -/
theorem two_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (a b : Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (oka : a.ok limits xs.length g (limits.room xs.length - g - 1) = true) (okb : b.ok limits xs.length g (limits.room xs.length - g - 1) = true)
    (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ argCode xs.length g [a, b], Quiet i) ∧ (run s (argCode xs.length g [a, b])).1.r rdi = a.eval xs gs ∧
      (run s (argCode xs.length g [a, b])).1.r rsi = b.eval xs gs := by
  obtain ⟨qa, va, -, ka⟩ := code_right few a g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) oka has got
  have rg := rank_work _ few g lt
  have wp := work_plain _ few g lt
  obtain ⟨r0, r1⟩ := rank_first _ few
  let s₁ := run s (code xs.length a g)
  obtain ⟨c1, c2⟩ := copy_right (work xs.length g) (reg xs.length a g) s₁
  let s₂ := run s₁ (copy (work xs.length g) (reg xs.length a g))
  have k₂ : ∀ q, rank xs.length q ≤ g → s₂.1.r q = s.1.r q := fun q hq => (c2 q (rank_ne few lt hq)).trans (ka q hq)
  obtain ⟨qb, vb, -, kb⟩ := code_right few b (g + 1) (limits.room xs.length - g - 1) s₂ (by omega) (by omega) (by omega) okb (has.keep few k₂) (got.keep few (by omega) (Nat.le_refl _) k₂)
  let s₃ := run s₂ (code xs.length b (g + 1))
  obtain ⟨d1, d2⟩ := copy_right rsi (reg xs.length b (g + 1)) s₃
  let s₄ := run s₃ (copy rsi (reg xs.length b (g + 1)))
  obtain ⟨e1, e2⟩ := copy_right rdi (work xs.length g) s₄
  have all : run s (argCode xs.length g [a, b]) = run s₄ (copy rdi (work xs.length g)) := by simp only [argCode, run_append]; rfl
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · simp only [argCode, List.mem_append] at hi
    rcases hi with (((hi | hi) | hi) | hi) | hi
    · exact qa i hi
    · exact copy_quiet wp i hi
    · exact qb i hi
    · exact copy_quiet (by decide) i hi
    · exact copy_quiet (by decide) i hi
  · rw [all]
    refine e1.trans ((d2 _ (by intro h; rw [h] at rg; omega)).trans ?_)
    exact (kb _ (by omega)).trans (c1.trans va)
  · rw [all]; exact (e2 rsi (by decide)).trans (d1.trans vb)

/-- Work out some numbers, and put them on the stack one after the other. -/
theorem pushing {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (ok : args.all (·.ok limits xs.length g (limits.room xs.length - g - 1)) = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1)
    (small : 8 * args.length < 2 ^ 64) :
    (∀ i ∈ pushes xs.length g args, Onward i) ∧
    (∀ q, q ≠ rsp → rank xs.length q ≤ g → (run s (pushes xs.length g args)).1.r q = s.1.r q) ∧
    (run s (pushes xs.length g args)).1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * args.length) ∧
    Stacked (run s (pushes xs.length g args)).2 (s.1.r rsp - BitVec.ofNat 64 (8 * args.length)) (args.reverse.map (·.eval xs gs)) ∧
    (∀ a, Stores s (pushes xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * args.length) ∧
    ∀ a, ¬ Looks s (pushes xs.length g args) a := by
  induction args generalizing s with
  | nil => exact ⟨nofun, fun _ _ _ => rfl, (BitVec.sub_zero _).symm, trivial, fun _ h => h.elim, fun _ => id⟩
  | cons e args ih =>
    simp only [List.length_cons] at small
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨q₁, v₁, -, k₁⟩ := code_right few e g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) ok.1 has got
    let s₁ := run s (code xs.length e g)
    have sp₁ : s₁.1.r rsp = s.1.r rsp := run_plain (fun i hi => (q₁ i hi).plain) s rsp (.inl rfl)
    have mem₁ : s₁.2 = s.2 := Quiet.mem q₁ s
    let s₂ := run s₁ [.push (reg xs.length e g)]
    have r₂ (q : Reg) (h : q ≠ rsp) : s₂.1.r q = s₁.1.r q := set_other _ _ h
    have sp₂ : s₂.1.r rsp = s.1.r rsp - BitVec.ofNat 64 8 := (set_same s₁.1 rsp (s₁.1.r rsp - 8)).trans (by rw [sp₁]; rfl)
    have k₂ (q : Reg) (h : q ≠ rsp) (hq : rank xs.length q ≤ g) : s₂.1.r q = s.1.r q := (r₂ q h).trans (k₁ q hq)
    have has₂ : Has xs s₂.1 := fun i hi => (k₂ _ (param_plain i).1 (by rw [rank_param _ few i hi]; omega)).trans (has i hi)
    have got₂ : HasGot xs.length gs g s₂.1 := fun k hk =>
      (k₂ _ (work_plain _ few k (by omega)).1 (by rw [rank_work _ few k (by omega)]; omega)).trans (got k hk)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := ih s₂ ok.2 has₂ got₂ (by omega)
    rw [sp₂] at sp there stores
    have split : run s (pushes xs.length g (e :: args)) = run s₂ (pushes xs.length g args) := by
      simp only [pushes, List.flatMap_cons, run_append]; rfl
    have total : s.1.r rsp - BitVec.ofNat 64 8 - BitVec.ofNat 64 (8 * args.length) = s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) := by
      rw [sub_sub, List.length_cons]; congr 2; omega
    rw [total] at sp there
    have parts : pushes xs.length g (e :: args) = code xs.length e g ++ ([.push (reg xs.length e g)] ++ pushes xs.length g args) := by
      simp [pushes]
    refine ⟨fun i hi => ?_, fun q h hq => ?_, by rw [split]; exact sp, ?_, ?_, ?_⟩
    · rw [parts] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (q₁ i hi).plain.onward
      · rcases List.mem_append.1 hi with hi | hi
        · cases List.mem_singleton.1 hi; trivial
        · exact on i hi
    · rw [split]; exact (regs q h hq).trans (k₂ q h hq)
    · rw [split, List.reverse_cons, List.map_append, Stacked.append]
      refine ⟨there, ?_, trivial⟩
      have e' : s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) + BitVec.ofNat 64 (8 * (args.reverse.map (·.eval xs gs)).length) =
          s.1.r rsp - BitVec.ofNat 64 8 := by
        rw [sub_add _ (by simp; omega)]; congr 2; simp; omega
      rw [e']
      have put : wordAt s₂.2 (s.1.r rsp - BitVec.ofNat 64 8) = e.eval xs gs := by
        have := wordAt_putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg xs.length e g))
        rw [v₁, sp₁] at this; exact (show wordAt (putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg xs.length e g))) _ = _ by rw [v₁, sp₁]; exact this)
      refine (wordAt_same fun a ha => ?_).trans put
      refine run_other (s := s₂) fun h => ?_
      have h := stores a h
      have := a.isLt; have := (s.1.r rsp).isLt
      simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha h; omega
    · intro a h
      rw [parts, stores_append, stores_append] at h
      rcases h with h | h | h
      · exact (Quiet.stores q₁ _ _ h).elim
      · have h : row (s₁.1.r rsp - BitVec.ofNat 64 8) 8 a := h.elim id False.elim
        rw [sp₁, row_depth (by omega) (by omega)] at h
        simp only [List.length_cons]; omega
      · have h := stores a h
        have := a.isLt; have := (s.1.r rsp).isLt
        simp only [depth, List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
    · intro a h
      rw [parts, looks_append, looks_append] at h
      rcases h with h | h | h
      · exact Quiet.looks q₁ _ _ h
      · exact h.elim id id
      · exact looks a h

theorem params_take (k : Nat) (h : k ≤ 6) : rsp ∉ params.take k ∧ (∀ q ∈ params.take k, q ∉ theirs) ∧ (params.take k).length = k := by
  have a : rsp ∉ params := by decide
  have b : ∀ q ∈ params, q ∉ theirs := by decide
  exact ⟨fun h => a (List.mem_of_mem_take h), fun q h => b q (List.mem_of_mem_take h), by simp [params]; omega⟩

private theorem arg_quiet {xs : List Word} {gs : List (Got 64)} {g : Nat} {s : Core × Mem 64} {args : List Num}
    (h : ∀ i ∈ argCode xs.length g args, Quiet i) (v : ∀ i (h : i < args.length), (run s (argCode xs.length g args)).1.r (param i) = args[i].eval xs gs) :
    let t := run s (argCode xs.length g args)
    (∀ i ∈ argCode xs.length g args, Onward i) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, Stores s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, Looks s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args :=
  ⟨fun i hi => (h i hi).plain.onward, v, run_plain (fun i hi => (h i hi).plain) s, fun _ h' => (Quiet.stores h _ _ h').elim,
    fun _ h' => (Quiet.looks h _ _ h').elim⟩

/-- The code for another function's argument works it out, and changes nothing that matters to this one. On the stack it uses only the next boxes. -/
theorem arg_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (few' : args.length ≤ 6) (ok : args.all (·.ok limits xs.length g (limits.room xs.length - g - 1)) = true) (has : Has xs s.1)
    (got : HasGot xs.length gs g s.1) :
    let t := run s (argCode xs.length g args)
    (∀ i ∈ argCode xs.length g args, Onward i) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, Stores s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, Looks s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args := by
  have quiet := @arg_quiet xs gs g s
  match args, few', ok with
  | [], _, _ => exact quiet (args := []) nofun nofun
  | [a], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨q, v, -, -⟩ := code_right few a g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) ok has got
    refine quiet (args := [a]) (fun i hi => (List.mem_append.1 hi).elim (q i) (copy_quiet (by decide) i)) fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    rw [argCode, run_append]; exact (copy_right rdi (reg xs.length a g) _).1.trans v
  | [a, b], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    obtain ⟨q, va, vb⟩ := two_right few a b s lt ok.1 ok.2 has got
    refine quiet (args := [a, b]) q fun i hi => ?_
    match i, hi with
    | 0, _ => exact va
    | 1, _ => exact vb
  | a :: b :: c :: more, few', ok =>
    generalize e : a :: b :: c :: more = args at few' ok ⊢
    have three : 2 < args.length := by rw [← e]; simp
    have code_ : argCode xs.length g args = pushes xs.length g args ++ (params.take args.length).reverse.map .pop := by rw [← e]; rfl
    have sp_ : spill args = args.length := ite_eq_right (by omega)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := pushing few args s lt ok has got (by omega)
    obtain ⟨nosp, noth, len⟩ := params_take args.length few'
    let s₁ := run s (pushes xs.length g args)
    -- Which number goes to which register.
    let v : Reg → Word := fun q => (((params.idxOf? q).bind (args[·]?)).map (·.eval xs gs)).getD 0
    have vp (i : Nat) (hi : i < args.length) : v (param i) = args[i].eval xs gs := by
      have : ∀ i < 6, params.idxOf? (param i) = some i := by decide
      simp [v, this i (by omega), List.getElem?_eq_getElem hi]
    have list : (params.take args.length).map v = args.map (·.eval xs gs) := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, len]) fun i h1 h2 => ?_
      have hi : i < args.length := by simpa using h2
      have : (params.take args.length)[i]'(by omega) = param i := by
        rw [param, List.getElem_take, List.getElem?_eq_getElem (by simp [params]; omega)]; rfl
      rw [List.getElem_map, List.getElem_map, this, vp i hi]
    obtain ⟨m₂, sp₂, r₂, o₂, l₂, w₂⟩ := pops_right (params.take args.length).reverse (by simpa using nosp) s₁ v
      (by rw [show s₁.1.r rsp = _ from sp, List.map_reverse, list, ← List.map_reverse]; exact there) (by simp only [List.length_reverse, len]; omega)
    simp only [List.length_reverse, List.mem_reverse, len] at sp₂ r₂ o₂ l₂
    rw [show s₁.1.r rsp = _ from sp] at sp₂ l₂
    have split : run s (argCode xs.length g args) = run s₁ ((params.take args.length).reverse.map .pop) := by rw [code_, run_append]
    have mem_param (i : Nat) (hi : i < args.length) : param i ∈ params.take args.length := by
      have : (params.take args.length)[i]'(by omega) = param i := by
        rw [param, List.getElem_take, List.getElem?_eq_getElem (by simp [params]; omega)]; rfl
      rw [← this]; exact List.getElem_mem _
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun q hq => ?_, fun a h => ?_, fun a h => ?_⟩
    · rw [code_] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact on i hi
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi; trivial
    · rw [split, r₂ _ (mem_param i hi), vp i hi]
    · rw [split]
      rcases hq with rfl | hq
      · rw [sp₂, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact BitVec.sub_zero _
      · have : q ≠ rsp := by rintro rfl; revert hq; decide
        have r0 : ∀ n ≤ 6, ∀ q ∈ theirs, rank n q = 0 := by decide
        exact (o₂ q (fun h => noth q h hq) this).trans (regs q this (by rw [r0 _ few q hq]; omega))
    · rw [code_, stores_append] at h
      rw [sp_]; exact h.elim (stores a) fun h => (w₂ a h).elim
    · rw [code_, looks_append] at h
      rw [sp_]
      refine h.elim (fun h => (looks a h).elim) fun h => ?_
      have h := l₂ a h
      rw [row_depth (Nat.le_refl _) (by omega)] at h; omega

/-! ### What holds between two steps -/

variable {T : Target 64} (K : Speaks T) {α : Type} [Passed α] (x : α) (whole : List Byte) (place : Word) (n : Nat) (s₀ : T.chip.S)

/-- What the function may write to: what came with the argument, and its part of the stack. -/
abbrev Mine : Word → Prop := fun a => (Passed.memory x).Has a ∨ T.stack s₀.1 n a
/-- What it may only look at. -/
abbrev Loan : Word → Prop := fun a => row place whole.length a ∨ Passed.Lends x a ∨ T.slip s₀.1 a

/-- **English:** the function is at byte `off` of its code, and got `g` things so far. The stack pointer and the caller's registers are as they were
at the start, and so is all the memory that isn't its own. `M` is what memory should be. Only on its own part of the stack it may be something else. -/
structure Between (gs : List (Got 64)) (g off : Nat) (c : T.chip.Core) (m M : Mem 64) : Prop where
  loaded : Loaded whole place (K.get c) m
  pc     : (K.get c).pc = place + BitVec.ofNat 64 off
  kept   : ∀ q, q = rsp ∨ q ∈ theirs → (K.get c).r q = (K.get s₀.1).r q
  ready  : K.ready c
  has    : Has (Passed.words 64 x) (K.get c)
  got    : HasGot (Passed.words 64 x).length gs g (K.get c)
  off_   : ∀ a, ¬ T.stack s₀.1 n a → m a = M a
  rest   : ∀ a, ¬ Mine x n s₀ a → m a = s₀.2 a

variable {K x whole place n s₀}

/-- Some plain instructions, one after the other. -/
theorem Between.go {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) {is : List Instr} (plain : ∀ i ∈ is, Plain i)
    (sits : Sits whole (assemble is) off) (looks : ∀ a, Looks (K.get c, m) is a → (Passed.memory x).Has a ∨ Passed.Lends x a)
    (stores : ∀ a, Stores (K.get c, m) is a → (Passed.memory x).Has a) {g' : Nat} {M' : Mem 64}
    (has : Has (Passed.words 64 x) (run (K.get c, m) is).1) (got : HasGot (Passed.words 64 x).length gs g' (run (K.get c, m) is).1)
    (mem : ∀ a, ¬ T.stack s₀.1 n a → (run (K.get c, m) is).2 a = M' a) :
    ∃ c' m', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs g' (off + (assemble is).length) c' m' M' ∧ (K.get c', m') = run (K.get c, m) is := by
  obtain ⟨path, loaded⟩ := go_on K room (fun i hi => (plain i hi).onward) sits b.loaded b.pc
    (fun a h => (looks a h).imp .inl fun h => .inr (.inl h)) fun a h => .inl (stores a h)
  have e : K.get (K.set c (run (K.get c, m) is).1) = (run (K.get c, m) is).1 := K.get_set ..
  refine ⟨_, _, path, ⟨?_, ?_, fun q hq => ?_, K.ready_set _ b.ready, ?_, ?_, mem, fun a h => ?_⟩, Prod.ext e rfl⟩
  · rw [e]; exact loaded
  · rw [e, run_pc fun i hi => (plain i hi).onward, b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [e]; exact (run_plain plain _ q hq).trans (b.kept q hq)
  · rw [e]; exact has
  · rw [e]; exact got
  · exact (run_other fun h' => h (.inl (stores a h'))).trans (b.rest a h)

/-- A jump, inside the function's own code. `c'` is the core after it. -/
theorem Between.jump {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) {i : Instr} (sits : Sits whole i.bytes off) {off' : Nat}
    (is : ∀ k m, (Core.exec k m i).2 = m ∧ (Core.exec k m i).1.r = k.r) (none_ : ∀ k a, ¬ Core.loads k i a ∧ ¬ Core.stores k i a)
    (to : ((K.get c).exec m i).1.pc = place + BitVec.ofNat 64 off') :
    ∃ c', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ gs g off' c' m M ∧
      K.get c' = ((K.get c).exec m i).1 := by
  obtain ⟨path, loaded⟩ := one_of K room sits b.loaded b.pc (fun a h => ((none_ _ a).1 h).elim) fun a h => ((none_ _ a).2 h).elim
  obtain ⟨mem, regs⟩ := is (K.get c) m
  have e : K.get (K.set c ((K.get c).exec m i).1) = ((K.get c).exec m i).1 := K.get_set ..
  rw [mem] at path loaded
  refine ⟨_, path, ⟨by rw [e]; exact loaded, by rw [e]; exact to, fun q hq => ?_, K.ready_set _ b.ready, ?_, ?_, b.off_, b.rest⟩, e⟩
  · rw [e, regs]; exact b.kept q hq
  · rw [e]; intro i hi; rw [regs]; exact b.has i hi
  · rw [e]; intro k hk; rw [regs]; exact b.got k hk

/-- Lean finds this by itself, but too slowly for the proofs below. -/
private instance (q : Reg) (l : List Reg) : Decidable (q ∈ l) := List.instDecidableMemOfLawfulBEq q l

theorem saved_length : ∀ n ≤ 6, ∀ g < limits.room n, (saved n g).length ≤ 13 ∧ (saved n g).length % 2 = 1 := by decide
theorem saved_not : ∀ n ≤ 6, ∀ g < limits.room n, rsp ∉ saved n g ∧ ∀ q ∈ theirs, q ∉ saved n g := by decide
theorem saved_params : ∀ n ≤ 6, ∀ g < limits.room n, ∀ i < n, param i ∈ saved n g := by decide
theorem saved_work : ∀ n ≤ 6, ∀ g < limits.room n, ∀ k < g, work n k ∈ saved n g := by decide
theorem saved_free : ∀ n ≤ 6, ∀ g < limits.room n, ∀ k < limits.room n, g ≤ k → work n k ∉ saved n g := by decide
theorem saved_facts : ∀ n ≤ 6, ∀ g < limits.room n, (saved n g).length ≤ 13 ∧ (saved n g).length % 2 = 1 ∧ rsp ∉ saved n g ∧
    (∀ q ∈ theirs, q ∉ saved n g) ∧ (∀ i < n, param i ∈ saved n g) ∧ (∀ k < g, work n k ∈ saved n g) ∧ ∀ k < limits.room n, g ≤ k → work n k ∉ saved n g := by
  intro n hn g hg
  exact ⟨(saved_length n hn g hg).1, (saved_length n hn g hg).2, (saved_not n hn g hg).1, (saved_not n hn g hg).2, saved_params n hn g hg, saved_work n hn g hg,
    saved_free n hn g hg⟩
theorem work_ne : ∀ n ≤ 6, ∀ g < limits.room n, 0 < g → work n g ≠ rax := by decide

/-- What the answer's registers held ends up where it's kept, and nothing else that matters changes. -/
theorem keep_right {n g : Nat} (few : n ≤ 6) (kept : Nat) (lt : g + kept ≤ limits.room n) (s : Core × Mem 64) :
    (∀ i ∈ keep n g kept, Quiet i) ∧ (1 ≤ kept → (run s (keep n g kept)).1.r (work n g) = s.1.r rax) ∧
      (2 ≤ kept → (run s (keep n g kept)).1.r (work n (g + 1)) = s.1.r rdx) ∧
      ∀ q, (1 ≤ kept → q ≠ work n g) → (2 ≤ kept → q ≠ work n (g + 1)) → (run s (keep n g kept)).1.r q = s.1.r q := by
  by_cases h₁ : 1 ≤ kept
  · have lt0 : g < limits.room n := by omega
    have wp := work_plain n few g lt0
    by_cases h₂ : 2 ≤ kept
    · have lt1 : g + 1 < limits.room n := by omega
      obtain ⟨b1, b2⟩ := copy_right (work n (g + 1)) rdx s
      obtain ⟨c1, c2⟩ := copy_right (work n g) rax (run s (copy (work n (g + 1)) rdx))
      have all : run s (keep n g kept) = run (run s (copy (work n (g + 1)) rdx)) (copy (work n g) rax) := by simp only [keep, h₁, h₂, ite_true, run_append]
      have ne : work n (g + 1) ≠ work n g := by
        intro e; have e := congrArg (rank n) e; rw [rank_work n few _ lt1, rank_work n few _ lt0] at e; omega
      refine ⟨fun i hi => ?_, fun _ => ?_, fun _ => ?_, fun q h h' => ?_⟩
      · simp only [keep, h₁, h₂, ite_true, List.mem_append] at hi
        exact hi.elim (copy_quiet (work_plain n few _ lt1) i) (copy_quiet wp i)
      · rw [all, c1, b2 _ (work_ne n few _ lt1 (by omega)).symm]
      · rw [all, c2 _ ne, b1]
      · rw [all, c2 q (h h₁), b2 q (h' h₂)]
    · have code_ : keep n g kept = copy (work n g) rax := by simp only [keep, h₁, h₂, ite_true, ite_false, List.nil_append]
      obtain ⟨c1, c2⟩ := copy_right (work n g) rax s
      rw [code_]; exact ⟨copy_quiet wp, fun _ => c1, fun h => absurd h h₂, fun q h _ => c2 q (h h₁)⟩
  · have h₂ : ¬ 2 ≤ kept := by omega
    have code_ : keep n g kept = [] := by simp only [keep, h₁, h₂, ite_false, List.nil_append]
    rw [code_]; exact ⟨nofun, fun h => absurd h h₁, fun h => absurd h h₂, fun _ _ _ => rfl⟩

/-- **Calling a function**, another one or the same one. All that's used about it is what it promises. -/
theorem call_right {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (even : K.even ((K.get s₀.1).r rsp)) (count : (Passed.words 64 x).length ≤ 6)
    {theirCode : List Byte} {begin : Nat} (there : Sits whole theirCode begin) (short : whole.length < 2 ^ 31) (small : n < 2 ^ 31)
    {start : Option Nat → Nat} {f : Option Nat} (at_ : start f = begin) {args : List Num} {kept info : Nat}
    (sits : Sits whole (assemble (stepCode start (Passed.words 64 x).length off g (.call f args kept info))) off)
    (later : f ≠ none → off + (assemble (stepCode start (Passed.words 64 x).length off g (.call f args kept info))).length < begin)
    (enough : frame (Passed.words 64 x).length g args (gs[info]?.getD default).stack ≤ n)
    (lt0 : g < limits.room (Passed.words 64 x).length) (le2 : kept ≤ 2) (lt : g + kept ≤ limits.room (Passed.words 64 x).length) (few : args.length ≤ 6)
    (ok : args.all (·.ok limits (Passed.words 64 x).length g (limits.room (Passed.words 64 x).length - g - 1)) = true)
    (answers : Answers T theirCode (f ≠ none) (args.map (·.eval (Passed.words 64 x) gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept)
    (true_ : (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Right M)
    (within : (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (g + kept)
        (off + (assemble (stepCode start (Passed.words 64 x).length off g (.call f args kept info))).length) c' m' M' ∧
      (Step.act (Passed.words 64 x) gs g (.call f args kept info)).Does M M' := by
  obtain ⟨β, γ, _, _, x', y', promise, words, answer, second, gave, lent, back⟩ := answers
  simp only [Step.act, ← gave, ← lent, ← back] at true_ within ⊢
  generalize (gs[info]?.getD default).stack = theirs_ at *
  obtain ⟨giveIn, lentIn⟩ := true_
  obtain ⟨giveMine, lentMine, backPart, noTwice⟩ := within
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = (Passed.words 64 x).length := ⟨_, rfl⟩
  rw [← hN] at count sits later enough lt lt0 ok ⊢
  obtain ⟨p13, podd, nosp, noTheirs, paramIn, workIn, workOut⟩ := saved_facts N count g lt0
  -- The pieces of the code.
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = (K.get s₀.1).r rsp := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (saved N g).length := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = spill args := ⟨_, rfl⟩
  have k6 : k ≤ 6 := by rw [hk, spill]; split <;> omega
  rw [← hp] at p13 podd
  obtain ⟨half, odd⟩ : ∃ h, p + 1 = 2 * h := ⟨(p + 1) / 2, by omega⟩
  rw [frame, ← hp, ← hk] at enough
  have enough₁ : 8 * p + 8 * k ≤ n := by omega
  have enough₂ : 8 * p + 8 + theirs_ ≤ n := by omega
  rw [← hsp] at even
  let rel := far (start f) (off + (assemble (before N g args)).length + 5)
  have total : assemble (stepCode start N off g (.call f args kept info)) = assemble ((saved N g).map .push) ++ (assemble (argCode N g args) ++
      (Instr.bytes (.call rel) ++ (assemble (keep N g kept) ++ assemble ((saved N g).reverse.map .pop)))) := by
    simp only [stepCode, before, behind, assemble_append, List.append_assoc]; simp [assemble, rel, before]
  rw [total] at sits later ⊢
  obtain ⟨sits₁, sits⟩ := sits.split
  obtain ⟨sits₂, sits⟩ := sits.split
  obtain ⟨sits₃, sits⟩ := sits.split
  obtain ⟨sits₄, sits₅⟩ := sits.split
  have stackIs (a : Word) : T.stack s₀.1 n a ↔ 0 < depth sp a ∧ depth sp a ≤ n := by
    rw [K.stack, ← hsp, row_depth (Nat.le_refl _) (by omega)]; omega
  have csp : (K.get c).r rsp = sp := (b.kept rsp (.inl rfl)).trans hsp.symm
  -- Save the registers.
  obtain ⟨r₁, sp₁, there₁, w₁, l₁⟩ := pushes_right (saved N g) nosp (K.get c, m) (by omega)
  simp only [csp, ← hp] at sp₁ there₁ w₁
  obtain ⟨path₁, loaded₁⟩ := go_on K room (is := (saved N g).map .push) (by simp [Onward]) sits₁ b.loaded b.pc (fun a h => (l₁ a h).elim)
    fun a h => .inr ((stackIs a).2 (by have := w₁ a h; omega))
  generalize hs₁ : run (K.get c, m) ((saved N g).map .push) = s₁ at *
  have pc₁ : s₁.1.pc = place + BitVec.ofNat 64 (off + (assemble ((saved N g).map .push)).length) := by
    rw [← hs₁, run_pc (by simp [Onward]), b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have has₁ : Has (Passed.words 64 x) s₁.1 := fun i hi => (r₁ _ (param_plain i).1).trans (b.has i hi)
  have got₁ : HasGot (Passed.words 64 x).length gs g s₁.1 := fun k hk =>
    (r₁ _ (work_plain _ (hN ▸ count) k (by rw [← hN]; omega)).1).trans (b.got k hk)
  have mem₁ (a : Word) (h : ¬ T.stack s₀.1 n a) : s₁.2 a = m a := by
    rw [← hs₁]; exact run_other fun h' => h ((stackIs a).2 (by have := w₁ a h'; omega))
  -- Get the argument ready.
  obtain ⟨on₂, v₂, k₂, w₂, l₂⟩ := arg_right (xs := Passed.words 64 x) (gs := gs) (g := g) (hN ▸ count) args s₁ (hN ▸ lt0) few (hN ▸ ok) has₁ got₁
  rw [← hN] at on₂ v₂ k₂ w₂ l₂
  -- Whatever goes over the stack goes right below what's saved.
  have below {a : Word} (h : 0 < depth (s₁.1.r rsp) a ∧ depth (s₁.1.r rsp) a ≤ 8 * spill args) : 8 * p < depth sp a ∧ depth sp a ≤ 8 * p + 8 * k := by
    rw [sp₁, ← hk] at h
    have := a.isLt; have := sp.isLt
    simp only [depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
  let c₁ := K.set c s₁.1
  have e₁ : K.get c₁ = s₁.1 := K.get_set ..
  obtain ⟨path₂, loaded₂⟩ := go_on K room (is := argCode N g args) (c := c₁) (m := s₁.2) on₂ sits₂ (by rw [e₁]; exact loaded₁)
    (by rw [e₁]; exact pc₁) (fun a h => .inl (.inr ((stackIs a).2 (by rw [e₁] at h; have := below (l₂ a h); omega))))
    fun a h => .inr ((stackIs a).2 (by rw [e₁] at h; have := below (w₂ a h); omega))
  rw [e₁, K.set_set] at path₂
  rw [e₁] at loaded₂
  have m₂ (a : Word) (h : ¬ (8 * p < depth sp a ∧ depth sp a ≤ 8 * p + 8 * k)) : (run (s₁.1, s₁.2) (argCode N g args)).2 a = s₁.2 a :=
    run_other fun h' => h (below (w₂ a h'))
  have pc₂ : (run (s₁.1, s₁.2) (argCode N g args)).1.pc =
      place + BitVec.ofNat 64 (off + (assemble ((saved N g).map .push)).length + (assemble (argCode N g args)).length) := by
    rw [run_pc on₂, pc₁, BitVec.add_assoc, ← BitVec.ofNat_add]
  have v₂ : ∀ i (h : i < args.length), (run (s₁.1, s₁.2) (argCode N g args)).1.r (param i) = args[i].eval (Passed.words 64 x) gs := v₂
  have k₂ : ∀ q, q = rsp ∨ q ∈ theirs → (run (s₁.1, s₁.2) (argCode N g args)).1.r q = s₁.1.r q := k₂
  generalize run (s₁.1, s₁.2) (argCode N g args) = s₂ at *
  -- The call itself.
  let c₂ := K.set c s₂.1
  have e₂ : K.get c₂ = s₂.1 := K.get_set ..
  have sp₂ : s₂.1.r rsp = sp - BitVec.ofNat 64 (8 * p) := (k₂ rsp (.inl rfl)).trans sp₁
  let next := place + BitVec.ofNat 64 (off + (assemble (before N g args)).length + 5)
  have len₂ : off + (assemble ((saved N g).map .push)).length + (assemble (argCode N g args)).length = off + (assemble (before N g args)).length := by
    rw [before, assemble_append, List.length_append]; omega
  rw [len₂] at pc₂ sits₃ sits₄ sits₅
  obtain ⟨path₃, loaded₃⟩ := one_of K room (c := c₂) (m := s₂.2) (i := .call rel) sits₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (fun a h => h.elim) (fun a h => .inr ((stackIs a).2 (by
      have h : row ((K.get c₂).r rsp - BitVec.ofNat 64 8) 8 a := h
      rw [e₂, sp₂, sub_sub, row_depth (by omega) (by omega)] at h; omega)))
  rw [e₂, K.set_set] at path₃
  rw [e₂] at loaded₃
  let k₃ := (s₂.1.exec s₂.2 (.call rel)).1
  let m₃ := (s₂.1.exec s₂.2 (.call rel)).2
  have sp₃ : k₃.r rsp = sp - BitVec.ofNat 64 (8 * p + 8) := by
    refine (set_same s₂.1 rsp (s₂.1.r rsp - 8)).trans ?_
    rw [sp₂]; exact sub_sub _ _ 8
  have r₃ (q : Reg) (h : q ≠ rsp) : k₃.r q = s₂.1.r q := set_other _ _ h
  have pcNext : s₂.1.pc + BitVec.ofNat 64 5 = next := by rw [pc₂, BitVec.add_assoc, ← BitVec.ofNat_add]
  have beginLt : begin + theirCode.length < 2 ^ 31 := by have := there.long; omega
  have fromLt : off + (assemble (before N g args)).length + 5 < 2 ^ 31 := by
    have := sits₃.long; simp only [Instr.bytes, Instr.four, List.length_cons, List.length_nil] at this; omega
  have pc₃ : k₃.pc = place + BitVec.ofNat 64 begin := by
    show s₂.1.pc + BitVec.ofNat 64 5 + rel.signExtend 64 = _
    rw [pcNext]; simp only [rel, at_]; exact far_right place (by omega) fromLt
  have top : wordAt m₃ (k₃.r rsp) = next := by
    have : k₃.r rsp = s₂.1.r rsp - 8 := set_same s₂.1 rsp _
    rw [this]; exact (wordAt_putWord s₂.2 _ _).trans pcNext
  have mem₃ (a : Word) (h : ¬ (8 * p < depth sp a ∧ depth sp a ≤ n)) : m₃ a = s₁.2 a := by
    refine (Core.exec_other fun h' => h ?_).trans (m₂ a fun h' => h (by omega))
    have h' : row (s₂.1.r rsp - BitVec.ofNat 64 8) 8 a := h'
    rw [sp₂, sub_sub, row_depth (by omega) (by omega)] at h'; omega
  have mem₃' (a : Word) (h : ¬ T.stack s₀.1 n a) : m₃ a = M a :=
    (mem₃ a fun h' => h ((stackIs a).2 (by omega))).trans ((mem₁ a h).trans (b.off_ a h))
  let c₃ := K.set c k₃
  have e₃ : K.get c₃ = k₃ := K.get_set ..
  -- It's a proper call of the other function.
  have theirStack (a : Word) : T.stack c₃ theirs_ a ↔ 8 * p + 8 < depth sp a ∧ depth sp a ≤ 8 * p + 8 + theirs_ := by
    rw [K.stack, e₃, sp₃, sub_sub, row_depth (by omega) (by omega)]; omega
  have theirSlip (a : Word) : T.slip c₃ a ↔ 8 * p < depth sp a ∧ depth sp a ≤ 8 * p + 8 := by
    rw [K.slip, e₃, sp₃, row_depth (by omega) (by omega)]; omega
  have stackOk (a : Word) (h : T.stack c₃ theirs_ a) : T.stack s₀.1 n a := (stackIs a).2 (by have := (theirStack a).1 h; omega)
  have slipOk (a : Word) (h : T.slip c₃ a) : T.stack s₀.1 n a := (stackIs a).2 (by have := (theirSlip a).1 h; omega)
  have nwords : (Passed.words 64 x').length = args.length := by rw [words, List.length_map]
  have call : Enters T theirCode (place + BitVec.ofNat 64 begin) next x' (c₃, m₃) theirs_ := by
    refine ⟨fun k hk => ?_, by rw [K.pc, e₃]; exact pc₃, ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨fun a ha => ?_, ?_⟩, ?_, ?_⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded₃.bytes _ (by have := there.long; omega)]; exact there.get k hk
    · have hi' : i < args.length := nwords ▸ hi
      have val : (Passed.words 64 x')[i] = args[i].eval (Passed.words 64 x) gs := by simp only [words, List.getElem_map]
      have at_ : T.argument[i]?.map (· c₃) = some (k₃.r (param i)) := by
        rw [K.argument, ← e₃]
        match i, (show i < 6 by omega) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      rw [val, ← v₂ i hi', ← r₃ _ (param_plain i).1]; exact at_
    · have has : (Passed.memory x').Has a := by rw [Piece.Has, hv]; nofun
      exact (mem₃' a fun h => (free a h).1 (giveMine a has)).trans (giveIn a v hv)
    · have has : Among (Passed.lent x') a := ⟨l, hl, by rw [Piece.Has, hv]; nofun⟩
      exact (mem₃' a fun h => (lentMine a has).elim (free a h).1 (free a h).2).trans (lentIn l hl a v hv)
    · rw [e₃]; exact loaded₃.fresh a (there.row ha)
    · rw [e₃]; exact top
    · rw [e₃, sp₃, show 8 * p + 8 = 16 * half by omega]; exact K.even_sub _ even
    · exact K.ready_set _ b.ready
    · exact fun h => room.apart a (.inl (giveMine a ha)) (there.row h)
    · exact fun h => noTwice a ha h
    · exact fun h => (free a (slipOk a h)).1 (giveMine a ha)
    · exact fun h => room.apart a (.inr (stackOk a ha)) (there.row h)
    · exact fun h => (lentMine a h).elim (free a (stackOk a ha)).1 (free a (stackOk a ha)).2
    · intro h; have := (theirSlip a).1 h; have := (theirStack a).1 ha; omega
    · exact fun h => (free a (stackOk a ha)).1 (giveMine a h)
  -- So it comes back, with its answer.
  obtain ⟨⟨c₄, m₄⟩, path₄, home, holds, others, same⟩ := promise.runs _ _ _ call (by
    intro ne h
    have later := later ne
    simp only [List.length_append, Instr.bytes, Instr.four, List.length_cons, List.length_nil] at later
    obtain ⟨i, hi, e⟩ := of_row h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    have e := congrArg BitVec.toNat e
    have := place.isLt
    simp only [next, BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega)
  have path₄ := path₄.mono (code' := row place whole.length) (mine' := Mine x n s₀) (lent' := Loan x whole place s₀) (fun a h => there.row h)
    (fun a h => h.elim (.inl ∘ giveMine a) (.inr ∘ stackOk a)) fun a h => by
      rcases h with h | h | h
      · exact .inr (.inl (there.row h))
      · exact (lentMine a h).imp .inl fun h => .inr (.inl h)
      · exact .inl (.inr (slipOk a h))
  obtain ⟨⟨sp₄, kept₄⟩, ready₄⟩ := K.kept.1 same
  rw [e₃, sp₃] at sp₄
  have sp₄ : (K.get c₄).r rsp = sp - BitVec.ofNat 64 (8 * p) := sp₄.trans ((sub_add sp (j := 8) (by omega)).trans (by congr 2))
  have pc₄ : (K.get c₄).pc = next := (K.pc c₄).symm.trans home
  have mem₄ (a : Word) (h : ¬ (Passed.memory x').Has a) (h' : ¬ T.stack c₃ theirs_ a) : m₄ a = m₃ a := others a h h'
  have rax₄ (h1 : 1 ≤ kept) : (K.get c₄).r rax = (gs[g]?.getD default).value.full := by
    have answer := answer h1
    have hw : 0 < (Passed.words 64 y').length := (List.getElem?_eq_some_iff.1 answer).1
    have h := holds.words 0 hw
    rw [K.answer, ← List.getElem?_eq_getElem, answer] at h
    exact Option.some.inj h
  have rdx₄ (h2 : 2 ≤ kept) : (K.get c₄).r rdx = (gs[g + 1]?.getD default).value.full := by
    have answer := second h2
    have hw : 1 < (Passed.words 64 y').length := (List.getElem?_eq_some_iff.1 answer).1
    have h := holds.words 1 hw
    rw [K.answer, ← List.getElem?_eq_getElem, answer] at h
    exact Option.some.inj h
  have loaded₄ : Loaded whole place (K.get c₄) m₄ := by
    refine loaded₃.keep room (fun a h => mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))) fun a h => ?_
    have := wrote_path K path₄ h
    rwa [show K.get (c₃, m₃).1 = k₃ from e₃] at this
  -- What was saved is still there.
  have there₄ : Stacked m₄ ((K.get c₄).r rsp) ((saved N g).reverse.map (K.get c).r) := by
    rw [sp₄]
    refine Stacked.same there₁ (fun a ha => ?_) (by simp only [List.length_map, List.length_reverse]; omega)
    simp only [List.length_map, List.length_reverse, ← hp] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha
    have ha : 0 < depth sp a ∧ depth sp a ≤ 8 * p := by omega
    have inStack := (stackIs a).2 ⟨ha.1, by omega⟩
    refine (mem₄ a (fun h => (free a inStack).1 (giveMine a h)) fun h => ?_).trans (mem₃ a (by omega))
    have := (theirStack a).1 h; omega
  -- Keep the answer.
  have wp := work_plain N count g lt0
  obtain ⟨q₅, a₅, a₅', o₅⟩ := keep_right count kept lt (K.get c₄, m₄)
  obtain ⟨path₅, loaded₅⟩ := go_on K room (is := keep N g kept) (fun i hi => (q₅ i hi).plain.onward) sits₄ loaded₄ pc₄
    (fun a h => (Quiet.looks q₅ _ _ h).elim) fun a h => (Quiet.stores q₅ _ _ h).elim
  have pc₅ := run_pc (is := keep N g kept) (fun i hi => (q₅ i hi).plain.onward) (K.get c₄, m₄)
  rw [show (K.get c₄, m₄).1.pc = _ from pc₄, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₅
  have m₅ : (run (K.get c₄, m₄) (keep N g kept)).2 = m₄ := Quiet.mem q₅ _
  have plain₅ := run_plain (fun i hi => (q₅ i hi).plain) (K.get c₄, m₄)
  rw [m₅] at path₅ loaded₅
  generalize (run (K.get c₄, m₄) (keep N g kept)).1 = k₅ at *
  let c₅ := K.set c₄ k₅
  have e₅ : K.get c₅ = k₅ := K.get_set ..
  -- And get the registers back.
  have sp₅ : k₅.r rsp = (K.get c₄).r rsp := plain₅ rsp (.inl rfl)
  obtain ⟨m₆, sp₆, r₆, o₆, l₆, w₆⟩ := pops_right (saved N g).reverse (by simpa using nosp) (k₅, m₄) (K.get c).r (by rw [show (k₅, m₄).1.r rsp = _ from sp₅]; exact there₄)
    (by simp only [List.length_reverse]; omega)
  simp only [List.length_reverse, List.mem_reverse, ← hp] at sp₆ r₆ o₆ l₆
  obtain ⟨path₆, loaded₆⟩ := go_on K room (is := (saved N g).reverse.map .pop) (c := c₅) (m := m₄) (by simp [Onward]) sits₅ (by rw [e₅]; exact loaded₅)
    (by rw [e₅]; exact pc₅) (by
      rw [e₅]; intro a h
      have h := l₆ a h
      rw [show (k₅, m₄).1.r rsp = _ from sp₅, sp₄, row_depth (Nat.le_refl _) (by omega)] at h
      exact .inl (.inr ((stackIs a).2 (by omega)))) (by rw [e₅]; exact fun a h => (w₆ a h).elim)
  rw [e₅, K.set_set, m₆] at path₆
  rw [e₅, m₆] at loaded₆
  have pc₆ := run_pc (is := (saved N g).reverse.map .pop) (by simp [Onward]) (k₅, m₄)
  rw [show (k₅, m₄).1.pc = _ from pc₅, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₆
  generalize (run (k₅, m₄) ((saved N g).reverse.map .pop)).1 = k₆ at *
  have e₆ : K.get (K.set c₄ k₆) = k₆ := K.get_set ..
  let M' : Mem 64 := fun a => if T.stack s₀.1 n a then M a else m₄ a
  have off' (a : Word) (h : ¬ T.stack s₀.1 n a) : M' a = m₄ a := by simp only [M', h, ite_false]
  refine ⟨K.set c₄ k₆, m₄, M', path₁.trans (path₂.trans (path₃.trans (path₄.trans (path₅.trans path₆)))),
    ⟨by rw [e₆]; exact loaded₆, ?_, fun q hq => ?_, K.ready_set _ ready₄, ?_, ?_, fun a h => (off' a h).symm, fun a h => ?_⟩, fun a h => ?_, fun a v hv => ?_⟩
  · rw [e₆, pc₆]; congr 2
    simp only [before, assemble_append, List.length_append, Instr.bytes, Instr.four, List.length_cons, List.length_nil]; omega
  · rw [e₆]
    rcases hq with rfl | hq
    · refine sp₆.trans ?_
      rw [show (k₅, m₄).1.r rsp = _ from sp₅, sp₄, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact (BitVec.sub_zero _).trans hsp
    · have hsp : q ≠ rsp := by rintro rfl; revert hq; decide
      refine (o₆ q (noTheirs q hq) hsp).trans ((plain₅ q (.inr hq)).trans ((kept₄ q hq).trans ?_))
      rw [e₃]
      exact (r₃ q hsp).trans ((k₂ q (.inr hq)).trans ((r₁ q hsp).trans (b.kept q (.inr hq))))
  · rw [e₆]; intro i hi
    exact (r₆ _ (paramIn i (hN ▸ hi))).trans (b.has i hi)
  · rw [e₆, ← hN]; intro k hk
    by_cases h : k < g
    · exact (r₆ _ (workIn k h)).trans (hN ▸ b.got k h)
    · have lk : k < limits.room N := by omega
      refine (o₆ _ (workOut k lk (by omega)) (work_plain N count k lk).1).trans ?_
      by_cases e : k = g
      · subst e; exact (a₅ (by omega)).trans (rax₄ (by omega))
      · have h2 : 2 ≤ kept := by omega
        have : k = g + 1 := by omega
        subst this; exact (a₅' h2).trans (rdx₄ h2)
  · exact (mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))).trans ((mem₃ a fun h' =>
      h (.inr ((stackIs a).2 (by omega)))).trans ((mem₁ a fun h' => h (.inr h')).trans (b.rest a h)))
  · by_cases h' : T.stack s₀.1 n a
    · simp only [M', h', ite_true]
    · rw [off' a h', mem₄ a h fun h => h' (stackOk a h)]; exact mem₃' a h'
  · have has : (Passed.memory y').Has a := by rw [Piece.Has, hv]; nofun
    rw [off' a fun h => (free a h).1 (giveMine a (backPart a has))]
    exact holds.memory a v hv

theorem wordAt_is {m : Mem 64} {a w : Word} (h : ∀ b, row a 8 b → m b = w.extractLsb' (8 * (b - a).toNat) 8) : wordAt m a = w :=
  (wordAt_same fun b hb => (h b hb).trans (ite_eq_left (show (b - a).toNat < 8 from hb)).symm).trans (wordAt_putWord m a w)

/-- What a step does to memory, and to what the function got. -/
theorem step_right {gs : List (Got 64)} {g off : Nat} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (count : (Passed.words 64 x).length ≤ 6) {start : Option Nat → Nat} {fns : List Fn} (h : Step) (notCall : ∀ f args kept info, h ≠ .call f args kept info)
    (sits : Sits whole (assemble (stepCode start (Passed.words 64 x).length off g h)) off)
    (le : g ≤ limits.room (Passed.words 64 x).length) (ok : h.ok limits fns.length (Passed.words 64 x).length g = true) (gets : Gets T whole fns (Passed.words 64 x) gs g [h])
    (true_ : (h.act (Passed.words 64 x) gs g).Right M) (within : (h.act (Passed.words 64 x) gs g).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (h.after g) (off + (assemble (stepCode start (Passed.words 64 x).length off g h)).length) c' m' M' ∧
      (h.act (Passed.words 64 x) gs g).Does M M' := by
  cases h with
  | call f args kept info => exact (notCall f args kept info rfl).elim
  | load p =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qb, vb, rb, kb⟩ := code_right count p.base g (limits.room (Passed.words 64 x).length - g) (K.get c, m) le (Nat.le_refl _) (by omega) okb.1 b.has b.got
    have at_ := place_right ok.2 vb
    have rg := rank_work (Passed.words 64 x).length count g ok.1
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : m (p.eval (Passed.words 64 x) gs) = v := by
      rw [b.off_ _ fun h => (within.elim (free _ h).1 (free _ h).2)]
      exact (show M _ = _ from true_).trans (by rw [is]; rfl)
    have quiet (a : Word) : ¬ Stores (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.load p)) a := by
      rw [stepCode, stores_append]; rintro (h | h | h)
      · exact Quiet.stores qb _ _ h
      · exact h
      · exact h
    have regs (q : Reg) (hq : q ≠ work (Passed.words 64 x).length g) : (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.load p))).1.r q = (run (K.get c, m) (code (Passed.words 64 x).length p.base g)).1.r q := by
      rw [stepCode, run_append]; exact set_other _ _ hq
    refine Exists.elim (b.go room (is := stepCode start (Passed.words 64 x).length off g (.load p)) (g' := g + 1) (M' := M) ?_ sits ?_ (fun a h => (quiet a h).elim) ?_ ?_
      fun a h => (run_other (quiet a)).trans (b.off_ a h)) fun c' ⟨m', path, b', _⟩ => ⟨c', m', M, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact work_plain (Passed.words 64 x).length count g ok.1
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · have : a = _ + _ := ha
        rw [this, at_]; exact within
      · exact ha.elim
    · exact b.has.keep count (d := g) fun q hq => (regs q (by rintro rfl; omega)).trans (kb q hq)
    · intro k hk
      by_cases e : k = g
      · subst e
        rw [stepCode, run_append]
        refine (set_same ..).trans ?_
        rw [at_, Quiet.mem qb, show (K.get c, m).2 _ = v from seen, is]; rfl
      · have rk := rank_work (Passed.words 64 x).length count k (by omega)
        exact (regs _ fun e' => by rw [e', rg] at rk; omega).trans ((kb _ (by omega)).trans (b.got k (by omega)))
  | store p v =>
    simp only [Step.ok, Bool.and_eq_true] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qv, vv, rv, kv⟩ := code_right count v g (limits.room (Passed.words 64 x).length - g) (K.get c, m) le (Nat.le_refl _) (by omega) ok.1 b.has b.got
    have got' := b.got.keep count le (Nat.le_refl _) kv
    obtain ⟨qb, vb, rb, kb⟩ := code_right count p.base (g + 1) (limits.room (Passed.words 64 x).length - g - 1) (run (K.get c, m) (code (Passed.words 64 x).length v g)) le (by omega) (by omega) okb.1 (b.has.keep count kv) got'
    have at_ := place_right ok.2 vb
    have split : run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.store p v)) =
        run (run (run (K.get c, m) (code (Passed.words 64 x).length v g)) (code (Passed.words 64 x).length p.base (g + 1))) [.store (reg (Passed.words 64 x).length p.base (g + 1)) (rest p) (reg (Passed.words 64 x).length v g)] := by
      rw [stepCode, run_append, run_append]
    have same : ∀ q, rank (Passed.words 64 x).length q ≤ g → (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.store p v))).1.r q = (K.get c).r q := by
      intro q hq; rw [split]; exact (kb q (by omega)).trans (kv q hq)
    have mem : (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.store p v))).2 =
        fun a => if a = p.eval (Passed.words 64 x) gs then v.low (Passed.words 64 x) gs else m a := by
      rw [split]
      show (fun a => if a = _ + _ then BitVec.setWidth 8 _ else _) = _
      rw [at_, kb _ (by omega), vv, Num.low_eval, Quiet.mem qb, Quiet.mem qv]
    refine Exists.elim (b.go room (is := stepCode start (Passed.words 64 x).length off g (.store p v)) (g' := g)
      (M' := fun a => if a = p.eval (Passed.words 64 x) gs then v.low (Passed.words 64 x) gs else M a) ?_ sits ?_ ?_ ?_ ?_ fun a h => ?_)
      fun c' ⟨m', path, b', _⟩ => ⟨c', m', _, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; trivial
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim
    · intro a ha
      rcases (stores_append ..).1 ha with ha | ha
      · rcases (stores_append ..).1 ha with ha | ha
        · exact (Quiet.stores qv _ _ ha).elim
        · exact (Quiet.stores qb _ _ ha).elim
      · rcases ha with ha | ha
        · have : a = _ + _ := ha
          rw [run_append] at this
          rw [this, at_]; exact within
        · exact ha.elim
    · exact b.has.keep count same
    · exact b.got.keep count le (Nat.le_refl _) same
    · rw [mem]; dsimp only; rw [b.off_ a h]
  | loadWord p =>
    simp only [Step.ok, limits, Bool.and_eq_true, decide_eq_true_eq, true_and] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qb, vb, rb, kb⟩ := code_right count p.base g (limits.room (Passed.words 64 x).length - g) (K.get c, m) le (Nat.le_refl _) (by omega) okb.1 b.has b.got
    have at_ := place_right ok.2 vb
    have rg := rank_work (Passed.words 64 x).length count g ok.1
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : wordAt m (p.eval (Passed.words 64 x) gs) = v := by
      refine wordAt_is fun a ha => ?_
      rw [b.off_ _ fun h => ((within a ha).elim (free _ h).1 (free _ h).2)]
      exact (true_ a ha).trans (by rw [is]; rfl)
    have quiet (a : Word) : ¬ Stores (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.loadWord p)) a := by
      rw [stepCode, stores_append]; rintro (h | h | h)
      · exact Quiet.stores qb _ _ h
      · exact h
      · exact h
    have regs (q : Reg) (hq : q ≠ work (Passed.words 64 x).length g) : (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.loadWord p))).1.r q = (run (K.get c, m) (code (Passed.words 64 x).length p.base g)).1.r q := by
      rw [stepCode, run_append]; exact set_other _ _ hq
    refine Exists.elim (b.go room (is := stepCode start (Passed.words 64 x).length off g (.loadWord p)) (g' := g + 1) (M' := M) ?_ sits ?_ (fun a h => (quiet a h).elim) ?_ ?_
      fun a h => (run_other (quiet a)).trans (b.off_ a h)) fun c' ⟨m', path, b', _⟩ => ⟨c', m', M, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact work_plain (Passed.words 64 x).length count g ok.1
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · have ha : row (_ + _) 8 a := ha
        rw [at_] at ha; exact within a ha
      · exact ha.elim
    · exact b.has.keep count (d := g) fun q hq => (regs q (by rintro rfl; omega)).trans (kb q hq)
    · intro k hk
      by_cases e : k = g
      · subst e
        rw [stepCode, run_append]
        refine (set_same ..).trans ?_
        rw [at_, Quiet.mem qb, show wordAt (K.get c, m).2 _ = v from seen, is]; rfl
      · have rk := rank_work (Passed.words 64 x).length count k (by omega)
        exact (regs _ fun e' => by rw [e', rg] at rk; omega).trans ((kb _ (by omega)).trans (b.got k (by omega)))
  | storeWord p v =>
    simp only [Step.ok, limits, Bool.and_eq_true, true_and] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qv, vv, rv, kv⟩ := code_right count v g (limits.room (Passed.words 64 x).length - g) (K.get c, m) le (Nat.le_refl _) (by omega) ok.1 b.has b.got
    have got' := b.got.keep count le (Nat.le_refl _) kv
    obtain ⟨qb, vb, rb, kb⟩ := code_right count p.base (g + 1) (limits.room (Passed.words 64 x).length - g - 1) (run (K.get c, m) (code (Passed.words 64 x).length v g)) le (by omega) (by omega) okb.1 (b.has.keep count kv) got'
    have at_ := place_right ok.2 vb
    have split : run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.storeWord p v)) =
        run (run (run (K.get c, m) (code (Passed.words 64 x).length v g)) (code (Passed.words 64 x).length p.base (g + 1))) [.storeWord (reg (Passed.words 64 x).length p.base (g + 1)) (rest p) (reg (Passed.words 64 x).length v g)] := by
      rw [stepCode, run_append, run_append]
    have same : ∀ q, rank (Passed.words 64 x).length q ≤ g → (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.storeWord p v))).1.r q = (K.get c).r q := by
      intro q hq; rw [split]; exact (kb q (by omega)).trans (kv q hq)
    have mem : (run (K.get c, m) (stepCode start (Passed.words 64 x).length off g (.storeWord p v))).2 =
        putWord m (p.eval (Passed.words 64 x) gs) (v.eval (Passed.words 64 x) gs) := by
      rw [split]
      show putWord _ (_ + _) _ = _
      rw [at_, kb _ (by omega), vv, Quiet.mem qb, Quiet.mem qv]
    refine Exists.elim (b.go room (is := stepCode start (Passed.words 64 x).length off g (.storeWord p v)) (g' := g)
      (M' := putWord M (p.eval (Passed.words 64 x) gs) (v.eval (Passed.words 64 x) gs)) ?_ sits ?_ ?_ ?_ ?_ fun a h => ?_)
      fun c' ⟨m', path, b', _⟩ => ⟨c', m', _, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; trivial
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim
    · intro a ha
      rcases (stores_append ..).1 ha with ha | ha
      · rcases (stores_append ..).1 ha with ha | ha
        · exact (Quiet.stores qv _ _ ha).elim
        · exact (Quiet.stores qb _ _ ha).elim
      · rcases ha with ha | ha
        · have ha : row (_ + _) 8 a := ha
          rw [run_append, at_] at ha; exact within a ha
        · exact ha.elim
    · exact b.has.keep count same
    · exact b.got.keep count le (Nat.le_refl _) same
    · rw [mem]; simp only [putWord]; rw [b.off_ a h]

/-! ### Choosing -/

theorem short_right {k : Nat} (h : k < 2 ^ 31) : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The two numbers of a question. -/
def Cond.first : Cond → Num | .same a _ | .below a _ => a
def Cond.second : Cond → Num | .same _ b | .below _ b => b

/-- The code for a question compares the right numbers, and touches only its own registers. -/
theorem cond_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (q : Cond) (s : Core × Mem 64) (le : g ≤ limits.room xs.length)
    (ok : condOk xs.length g q = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ condCode xs.length g q, Quiet i) ∧
      (run s (condCode xs.length g q)).1.flags = .ofSub ((Cond.first q).eval xs gs) ((Cond.second q).eval xs gs) ∧
      ∀ r, rank xs.length r ≤ g → (run s (condCode xs.length g q)).1.r r = s.1.r r := by
  have code_ : condCode xs.length g q = code xs.length (Cond.first q) g ++ code xs.length (Cond.second q) (g + 1) ++
      [.cmp (reg xs.length (Cond.first q) g) (reg xs.length (Cond.second q) (g + 1))] := by cases q <;> rfl
  have ok : (Cond.first q).ok limits xs.length g (limits.room xs.length - g) = true ∧
      (Cond.second q).ok limits xs.length g (limits.room xs.length - g - 1) = true := by
    cases q <;> (simp only [condOk, Bool.and_eq_true] at ok; exact ok)
  generalize Cond.first q = a at *
  generalize Cond.second q = b at *
  obtain ⟨qa, va, ra, ka⟩ := code_right few a g (limits.room xs.length - g) s le (Nat.le_refl _) (by omega) ok.1 has got
  obtain ⟨qb, vb, rb, kb⟩ := code_right few b (g + 1) (limits.room xs.length - g - 1) (run s (code xs.length a g)) le (by omega) (by omega) ok.2
    (has.keep few ka) (got.keep few le (Nat.le_refl _) ka)
  rw [code_]
  refine ⟨fun i hi => ?_, ?_, fun r hr => ?_⟩
  · rcases List.mem_append.1 hi with hi | hi
    · exact (List.mem_append.1 hi).elim (qa i) (qb i)
    · cases List.mem_singleton.1 hi; trivial
  · rw [run_append, run_append]
    show Flags.ofSub _ _ = _
    rw [kb _ (by omega), va, vb]
  · rw [run_append, run_append]
    exact (kb r (by omega)).trans (ka r hr)

theorem skip_length (k : Nat) (q : Cond) : (skip k q).bytes.length = 6 := by cases q <;> rfl

theorem skip_yes {xs : List Word} {gs : List (Got 64)} {q : Cond} {c : Core} (m : Mem 64) (k : Nat)
    (fl : c.flags = .ofSub ((Cond.first q).eval xs gs) ((Cond.second q).eval xs gs)) (h : q.holds xs gs) :
    (c.exec m (skip k q)).1.pc = c.pc + BitVec.ofNat 64 6 := by
  cases q <;> simp only [Cond.holds] at h <;> simp only [skip, Core.exec, fl, Flags.ofSub, Cond.first, Cond.second, h, decide_true, ite_true] <;> rfl

theorem skip_no {xs : List Word} {gs : List (Got 64)} {q : Cond} {c : Core} (m : Mem 64) (k : Nat)
    (fl : c.flags = .ofSub ((Cond.first q).eval xs gs) ((Cond.second q).eval xs gs)) (h : ¬ q.holds xs gs) :
    (c.exec m (skip k q)).1.pc = c.pc + BitVec.ofNat 64 6 + (BitVec.ofNat 32 k).signExtend 64 := by
  cases q <;> simp only [Cond.holds] at h <;> simp only [skip, Core.exec, fl, Flags.ofSub, Cond.first, Cond.second, h, decide_false] <;> rfl

/-- Every way through the code ends with an instruction. -/
theorem tree_pos (start : Option Nat → Nat) (N : Nat) (t : Tree) (off g : Nat) : 0 < (assemble (treeCode start N off g t)).length := by
  induction t generalizing off g with
  | step s rest ih => rw [treeCode, assemble_append, List.length_append]; have := ih (off + (assemble (stepCode start N off g s)).length) (s.after g); omega
  | choose c yes no =>
    have : 0 < (skip (assemble (treeCode start N (off + (assemble (condCode N g c)).length + 6) g yes)).length c).bytes.length := by rw [skip_length]; decide
    simp only [treeCode, assemble_append, List.length_append]
    simp only [assemble, List.flatMap_cons, List.length_append] at this ⊢; omega
  | done => rw [treeCode, assemble_append, List.length_append]; simp [assemble, Instr.bytes]
  | again => rw [treeCode, assemble_append, List.length_append]; simp [assemble, Instr.bytes, Instr.four]

/-- **From one point of the function to another**, whichever way it goes. -/
theorem walk {gs : List (Got 64)} {start : Option Nat → Nat} {fns : List Fn} (even : K.even ((K.get s₀.1).r rsp)) (count : (Passed.words 64 x).length ≤ 6)
    (short : whole.length < 2 ^ 31) (small : n < 2 ^ 31)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ Passed.Lends x a)
    (itself : start none = 0) (there : ∀ f (h : f < fns.length), Sits whole fns[f].code (start (some f)))
    {g g' : Nat} {t e : Tree} {ss : List Step} (takes : Takes (Passed.words 64 x) gs g t ss g' e) {off : Nat} {c : T.chip.Core} {m M : Mem 64}
    (b : Between K x whole place n s₀ gs g off c m M) (le : g ≤ limits.room (Passed.words 64 x).length)
    (ok : treeOk fns.length (Passed.words 64 x).length g t = true)
    (gets : Gets T whole fns (Passed.words 64 x) gs g ss) (true_ : AllTrue M (acts (Passed.words 64 x) gs g ss))
    (within : ∀ a ∈ acts (Passed.words 64 x) gs g ss, a.Within (Passed.memory x) (Passed.lent x))
    (sits : Sits whole (assemble (treeCode start (Passed.words 64 x).length off g t)) off)
    (later : ∀ f < fns.length, off + (assemble (treeCode start (Passed.words 64 x).length off g t)).length ≤ start (some f))
    (enough : Enough (Passed.words 64 x).length gs n g ss) :
    ∃ c' m' M' off', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs g' off' c' m' M' ∧ After M (acts (Passed.words 64 x) gs g ss) M' ∧
      Sits whole (assemble (treeCode start (Passed.words 64 x).length off' g' e)) off' ∧ treeOk fns.length (Passed.words 64 x).length g' e = true ∧
      g' ≤ limits.room (Passed.words 64 x).length := by
  -- What happens at a question, for both answers.
  have ask {g off : Nat} {q : Cond} {yes no : Tree} {c : T.chip.Core} {m M : Mem 64} (b : Between K x whole place n s₀ gs g off c m M)
      (le : g ≤ limits.room (Passed.words 64 x).length) (ok : condOk (Passed.words 64 x).length g q = true)
      (sits : Sits whole (assemble (treeCode start (Passed.words 64 x).length off g (.choose q yes no))) off) (off' : Nat)
      (is : ((q.holds (Passed.words 64 x) gs) ∧ off' = off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) ∨
        (¬ (q.holds (Passed.words 64 x) gs) ∧ off' = off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6 +
          (assemble (treeCode start (Passed.words 64 x).length (off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) g yes)).length)) :
      ∃ c', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m) ∧ Between K x whole place n s₀ gs g off' c' m M := by
    simp only [treeCode, assemble_append] at sits
    have long := sits.long
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨sits₁, sits₂⟩ := sits.split
    generalize hk : (assemble (treeCode start (Passed.words 64 x).length (off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) g yes)).length = k at *
    have hk31 : k < 2 ^ 31 := by simp only [List.length_append, hk] at long; omega
    rw [show assemble [skip k q] = (skip k q).bytes from List.append_nil _] at sits₂
    obtain ⟨qc, fl, kc⟩ := cond_right count q (K.get c, m) le ok b.has b.got
    obtain ⟨c₁, m₁, path₁, b₁, e₁⟩ := b.go room (is := condCode (Passed.words 64 x).length g q) (g' := g) (M' := M) (fun i hi => (qc i hi).plain) sits₁
      (fun a h => (Quiet.looks qc _ _ h).elim) (fun a h => (Quiet.stores qc _ _ h).elim) (b.has.keep count kc) (b.got.keep count le (Nat.le_refl _) kc)
      (fun a h => by rw [Quiet.mem qc]; exact b.off_ a h)
    have mem₁ : m₁ = m := (congrArg Prod.snd e₁).trans (Quiet.mem qc _)
    subst mem₁
    obtain ⟨c₂, path₂, b₂, -⟩ := b₁.jump room (i := skip k q) (off' := off') sits₂
      (fun k m => by cases q <;> (refine ⟨rfl, ?_⟩; simp only [skip, Core.exec]; split <;> rfl)) (fun k a => by cases q <;> exact ⟨id, id⟩) (by
        have next : (K.get c₁).pc + BitVec.ofNat 64 6 = place + BitVec.ofNat 64 (off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) := by
          rw [b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have fl₁ : (K.get c₁).flags = _ := (congrArg (fun s : Core × Mem 64 => s.1.flags) e₁).trans fl
        rcases is with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · rw [skip_yes _ _ fl₁ h]; exact next
        · rw [skip_no _ _ fl₁ h, next, short_right hk31, BitVec.add_assoc, ← BitVec.ofNat_add])
    exact ⟨c₂, path₁.trans path₂, b₂⟩
  induction takes generalizing off c m M with
  | here => exact ⟨c, m, M, off, .here, b, rfl, sits, ok, le⟩
  | @step g h rest ss g' e _ ih =>
    rw [treeOk, Bool.and_eq_true] at ok
    simp only [treeCode, assemble_append, List.length_append] at sits later
    obtain ⟨sits₁, sits₂⟩ := sits.split
    have pos := tree_pos start (Passed.words 64 x).length rest (off + (assemble (stepCode start (Passed.words 64 x).length off g h)).length) (h.after g)
    have w := within _ (.head _)
    have first : ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ gs (h.after g) (off + (assemble (stepCode start (Passed.words 64 x).length off g h)).length) c' m' M' ∧
        (h.act (Passed.words 64 x) gs g).Does M M' ∧ h.after g ≤ limits.room (Passed.words 64 x).length ∧ Gets T whole fns (Passed.words 64 x) gs (h.after g) ss ∧
        Enough (Passed.words 64 x).length gs n (h.after g) ss := by
      cases h with
      | load p =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free count (fns := fns) (.load p) nofun sits₁ le ok.1 ⟨gets.1, trivial⟩ true_.1 w
        refine ⟨c', m', M', path, b', does, ?_, gets.2, enough⟩
        have := ok.1; simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
      | store p v =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free count (fns := fns) (.store p v) nofun sits₁ le ok.1 trivial true_.1 w
        exact ⟨c', m', M', path, b', does, le, gets, enough⟩
      | loadWord p =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free count (fns := fns) (.loadWord p) nofun sits₁ le ok.1 ⟨gets.1, trivial⟩ true_.1 w
        refine ⟨c', m', M', path, b', does, ?_, gets.2, enough⟩
        have := ok.1; simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
      | storeWord p v =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free count (fns := fns) (.storeWord p v) nofun sits₁ le ok.1 trivial true_.1 w
        exact ⟨c', m', M', path, b', does, le, gets, enough⟩
      | call f args kept info =>
        have o := ok.1
        simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at o
        obtain ⟨⟨⟨⟨⟨⟨-, lt0⟩, le2⟩, lt⟩, hf⟩, few⟩, oka⟩ := o
        cases f with
        | none =>
          obtain ⟨c', m', M', path, b', does⟩ := call_right b room free even count (theirCode := whole) (begin := 0) ⟨[], [], by simp, rfl⟩ short small itself sits₁
            (fun h => absurd rfl h) enough.1 lt0 le2 lt few oka gets.1 true_.1 w
          exact ⟨c', m', M', path, b', does, lt, gets.2, enough.2⟩
        | some f =>
          have hf : f < fns.length := by simpa using hf
          have get : fns[f]?.getD default = fns[f] := by rw [List.getElem?_eq_getElem hf]; rfl
          have ans := gets.1
          rw [codeOf, get] at ans
          obtain ⟨c', m', M', path, b', does⟩ := call_right b room free even count (there f hf) short small rfl sits₁
            (fun _ => by have := later f hf; omega) enough.1 lt0 le2 lt few oka ans true_.1 w
          exact ⟨c', m', M', path, b', does, lt, gets.2, enough.2⟩
    obtain ⟨c', m', M', path, b', does, le', gets', enough'⟩ := first
    obtain ⟨c'', m'', M'', off', path', b'', after, rest_⟩ := ih b' le' ok.2 gets' (true_.2 _ does) (fun a ha => within a (.tail _ ha)) sits₂
      (fun f hf => by have := later f hf; omega) enough'
    exact ⟨c'', m'', M'', off', path.trans path', b'', ⟨M', does, after⟩, rest_⟩
  | @yes g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b le ok.1.1 sits _ (.inl ⟨h, rfl⟩)
    simp only [treeCode, assemble_append, List.length_append] at sits later
    obtain ⟨sits, -⟩ := sits.split
    obtain ⟨-, sits⟩ := sits.split
    have six : (assemble [skip (assemble (treeCode start (Passed.words 64 x).length (off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) g yes)).length q]).length = 6 := by
      simpa [assemble] using skip_length _ q
    rw [List.length_append, six, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', path', rest_⟩ := ih b' le ok.1.2 gets true_ within sits (fun f hf => by have := later f hf; rw [six] at this; omega) enough
    exact ⟨c'', m'', M'', off', path.trans path', rest_⟩
  | @no g q yes no ss g' e h _ ih =>
    rw [treeOk, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨c', path, b'⟩ := ask b le ok.1.1 sits _ (.inr ⟨h, rfl⟩)
    simp only [treeCode, assemble_append, List.length_append] at sits later
    obtain ⟨-, sits⟩ := sits.split
    have six : (assemble [skip (assemble (treeCode start (Passed.words 64 x).length (off + (assemble (condCode (Passed.words 64 x).length g q)).length + 6) g yes)).length q]).length = 6 := by
      simpa [assemble] using skip_length _ q
    rw [List.length_append, List.length_append, six, ← Nat.add_assoc, ← Nat.add_assoc] at sits
    obtain ⟨c'', m'', M'', off', path', rest_⟩ := ih b' le ok.2 gets true_ within sits (fun f hf => by have := later f hf; rw [six] at this; omega) enough
    exact ⟨c'', m'', M'', off', path.trans path', rest_⟩

/-! ### Starting all over -/

theorem moves_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {had : Nat} (todo : List (Num × Nat)) (g : Nat) (s : Core × Mem 64)
    (le : had ≤ g) (ok : movesOk xs.length had g todo = true) (once : (todo.map (·.2)).Nodup) (inside : ∀ v ∈ todo, v.2 < xs.length)
    (has : Has xs s.1) (got : HasGot xs.length gs had s.1) (le' : had ≤ limits.room xs.length) :
    (∀ i ∈ moves xs.length g todo, Quiet i) ∧ (∀ v ∈ todo, (run s (moves xs.length g todo)).1.r (param v.2) = v.1.eval xs gs) ∧
      ∀ q, rank xs.length q ≤ g → (∀ v ∈ todo, q ≠ param v.2) → (run s (moves xs.length g todo)).1.r q = s.1.r q := by
  induction todo generalizing g s with
  | nil => exact ⟨nofun, nofun, fun _ _ _ => rfl⟩
  | cons v todo ih =>
    obtain ⟨a, i⟩ := v
    simp only [movesOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [List.map_cons, List.nodup_cons] at once
    obtain ⟨⟨lt, oka⟩, okm⟩ := ok
    have lt : g < limits.room xs.length := lt
    have hi : i < xs.length := inside _ (.head _)
    have rg := rank_work _ few g lt
    obtain ⟨qa, va, -, ka⟩ := code_right few a g (limits.room xs.length - g) s le' le (by omega) oka has got
    obtain ⟨c1, c2⟩ := copy_right (work xs.length g) (reg xs.length a g) (run s (code xs.length a g))
    let s₂ := run (run s (code xs.length a g)) (copy (work xs.length g) (reg xs.length a g))
    have k₂ (q : Reg) (hq : rank xs.length q ≤ g) : s₂.1.r q = s.1.r q := (c2 q (rank_ne few lt hq)).trans (ka q hq)
    obtain ⟨qm, vm, km⟩ := ih (g + 1) s₂ (by omega) okm once.2 (fun v hv => inside v (.tail _ hv)) (has.keep few k₂) (got.keep few le' le k₂)
    have code_ : moves xs.length g ((a, i) :: todo) = code xs.length a g ++ copy (work xs.length g) (reg xs.length a g) ++ moves xs.length (g + 1) todo ++
      [.mov (param i) (work xs.length g)] := rfl
    have all : run s (moves xs.length g ((a, i) :: todo)) = run (run s₂ (moves xs.length (g + 1) todo)) [.mov (param i) (work xs.length g)] := by
      rw [code_, run_append, run_append, run_append]
    have ne (j : Nat) (hj : j < xs.length) : work xs.length g ≠ param j := by
      intro e; rw [e, rank_param _ few j hj] at rg; omega
    refine ⟨fun k hk => ?_, fun v hv => ?_, fun q hq no => ?_⟩
    · rw [code_] at hk
      simp only [List.mem_append] at hk
      rcases hk with ((hk | hk) | hk) | hk
      · exact qa k hk
      · exact copy_quiet (work_plain _ few g lt) k hk
      · exact qm k hk
      · cases List.mem_singleton.1 hk; exact param_plain i
    · rw [all]
      rcases List.mem_cons.1 hv with rfl | hv
      · refine (set_same ..).trans ((km _ (by omega) fun v hv => ne _ (inside v (.tail _ hv))).trans (c1.trans va))
      · refine (set_other _ _ (param_ne _ (by have := inside v (.tail _ hv); omega) _ (by omega) fun e => ?_)).trans (vm v hv)
        exact once.1 (List.mem_map.2 ⟨v, hv, e⟩)
    · rw [all]
      exact (set_other _ _ (no _ (.head _))).trans ((km q (by omega) fun v hv => no v (.tail _ hv)).trans (k₂ q hq))

theorem mem_changed {args : List Num} {v : Num × Nat} (h : v ∈ changed args) : args[v.2]? = some v.1 ∧ v.1 ≠ .arg v.2 := by
  simp only [changed, List.mem_filter, decide_eq_true_eq] at h
  exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.1 h.1, h.2⟩

theorem changed_once (args : List Num) : ((changed args).map (·.2)).Nodup := by
  refine List.Nodup.sublist (List.filter_sublist.map _) (l₂ := args.zipIdx.map (·.2)) ?_
  rw [List.zipIdx_map_snd]; exact List.nodup_range'

/-- After that, every number of the argument is what it should be for the next time around. -/
theorem again_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (le : g ≤ limits.room xs.length)
    (all : args.length = xs.length) (ok : movesOk xs.length g g (changed args) = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ moves xs.length g (changed args), Quiet i) ∧
      ∀ i (h : i < args.length), (run s (moves xs.length g (changed args))).1.r (param i) = args[i].eval xs gs := by
  have inside : ∀ v ∈ changed args, v.2 < xs.length := fun v hv => all ▸ (List.getElem?_eq_some_iff.1 (mem_changed hv).1).1
  obtain ⟨q, v, k⟩ := moves_right few (changed args) g s (Nat.le_refl _) ok (changed_once args) inside has got le
  refine ⟨q, fun i hi => ?_⟩
  by_cases same : args[i] = .arg i
  · refine (k _ (by rw [rank_param _ few i (by omega)]; omega) fun v hv e => ?_).trans ((has i (by omega)).trans ?_)
    · have ⟨at_, ne⟩ := mem_changed hv
      have : i = v.2 := Classical.byContradiction fun h => param_ne i (by omega) v.2 (by have := inside v hv; omega) h e
      subst this
      rw [List.getElem?_eq_getElem hi] at at_
      exact ne ((Option.some.inj at_).symm.trans same)
    · rw [same]; simp [Num.eval, show i < xs.length by omega]
  · refine v (args[i], i) ?_
    simp only [changed, List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_zipIdx_iff_getElem?.2 (by simp), same⟩

/-! ### Answering -/

/-- The register of the answer's number `i`. -/
def result : Nat → Reg
  | 0 => rax
  | _ => rdx

theorem both_there (s : Core × Mem 64) : (run s [.mov rax rdi, .mov rdx rsi]).1.r rax = s.1.r rdi ∧ (run s [.mov rax rdi, .mov rdx rsi]).1.r rdx = s.1.r rsi := by
  constructor <;> simp [run, Core.exec, Core.set]

theorem answer_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (answer : List Num) (s : Core × Mem 64) (le : g ≤ limits.room xs.length)
    (ok : answerOk xs.length g answer = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    let t := run s (answerCode xs.length g answer)
    (∀ i ∈ answerCode xs.length g answer, Quiet i) ∧ answer.length ≤ 2 ∧ ∀ i (h : i < answer.length), t.1.r (result i) = answer[i].eval xs gs := by
  have one {a : Num} (oka : a.ok limits xs.length g (limits.room xs.length - g) = true) :
      (∀ i ∈ code xs.length a g ++ copy rax (reg xs.length a g), Quiet i) ∧ (run s (code xs.length a g ++ copy rax (reg xs.length a g))).1.r rax = a.eval xs gs ∧
        (run s (code xs.length a g ++ copy rax (reg xs.length a g))).1.r rsi = s.1.r rsi := by
    obtain ⟨q, v, -, k⟩ := code_right few a g (limits.room xs.length - g) s le (Nat.le_refl _) (by omega) oka has got
    obtain ⟨c1, c2⟩ := copy_right rax (reg xs.length a g) (run s (code xs.length a g))
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (q i) (copy_quiet (by decide) i), ?_, ?_⟩
    · rw [run_append]; exact c1.trans v
    · rw [run_append]; exact (c2 rsi (by decide)).trans (k rsi (by rw [(rank_first _ few).2]; omega))
  match answer, ok with
  | [a], ok =>
    obtain ⟨q, v, -⟩ := one ok
    refine ⟨q, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact v
  | [a, b], ok =>
    by_cases hb : b = .arg 1
    · subst hb
      simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨q, v, k⟩ := one ok.1
      refine ⟨fun i hi => ?_, by simp, fun i hi => ?_⟩
      · rcases List.mem_append.1 hi with hi | hi
        · exact q i hi
        · cases List.mem_singleton.1 hi; exact ⟨by decide, by decide⟩
      · rw [answerCode, run_append]
        match i, hi with
        | 0, _ => exact (set_other _ _ (by decide)).trans v
        | 1, _ => exact (set_same ..).trans (k.trans ((has 1 ok.2).trans (by simp [Num.eval, ok.2])))
    · by_cases hl : ∃ v, b = .lit v
      · obtain ⟨v, rfl⟩ := hl
        simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨q, w, -⟩ := one ok.1
        refine ⟨fun i hi => ?_, by simp, fun i hi => ?_⟩
        · rcases List.mem_append.1 hi with hi | hi
          · exact q i hi
          · cases List.mem_singleton.1 hi; exact ⟨by decide, by decide⟩
        · rw [answerCode, run_append]
          match i, hi with
          | 0, _ => exact (set_other _ _ (by decide)).trans w
          | 1, _ => exact (set_same ..).trans (by have := ok.2; apply BitVec.eq_of_toNat_eq; simp [Num.eval, limits] at *; omega)
      have code_ : answerCode xs.length g [a, b] = argCode xs.length g [a, b] ++ [.mov rax rdi, .mov rdx rsi] := by
        unfold answerCode; split <;> first | rfl | (rename_i h; simp at h; done) | (rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim) | skip
        all_goals simp_all
      have ok : g < limits.room xs.length ∧ a.ok limits xs.length g (limits.room xs.length - g - 1) = true ∧
          b.ok limits xs.length g (limits.room xs.length - g - 1) = true := by
        unfold answerOk at ok
        split at ok
        · rename_i h; simp at h
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hl ⟨_, h.2⟩).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ⟨ok.1.1, ok.1.2, ok.2⟩
        · cases ok
      obtain ⟨q, va, vb⟩ := two_right few a b s ok.1 ok.2.1 ok.2.2 has got
      refine ⟨fun i hi => ?_, by simp, fun i hi => ?_⟩
      · rw [code_] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact q i hi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> exact ⟨by decide, by decide⟩
      · rw [code_, run_append]
        match i, hi with
        | 0, _ => exact (both_there _).1.trans va
        | 1, _ => exact (both_there _).2.trans vb
  | [], ok => simp [answerOk] at ok
  | _ :: _ :: _ :: _, ok => simp [answerOk] at ok

/-! ### The whole function -/

/-- Where the code of each function is. -/
theorem fns_sit (fns : List Fn) (before : List Byte) (f : Nat) (h : f < fns.length) :
    Sits (before ++ fns.flatMap Fn.code) fns[f].code (before.length + ((fns.take f).flatMap Fn.code).length) := by
  refine ⟨before ++ (fns.take f).flatMap Fn.code, (fns.drop (f + 1)).flatMap Fn.code, ?_, by simp⟩
  have : fns = fns.take f ++ fns[f] :: fns.drop (f + 1) := by simp
  have := congrArg (List.flatMap Fn.code) this
  rw [List.flatMap_append, List.flatMap_cons] at this
  rw [this, List.append_assoc]

/-- What the command in `Compile.lean` has to know about one way through a function, and all that it has to know: which steps that takes, what they do with
memory, what the function got on the way, and that the stack is enough. -/
structure Way (T : Target 64) (p : Whole) {α : Type} [Passed α] (x : α) (gs : List (Got 64)) (n : Nat) (ws : List (Act 64)) (g : Nat) (e : Tree) : Prop where
  steps : ∃ ss, Takes (Passed.words 64 x) gs 0 p.tree ss g e ∧ acts (Passed.words 64 x) gs 0 ss = ws ∧ Gets T (bytes p) p.fns (Passed.words 64 x) gs 0 ss ∧
    Enough p.count gs n 0 ss
  count : (Passed.words 64 x).length = p.count
  ok : p.ok = true
  fits : fits p = true
  small : n < 2 ^ 31

theorem Way.of {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} (ss : List Step) {g : Nat} {e : Tree} (takes : Takes (Passed.words 64 x) gs 0 p.tree ss g e)
    (acted : acts (Passed.words 64 x) gs 0 ss = ws) (gets : Gets T (bytes p) p.fns (Passed.words 64 x) gs 0 ss) (enough : Enough p.count gs n 0 ss)
    (count : (Passed.words 64 x).length = p.count) (ready : p.ok = true ∧ X86.fits p = true) (small : n < 2 ^ 31) : Way T p x gs n ws g e :=
  ⟨⟨ss, takes, acted, gets, enough⟩, count, ready.1, ready.2, small⟩

theorem Way.rooms {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (_ : Way T p x gs n ws g e) {place back : Word} {s : T.chip.S}
    (call : Enters T (bytes p) place back x s n) : Room (bytes p) place (Mine x n s) (Loan x (bytes p) place s) :=
  ⟨fun _ h => .inl h, fun a h => h.elim (fun h => (call.apart a h).1) fun h => (call.room a h).1⟩

/-- From the call to the last thing that the function does. -/
theorem Way.arrive (K : Speaks T) {p : Whole} {x : α} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {e : Tree} (w : Way T p x gs n ws g e)
    {place back : Word} {s : T.chip.S} (call : Enters T (bytes p) place back x s n) (true_ : AllTrue s.2 ws)
    (within : ∀ a ∈ ws, a.Within (Passed.memory x) (Passed.lent x)) :
    ∃ c m M off, Path T (row place (bytes p).length) (Mine x n s) (Loan x (bytes p) place s) s (c, m) ∧ Between K x (bytes p) place n s gs g off c m M ∧
      After s.2 ws M ∧ Sits (bytes p) (assemble (treeCode (start p) (Passed.words 64 x).length off g e)) off ∧
      treeOk p.fns.length (Passed.words 64 x).length g e = true ∧ g ≤ limits.room (Passed.words 64 x).length := by
  obtain ⟨⟨ss, takes, rfl, gets, enough⟩, count, ok, fit, small⟩ := w
  rw [← count] at enough
  simp only [Whole.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [X86.fits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨same, short⟩ := fit
  obtain ⟨⟨fresh, comeBack⟩, even, ready⟩ := K.called.1 call.called
  have room : Room (bytes p) place (Mine x n s) (Loan x (bytes p) place s) :=
    ⟨fun _ h => .inl h, fun a h => h.elim (fun h => (call.apart a h).1) fun h => (call.room a h).1⟩
  have has : Has (Passed.words 64 x) (K.get s.1) := fun i hi => by
    have e := call.argument.words i hi
    rw [K.argument] at e
    match i, (show i < 6 by omega) with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact Option.some.inj e
  have b₀ : Between K x (bytes p) place n s gs 0 0 s.1 s.2 s.2 :=
    ⟨⟨call.loaded, fresh⟩, by rw [← K.pc, call.begins]; exact (BitVec.add_zero _).symm, fun _ _ => rfl, ready, has, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have code_ : assemble (treeCode (start p) (Passed.words 64 x).length 0 0 p.tree) = assemble (own p (start p)) := by rw [count]; rfl
  exact walk (start := start p) (fns := p.fns) even (by omega) short small room (fun a h => ⟨(call.room a h).2.2.2, (call.room a h).2.1⟩) rfl
    (fun f hf => by have := fns_sit p.fns (assemble (own p (start p))) f hf; rw [same] at this; exact this)
    takes b₀ (Nat.zero_le _) (by rw [count]; exact ok.2) gets true_ within (by rw [code_]; exact ⟨[], p.fns.flatMap Fn.code, rfl, rfl⟩)
    (fun f _ => by rw [code_, same]; simp only [start]; omega) enough

/-- **The compiler is right, on x86-64**, for each way through a function that ends with an answer. Take an account of permissions that has what the function does with
memory on that way, and a line in it for the memory of `y`. If the numbers at the end are those of `y`, then the code gives back `y`, and it's Safe. -/
theorem Way.done (K : Speaks T) {p : Whole} {β : Type} [Passed β] {x : α} {y : β} {gs : List (Got 64)} {n : Nat} {ws : List (Act 64)} {g : Nat} {answer : List Num}
    (w : Way T p x gs n ws g (.done answer)) (gives : answer.map (·.eval (Passed.words 64 x) gs) = Passed.words 64 y)
    {held : List (Option (Erased (Piece 64)))} (account : Account (Passed.memory x) (Passed.lent x) ws held)
    (i : Nat) {last : Erased (Piece 64)} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : (Passed.lent y : List (Piece 64)) = []) : Works T (bytes p) x y n False := by
  refine works_if x y n False account i hi memory over fun place back s call _ true_ within => ?_
  have room := w.rooms call
  obtain ⟨c₁, m₁, M, off, path₁, b₁, after, sits, ok, le⟩ := w.arrive K call true_ within
  have few : (Passed.words 64 x).length ≤ 6 := by
    have := w.ok; simp only [Whole.ok, Bool.and_eq_true, decide_eq_true_eq] at this; rw [w.count]; exact this.1
  obtain ⟨⟨-, comeBack⟩, -, -⟩ := K.called.1 call.called
  rw [treeCode, assemble_append] at sits
  obtain ⟨sits₂, sits₃⟩ := sits.split
  obtain ⟨qa, two, va⟩ := answer_right few answer (K.get c₁, m₁) le ok b₁.has b₁.got
  obtain ⟨path₂, loaded₂⟩ := go_on K room (is := answerCode (Passed.words 64 x).length g answer) (fun i hi => (qa i hi).plain.onward) sits₂ b₁.loaded b₁.pc
    (fun a h => (Quiet.looks qa _ _ h).elim) fun a h => (Quiet.stores qa _ _ h).elim
  have pc₂ := run_pc (is := answerCode (Passed.words 64 x).length g answer) (fun i hi => (qa i hi).plain.onward) (K.get c₁, m₁)
  rw [show (K.get c₁, m₁).1.pc = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have k₂ := run_plain (is := answerCode (Passed.words 64 x).length g answer) (fun i hi => (qa i hi).plain) (K.get c₁, m₁)
  have m₂ : (run (K.get c₁, m₁) (answerCode (Passed.words 64 x).length g answer)).2 = m₁ := Quiet.mem qa _
  rw [m₂] at path₂ loaded₂
  have va : ∀ i (h : i < answer.length), (run (K.get c₁, m₁) (answerCode (Passed.words 64 x).length g answer)).1.r (result i) = _ := va
  generalize (run (K.get c₁, m₁) (answerCode (Passed.words 64 x).length g answer)).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sp : k.r rsp = (K.get s.1).r rsp := (k₂ rsp (.inl rfl)).trans (b₁.kept rsp (.inl rfl))
  obtain ⟨path₃, -⟩ := one_of K room (c := c₂) (m := m₁) (i := .ret) sits₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (fun a h => .inr (.inr (.inr (by
      have h : row ((K.get c₂).r rsp) 8 a := h
      rw [K.slip, ← sp]; rwa [e₂] at h)))) fun a h => h.elim
  rw [e₂, K.set_set] at path₃
  let k₃ := (k.exec m₁ .ret).1
  have e₃ : K.get (K.set c₁ k₃) = k₃ := K.get_set ..
  have r₃ (q : Reg) (h : q ≠ rsp) : k₃.r q = k.r q := set_other _ _ h
  have slip (a : Word) (h : row ((K.get s.1).r rsp) 8 a) : ¬ Mine x n s a := by
    rw [← K.slip] at h
    exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
  refine ⟨(K.set c₁ k₃, m₁), M, path₁.trans (path₂.trans path₃), ?_, fun i hi => ?_, after, b₁.off_, K.kept.2 ⟨⟨?_, fun q hq => ?_⟩, K.ready_set _ b₁.ready⟩⟩
  · show T.pc (K.set c₁ k₃) = back
    rw [K.pc, e₃, ← comeBack]
    refine (congrArg (wordAt m₁) sp).trans (wordAt_same fun a h => b₁.rest a (slip a h))
  · have hi' : i < answer.length := by rw [← gives, List.length_map] at hi; exact hi
    have val : (Passed.words 64 y)[i] = answer[i].eval (Passed.words 64 x) gs := by simp only [← gives, List.getElem_map]
    have at_ : T.answer[i]?.map (· (K.set c₁ k₃)) = some (k₃.r (result i)) := by
      rw [K.answer]
      match i, (show i < 2 by omega) with
      | 0, _ => show some ((K.get (K.set c₁ k₃)).r rax) = some (k₃.r rax); rw [e₃]
      | 1, _ => show some ((K.get (K.set c₁ k₃)).r rdx) = some (k₃.r rdx); rw [e₃]
    rw [val, ← va i hi', ← r₃ _ (by unfold result; split <;> decide)]; exact at_
  · rw [e₃]; exact (set_same k rsp _).trans (congrArg (· + 8) sp)
  · rw [e₃]; exact (r₃ q (by rintro rfl; revert hq; decide)).trans ((k₂ q (.inr hq)).trans (b₁.kept q (.inr hq)))

/-- **And for each way that ends by starting all over**, with `x'` in place of `x`. If the code gives back `y` for `x'`, then it does for `x`. No stack is used up on the
way, so it doesn't matter how often that happens. -/
theorem Way.again (K : Speaks T) {p : Whole} {β γ : Type} [Passed β] [Passed γ] {x : α} {x' : γ} {y : β} {gs : List (Got 64)} {n n' : Nat} {ws : List (Act 64)} {g : Nat}
    {args : List Num} (w : Way T p x gs n ws g (.again args)) (gives : args.map (·.eval (Passed.words 64 x) gs) = Passed.words 64 x')
    {held : List (Option (Erased (Piece 64)))} (account : Account (Passed.memory x) (Passed.lent x) ws held)
    (i : Nat) {last : Erased (Piece 64)} (hi : held[i]? = some (some last)) (memory : Passed.memory x' = last.out)
    (loans : ∀ l ∈ (Passed.lent x' : List (Piece 64)), l ∈ (Passed.lent x : List (Piece 64))) (less : n' ≤ n) (next : Works T (bytes p) x' y n' False) : Works T (bytes p) x y n False := by
  have r := account.right
  have mine (a : Word) (h : (Passed.memory x').Has a) : (Passed.memory x).Has a := r.part i last hi a (memory ▸ h)
  have lends (a : Word) : Passed.Lends x' a → Passed.Lends x a := fun ⟨l, hl, ha⟩ => ⟨l, loans l hl, ha⟩
  refine ⟨fun place back s call _ => ?_, fun a h => mine a (next.yours a h), next.over⟩
  have loan : ∀ a : Word, (Passed.memory x).Has a → ¬ Among (Passed.lent x) a := fun a ha => (call.apart a ha).2.1
  have room := w.rooms call
  obtain ⟨c₁, m₁, M, off, path₁, b₁, after, sits, ok, le⟩ := w.arrive K call (r.gets loan _ call.argument.memory call.argument.lent) (r.within loan)
  have few : (Passed.words 64 x).length ≤ 6 := by
    have := w.ok; simp only [Whole.ok, Bool.and_eq_true, decide_eq_true_eq] at this; rw [w.count]; exact this.1
  have short : (bytes p).length < 2 ^ 31 := by have := w.fits; simp only [X86.fits, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  have small := w.small
  obtain ⟨⟨-, comeBack⟩, even, ready⟩ := K.called.1 call.called
  simp only [treeOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [treeCode, assemble_append] at sits
  have long := sits.long
  obtain ⟨sits₂, sits₃⟩ := sits.split
  obtain ⟨qa, va⟩ := again_right few args (K.get c₁, m₁) le ok.1 ok.2 b₁.has b₁.got
  generalize hj : assemble (moves (Passed.words 64 x).length g (changed args)) = code_ at *
  obtain ⟨path₂, loaded₂⟩ := go_on K room (is := moves (Passed.words 64 x).length g (changed args)) (fun i hi => (qa i hi).plain.onward) (hj ▸ sits₂) b₁.loaded b₁.pc
    (fun a h => (Quiet.looks qa _ _ h).elim) fun a h => (Quiet.stores qa _ _ h).elim
  have pc₂ := run_pc (is := moves (Passed.words 64 x).length g (changed args)) (fun i hi => (qa i hi).plain.onward) (K.get c₁, m₁)
  rw [show (K.get c₁, m₁).1.pc = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hj] at pc₂
  have k₂ := run_plain (is := moves (Passed.words 64 x).length g (changed args)) (fun i hi => (qa i hi).plain) (K.get c₁, m₁)
  have m₂ : (run (K.get c₁, m₁) (moves (Passed.words 64 x).length g (changed args))).2 = m₁ := Quiet.mem qa _
  rw [m₂] at path₂ loaded₂
  generalize (run (K.get c₁, m₁) (moves (Passed.words 64 x).length g (changed args))).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  let i₃ : Instr := .jmp (far 0 (off + code_.length + 5))
  obtain ⟨path₃, loaded₃⟩ := one_of K room (c := c₂) (m := m₁) (i := i₃) (by simpa [assemble] using sits₃) (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (fun a h => h.elim) fun a h => h.elim
  rw [e₂, K.set_set] at path₃
  rw [e₂] at loaded₃
  let k₃ := (k.exec m₁ i₃).1
  let c₃ := K.set c₁ k₃
  have e₃ : K.get c₃ = k₃ := K.get_set ..
  have r₃ : k₃.r = k.r := rfl
  have sp : k₃.r rsp = (K.get s.1).r rsp := (k₂ rsp (.inl rfl)).trans (b₁.kept rsp (.inl rfl))
  have pc₃ : k₃.pc = place := by
    show k.pc + BitVec.ofNat 64 5 + (far 0 (off + code_.length + 5)).signExtend 64 = place
    simp only [List.length_append, assemble, List.flatMap_cons, List.flatMap_nil, Instr.bytes, Instr.four, List.length_cons, List.length_nil] at long
    rw [pc₂, BitVec.add_assoc place, ← BitVec.ofNat_add, far_right place (by omega) (by omega)]; exact BitVec.add_zero _
  have stack_ (a : Word) : T.stack c₃ n' a → T.stack s.1 n a := by
    rw [K.stack, K.stack, e₃, sp, row_depth (Nat.le_refl _) (by omega), row_depth (Nat.le_refl _) (by omega)]; omega
  have slip_ (a : Word) : T.slip c₃ a ↔ T.slip s.1 a := by rw [K.slip, K.slip, e₃, sp]
  have count : (Passed.words 64 x').length = args.length := by rw [← gives, List.length_map]
  -- It's as if somebody called the code with `x'`.
  have call' : Enters T (bytes p) place back x' (c₃, m₁) n' := by
    refine ⟨loaded₃.bytes, by rw [K.pc, e₃]; exact pc₃, ⟨fun i hi => ?_, fun a v hv => ?_, fun l hl a v hv => ?_⟩, K.called.2 ⟨⟨fun a ha => ?_, ?_⟩, ?_, ?_⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
    · have hi' : i < args.length := count ▸ hi
      have val : (Passed.words 64 x')[i] = args[i].eval (Passed.words 64 x) gs := by simp only [← gives, List.getElem_map]
      have at_ : T.argument[i]?.map (· c₃) = some (k₃.r (param i)) := by
        rw [K.argument, ← e₃]
        match i, (show i < 6 by omega) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      rw [val, ← va i hi']; exact at_
    · have h := mine a (by rw [Piece.Has, hv]; nofun)
      exact (b₁.off_ a fun h' => (call.room a h').2.2.2 h).trans (r.true_ _ M call.argument.memory after i last hi a v (memory ▸ hv))
    · have h : Passed.Lends x a := ⟨l, loans l hl, by rw [Piece.Has, hv]; nofun⟩
      exact (b₁.off_ a fun h' => (call.room a h').2.1 h).trans (r.lent_still loan call.argument.lent after l (loans l hl) a v hv)
    · rw [e₃]; exact loaded₃.fresh a ha
    · rw [e₃, sp, ← comeBack]
      refine wordAt_same fun a h => b₁.rest a ?_
      rw [← K.slip] at h
      exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
    · rw [e₃, sp]; exact even
    · exact K.ready_set _ b₁.ready
    · exact (call.apart a (mine a ha)).1
    · exact fun h => (call.apart a (mine a ha)).2.1 (lends a h)
    · exact fun h => (call.apart a (mine a ha)).2.2 ((slip_ a).1 h)
    · exact (call.room a (stack_ a ha)).1
    · exact fun h => (call.room a (stack_ a ha)).2.1 (lends a h)
    · exact fun h => (call.room a (stack_ a ha)).2.2.1 ((slip_ a).1 h)
    · exact fun h => (call.room a (stack_ a ha)).2.2.2 (mine a h)
  obtain ⟨t, path₄, home, holds, rest, kept⟩ := next.runs place back _ call' nofun
  refine ⟨t, path₁.trans (path₂.trans (path₃.trans (path₄.mono (fun _ h => h) (fun a h => h.imp (mine a) (stack_ a)) fun a h => .inr ?_))), home, holds,
    fun a h h' => (rest a (fun h'' => h (mine a h'')) fun h'' => h' (stack_ a h'')).trans (b₁.rest a fun h'' => h''.elim h h'), ?_⟩
  · exact h.imp id (Or.imp (lends a) (slip_ a).1)
  · obtain ⟨⟨sp₄, kept₄⟩, ready₄⟩ := K.kept.1 kept
    rw [e₃] at sp₄ kept₄
    refine K.kept.2 ⟨⟨by rw [sp₄, sp], fun q hq => (kept₄ q hq).trans ?_⟩, ready₄⟩
    exact (congrFun r₃ q).trans ((k₂ q (.inr hq)).trans (b₁.kept q (.inr hq)))
end LeanLean.X86
