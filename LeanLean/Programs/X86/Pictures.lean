import LeanLean.Runtime.Alloc.Steps
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.X86.Start

/-! # Layer 6: a program that shows one picture after the other

This makes a whole program out of three compiled functions: one that makes the first thing, one that says what it looks like, and one that makes the next thing out of it. The program prints the picture, waits a bit,
goes on to the next one, and does that as often as it should. The proof says that it does what `Plays` says. Nobody has to read this file to know what a program promises. That's in `Machine/X86/Program.lean`.

A few instructions of our own go in front, as in `Start.lean`. They set up the stack and a pool for all the values, and go around and around. They're the only ones in the program that didn't come out of `compile_def`. -/

namespace LeanLean.X86
open Linux Compile

/-! ## Getting somewhere, or giving up

After most of the steps there are two ways to go on: all went well, or Linux said no and the program quit. -/

variable {code mine lent : Word → Prop}

/-- **English:** from `s`, the program shows `ms` and gets to a state where `Q` is true. Or Linux says no on the way. Then the program shows the beginning of `ms`, and it quits with 1. -/
def Leads (code mine lent : Word → Prop) (s : process.S) (ms : List Mark) (Q : process.S → Prop) : Prop :=
  (∃ es t, Trail code mine lent s es t ∧ seen es = ms ∧ .refused ∉ es ∧ Q t) ∨
  ∃ es t, Trail code mine lent s (es ++ [.quit 1]) t ∧ t.1.over = true ∧ seen es <+: ms ∧ .refused ∈ es

theorem Leads.here {s : process.S} {Q : process.S → Prop} (q : Q s) : Leads code mine lent s [] Q := .inl ⟨[], s, .here, rfl, nofun, q⟩

theorem Leads.path {r : Nat → Reply} {s t : linux.chip.S} {Q : process.S → Prop} (p : Path linux code mine lent s t) (q : Q (⟨t.1, r, false⟩, t.2)) :
    Leads code mine lent (⟨s.1, r, false⟩, s.2) [] Q := .inl ⟨[], _, .of_path p, rfl, nofun, q⟩

theorem Leads.next {s : process.S} {ms ms' : List Mark} {Q Q' : process.S → Prop} (h : Leads code mine lent s ms Q) (k : ∀ t, Q t → Leads code mine lent t ms' Q') :
    Leads code mine lent s (ms ++ ms') Q' := by
  rcases h with ⟨es, t, p, e, no, q⟩ | ⟨es, t, p, over, e, no⟩
  · rcases k t q with ⟨es', u, p', e', no', q'⟩ | ⟨es', u, p', over, e', no'⟩
    · exact .inl ⟨_, u, p.trans p', by rw [seen_append, e, e'], fun h => (List.mem_append.1 h).elim no no', q'⟩
    · exact .inr ⟨es ++ es', u, by rw [List.append_assoc]; exact p.trans p', over, by rw [seen_append, e]; exact (List.prefix_append_right_inj _).2 e', List.mem_append_right _ no'⟩
  · exact .inr ⟨es, t, p, over, e.trans (List.prefix_append ..), no⟩

/-- The same if the first part shows nothing. -/
theorem Leads.quietly {s : process.S} {ms : List Mark} {Q Q' : process.S → Prop} (h : Leads code mine lent s [] Q) (k : ∀ t, Q t → Leads code mine lent t ms Q') : Leads code mine lent s ms Q' :=
  h.next k

/-- If Linux says no, and what came out until then is the beginning of what should come out, that's it. -/
theorem Leads.stop {s t : process.S} {es : List Event} {ms : List Mark} {Q : process.S → Prop} (p : Trail code mine lent s es t) (e : seen es <+: ms) (no : .refused ∈ es)
    (last : ∃ u, Trail code mine lent t [.quit 1] u ∧ u.1.over = true) : Leads code mine lent s ms Q :=
  let ⟨u, q, over⟩ := last; .inr ⟨es, u, p.trans q, over, e, no⟩

/-! ## Asking Linux until all of a text is out -/

/-- The registers that the code in front uses for itself: where the stack is, the thing that it shows now, how many pictures are left, and the text. No function changes them, and Linux doesn't either. -/
def ours : List Reg := [rsp, rbx, 12, 13]

/-- Skip `bad` bytes if Linux says no. -/
def writeAll (bad : BitVec 32) : List Byte :=
  (assemble askToWrite ++ syscall) ++ (assemble lookAtAnswer ++ ((Instr.jae bad).bytes ++ (assemble goFurther ++ (Instr.jne (-41)).bytes)))

theorem further_on {a : Word} {x : Nat} (h : a = codeAt + BitVec.ofNat 64 x) (n : Nat) : a + BitVec.ofNat 64 n = codeAt + BitVec.ofNat 64 (x + n) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Some instructions in a row that only work with registers, and change none of ours. -/
theorem quiet_ours {is : List Instr} (h : ∀ i ∈ is, ∀ c m, ∀ q ∈ ours, (Core.exec c m i).1.r q = c.r q) (c : Core) (m : Mem 64) : ∀ q ∈ ours, (asChip.run (c, m) is).1.r q = c.r q := by
  induction is generalizing c m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro q hq
    exact (ih (fun j hj => h j (.tail _ hj)) _ _ q hq).trans (h i (.head _) c m q hq)

/-- **English:** the text is in memory. Then the program asks until everything is out and goes on after that, or Linux says no and it quits. Each time around there's less to write, so that comes to an end. -/
theorem writes_all {whole : List Byte} (room : Room whole codeAt mine lent) {off to : Nat} {bad : BitVec 32} (sits : Sits whole (writeAll bad) off)
    (quit : Sits whole (assemble (askToQuit 1) ++ syscall) to) (aim : ∀ a : Word, a = codeAt + BitVec.ofNat 64 (off + 29) → a + bad.signExtend 64 = codeAt + BitVec.ofNat 64 to) (k : Nat) :
    ∀ (rest : List Byte) (c : Core) (m : Mem 64) (replies : Nat → Reply), rest.length = k → 0 < k → k < 2 ^ 32 → Ready whole off c m →
      c.r rdx = BitVec.ofNat 64 k → c.r r8 = 1 → bytesAt m (c.r rsi) k = rest → (∀ a, row (c.r rsi) k a → mine a) →
      Leads (row codeAt whole.length) mine lent (⟨c, replies, false⟩, m) (rest.map .byte)
        fun t => ∃ c' r', t = (⟨c', r', false⟩, m) ∧ Ready whole (off + 41) c' m ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro rest c m replies len pos small r hdx h8 there own
  obtain ⟨sw, s₂⟩ := sits.split
  obtain ⟨s₁, sys⟩ := sw.split
  obtain ⟨look, s₃⟩ := s₂.split
  obtain ⟨jae, s₄⟩ := s₃.split
  obtain ⟨further, jne⟩ := s₄.split
  -- Ask.
  obtain ⟨p₁, r₁⟩ := go_through room s₁ r (by intro i h; simp only [askToWrite, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [askToWrite, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have dx₁ : (asChip.run (c, m) askToWrite).1.r rdx = BitVec.ofNat 64 k := hdx
  have si₁ : (asChip.run (c, m) askToWrite).1.r rsi = c.r rsi := rfl
  have e₁ : (asChip.run (c, m) askToWrite).1.r r8 = 1 := h8
  have ax₁ : (asChip.run (c, m) askToWrite).1.r rax = 1 := rfl
  have di₁ : (asChip.run (c, m) askToWrite).1.r rdi = 1 := rfl
  have o₁ : ∀ q ∈ ours, (asChip.run (c, m) askToWrite).1.r q = c.r q := by intro q hq; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  generalize (asChip.run (c, m) askToWrite).1 = c₁ at *
  have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have p₂ := Trail.ask (code := row codeAt whole.length) (mine := mine) (lent := lent) (p := ⟨c₁, replies, false⟩) (w := .write (c.r rsi) k) rfl (r₁.asks sys)
    (by simp only [Core.wish, ax₁, di₁, si₁, dx₁, kn]; rfl) trivial (fun a h => sys.row (by rw [← r₁.pc]; exact h)) room.lends (fun a h => .inl (own a h))
  have pre := (Trail.of_path (r := replies) p₁).trans p₂
  obtain ⟨re, hre⟩ : ∃ re, re = replies 0 := ⟨_, rfl⟩
  simp only [Process.ask, ← hre] at pre
  -- What Linux said.
  obtain ⟨ans, hans⟩ : ∃ ans, ans = re.answer k := ⟨_, rfl⟩
  have ax₂ : (c₁.back ans re.rcx re.r11).r rax = ans := rfl
  have dx₂ : (c₁.back ans re.rcx re.r11).r rdx = BitVec.ofNat 64 k := dx₁
  have si₂ : (c₁.back ans re.rcx re.r11).r rsi = c.r rsi := si₁
  have e₂ : (c₁.back ans re.rcx re.r11).r r8 = 1 := e₁
  have o₂ : ∀ q ∈ ours, (c₁.back ans re.rcx re.r11).r q = c.r q := by
    intro q hq; rw [← o₁ q hq]; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  have r₂ : Ready whole (off + (assemble askToWrite ++ syscall).length) (c₁.back ans re.rcx re.r11) m := by
    refine ⟨?_, r₁.loaded.bytes, r₁.loaded.fresh, r₁.loaded.even⟩
    exact (further_on r₁.pc 2).trans (by rw [List.length_append, ← Nat.add_assoc]; rfl)
  rw [← hans] at pre
  generalize c₁.back ans re.rcx re.r11 = c₂ at *
  -- Look at it.
  obtain ⟨p₃, r₃⟩ := go_through room look r₂ (by intro i h; simp only [lookAtAnswer, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
    (by intro i h; simp only [lookAtAnswer, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have fl₃ : (asChip.run (c₂, m) lookAtAnswer).1.flags = .ofSub (c₂.r rax - c₂.r r8) (c₂.r rdx) := rfl
  have ax₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rax = c₂.r rax := rfl
  have dx₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rdx = c₂.r rdx := rfl
  have si₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rsi = c₂.r rsi := rfl
  have e₃ : (asChip.run (c₂, m) lookAtAnswer).1.r r8 = c₂.r r8 := rfl
  have o₃ : ∀ q ∈ ours, (asChip.run (c₂, m) lookAtAnswer).1.r q = c.r q := by
    intro q hq; rw [← o₂ q hq]; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  rw [ax₂, e₂, dx₂] at fl₃
  rw [ax₂] at ax₃; rw [dx₂] at dx₃; rw [si₂] at si₃; rw [e₂] at e₃
  generalize (asChip.run (c₂, m) lookAtAnswer).1 = c₃ at *
  have carry : c₃.flags.carry = some (decide ((ans - 1).toNat < k)) := by rw [fl₃, Flags.ofSub, kn]
  obtain ⟨p₄, l₄⟩ := one_of onLinux room (i := Instr.jae bad) (c := c₃) (m := m) jae (Nat.one_dvd _) r₃.loaded r₃.pc (by show c₃.flags.carry ≠ none; rw [carry]; nofun) (fun a h => h.elim) fun a h => h.elim
  have p₄ := p₄.alone rfl
  have pre := (pre.trans (Trail.of_path p₃)).trans (Trail.of_path p₄)
  simp only [List.nil_append, List.append_nil] at pre
  have sets (c c' : Core) : onLinux.set c c' = c' := rfl
  have gets (c : Core) : onLinux.get c = c := rfl
  simp only [sets, gets] at pre l₄
  by_cases ok : re.no k = true
  · -- Linux said no.
    have big : ¬ (ans - 1).toNat < k := by
      rw [hans]
      cases h : re.error with
      | some e =>
        simp only [Reply.answer, h]
        have := e.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]
        simp; omega
      | none =>
        simp only [Reply.no, h, Reply.much] at ok
        simp at ok
        simp only [Reply.answer, h, Reply.much]
        rw [show min re.took k = 0 by omega]
        simp; omega
    have jump : (c₃.exec m (.jae bad)) = ({ c₃ with pc := c₃.pc + 6 + bad.signExtend 64 }, m) := by
      simp only [Core.exec, carry, big]; rfl
    simp only [jump] at pre l₄
    have r₄ : Ready whole to { c₃ with pc := c₃.pc + 6 + bad.signExtend 64 } m := ⟨aim _ (further_on r₃.pc 6), l₄⟩
    refine .stop pre ?_ (by simp [ok]) (quits room quit (c := { c₃ with pc := c₃.pc + 6 + bad.signExtend 64 }) (m := m) r₄ (fun i => replies (i + 1)))
    have out : ∀ b : Bool, seen (.wrote (bytesAt m (c.r rsi) (re.much k)) :: if b then [.refused] else []) = (bytesAt m (c.r rsi) (re.much k)).map .byte := by
      intro b; cases b <;> simp [seen]
    rw [out, ← there]
    have : (List.range (re.much k)) <+: List.range k := by
      rw [List.prefix_iff_eq_take, List.length_range, List.take_range, Nat.min_eq_left (show re.much k ≤ k from Nat.min_le_right ..)]
    exact (this.map _).map _
  · -- Linux took something.
    have ok : re.no k = false := by simpa using ok
    obtain ⟨none_, some_⟩ : re.error = none ∧ 0 < re.took := by
      simp only [Reply.no, Reply.much] at ok
      cases h : re.error <;> simp [h] at ok
      exact ⟨rfl, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, j = re.much k := ⟨_, rfl⟩
    have j1 : 0 < j := by simp only [Reply.much] at hj; omega
    have jk : j ≤ k := by simp only [Reply.much] at hj; omega
    have ansj : ans = BitVec.ofNat 64 j := by rw [hans]; simp only [Reply.answer, none_, hj]
    have little_ : (ans - 1).toNat < k := by
      rw [ansj, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
    have stay : (c₃.exec m (.jae bad)) = ({ c₃ with pc := c₃.pc + 6 }, m) := by
      simp only [Core.exec, carry, little_]; rfl
    simp only [stay] at pre l₄
    have r₄ : Ready whole _ { c₃ with pc := c₃.pc + 6 } m := ⟨further_on r₃.pc 6, l₄⟩
    obtain ⟨p₅, r₅⟩ := go_through room further r₄ (by intro i h; simp only [goFurther, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
      (by intro i h; simp only [goFurther, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have fl₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.flags = .ofSub (c₃.r rdx) (c₃.r rax) := rfl
    have dx₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r rdx = c₃.r rdx - c₃.r rax := rfl
    have si₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r rsi = c₃.r rsi + c₃.r rax := rfl
    have e₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r r8 = c₃.r r8 := rfl
    have o₅ : ∀ q ∈ ours, (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r q = c.r q := by
      intro q hq; rw [← o₃ q hq]; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
    rw [dx₃, ax₃, ansj] at fl₅ dx₅
    rw [si₃, ax₃, ansj] at si₅; rw [e₃] at e₅
    generalize (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1 = c₅ at *
    have zero : c₅.flags.zero = some (decide (k = j)) := by
      rw [fl₅, Flags.ofSub]
      refine congrArg some (decide_eq_decide.2 ⟨fun h => ?_, fun h => h ▸ rfl⟩)
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    obtain ⟨p₆, l₆⟩ := one_of onLinux room (i := Instr.jne (-41)) (c := c₅) (m := m) jne (Nat.one_dvd _) r₅.loaded
      r₅.pc (by show c₅.flags.zero ≠ none; rw [zero]; nofun) (fun a h => h.elim) fun a h => h.elim
    have p₆ := p₆.alone rfl
    have pre := (pre.trans (Trail.of_path p₅)).trans (Trail.of_path p₆)
    simp only [ok, List.append_nil, sets, gets] at pre l₆
    have out : seen [.wrote (bytesAt m (c.r rsi) j)] = (bytesAt m (c.r rsi) j).map .byte := by simp [seen]
    by_cases all : k = j
    · have stop : (c₅.exec m (.jne (-41))) = ({ c₅ with pc := c₅.pc + 6 }, m) := by simp only [Core.exec, zero, all]; rfl
      simp only [stop] at pre l₆
      have r₆ : Ready whole (off + 41) { c₅ with pc := c₅.pc + 6 } m := ⟨further_on r₅.pc 6, l₆⟩
      rw [← hj] at pre
      exact .inl ⟨_, _, pre, by rw [← there, all]; exact out, by simp, _, _, rfl, r₆, o₅⟩
    · have again : (c₅.exec m (.jne (-41))) = ({ c₅ with pc := c₅.pc + 6 + (-41) }, m) := by simp only [Core.exec, zero, all]; rfl
      simp only [again] at pre l₆
      have r₆ : Ready whole off { c₅ with pc := c₅.pc + 6 + (-41) } m := by
        refine ⟨?_, l₆⟩
        show c₅.pc + 6 + (-41) = _
        rw [r₅.pc]
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rw [show BitVec.ofNat 64 off + _ = BitVec.ofNat 64 off + 0 from congrArg _ (by rw [show (Instr.jae bad).bytes.length = 6 from rfl]; decide)]
        exact congrArg (codeAt + ·) (BitVec.add_zero _)
      have parts : bytesAt m (c.r rsi) k = bytesAt m (c.r rsi) j ++ bytesAt m (c.r rsi + BitVec.ofNat 64 j) (k - j) := by
        rw [bytesAt, show k = j + (k - j) by omega, List.range_add, List.map_append, List.map_map]
        simp only [bytesAt, show j + (k - j) - j = k - j by omega]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]
      have more := ih (k - j) (by omega) (bytesAt m (c.r rsi + BitVec.ofNat 64 j) (k - j)) { c₅ with pc := c₅.pc + 6 + (-41) } m (fun i => replies (i + 1))
        (by simp [bytesAt]) (by omega) (by omega) r₆
        (by show c₅.r rdx = _; rw [dx₅]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
        e₅ (by show bytesAt m (c₅.r rsi) _ = _; rw [si₅])
        (fun a h => own a (by
          have h : row (c₅.r rsi) (k - j) a := h
          rw [si₅] at h
          obtain ⟨i, hi, rfl⟩ := of_row h
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by omega)))
      rw [← hj] at pre
      rw [← there, parts, List.map_append]
      refine Leads.next (Q := fun t => t = (⟨{ c₅ with pc := c₅.pc + 6 + (-41) }, fun i => replies (i + 1), false⟩, m)) (.inl ⟨_, _, pre, out, by simp, rfl⟩) ?_
      rintro _ rfl
      rcases more with ⟨es, t, p, e, no, c', r', is, ready, o⟩ | h
      · exact .inl ⟨es, t, p, e, no, c', r', is, ready, fun q hq => (o q hq).trans (o₅ q hq)⟩
      · exact .inr h

/-! ## The pool, and a text in it -/

/-- Where the pool begins: at the start of the program's own memory. -/
abbrev desk : Word := BitVec.ofNat 64 memoryAt

theorem word_in {c : Piece} {m : Mem 64} (there : c.In m) {a : Word} (has : ∀ x, row a 8 x → c.Has x) : wordAt m a = c.number a :=
  wordAt_is fun b hb => there b _ (Account.at_word (p := ⟨a⟩) (Piece.word_part has) hb)

/-- **English:** where the bytes of a text are, and what's in front of them. For Lean's own layout, that's how many there are, with the 0 at the end. -/
theorem text_there {c : Piece} {w : Word} {bs : List UInt8} {l : Nat} {R : List Holder} (h : Fine leanCounts desk c (.value w (.text bs l) :: R)) :
    w.toNat + 32 + bs.length < 2 ^ 64 ∧ (∀ y : Word, w.toNat ≤ y.toNat → y.toNat < w.toNat + 32 + bs.length → c.Has y) ∧ c.num (w.toNat + 8) = BitVec.ofNat 64 (bs.length + 1) ∧
      ∀ i (h : i < bs.length), c (BitVec.ofNat 64 (w.toNat + (32 + i))) = some bs[i].toBitVec := by
  obtain ⟨M, free, lo, hi, g, -, is⟩ := h
  cases is _ _ (.head _) with
  | text o r mem at_ form =>
    subst at_
    have sh := (g.shown o mem).in_
    simp only [Obj.In, form] at sh
    obtain ⟨-, -, fit, size, -, -, -, items⟩ := sh
    have inside := (g.cell_in mem).2.2.2
    have r_ : o.room leanLayout = r := by simp only [Obj.room, form]
    have len : (bs ++ leanLayout.rows.ends).length = bs.length + 1 := by rw [List.length_append]; rfl
    rw [r_] at inside; rw [len] at fit size
    have fit : 32 + (bs.length + 1) ≤ r := fit
    refine ⟨by omega, fun y lo hi => g.cell_has mem (by simp only [Obj.tile, r_, Tile.Has]; omega), size, fun i hi => ?_⟩
    have := items i (by rw [len]; omega)
    rwa [List.getElem_append_left hi] at this

/-! ## Calling a function that works with the pool -/

variable {whole : List Byte} {N S : Nat}

/-- The program's own memory: the pool, and the stack behind it. -/
abbrev owned (N S : Nat) : Word → Prop := row desk (N + S)

theorem owned_iff (small : N + S ≤ 2 ^ 32) (a : Word) : owned N S a ↔ memoryAt ≤ a.toNat ∧ a.toNat < memoryAt + (N + S) := by
  have := a.isLt
  simp only [owned, row, BitVec.toNat_sub, show desk.toNat = memoryAt from rfl]; simp only [memoryAt]; omega

/-- Where the stack begins. -/
abbrev top (N S : Nat) : Word := BitVec.ofNat 64 (memoryAt + (N + S))

theorem top_is (small : N + S ≤ 2 ^ 32) : (top N S).toNat = memoryAt + (N + S) := by rw [BitVec.toNat_ofNat]; simp only [memoryAt]; omega

/-- **English:** a function that gets the pool, and maybe a value in there. It needs `k` boxes of the stack, and there are that many. Then it runs and comes back to what's behind the call, and it changed none of our registers. -/
theorem call_pool (room : Room whole codeAt (owned N S) lent) (small : N + S ≤ 2 ^ 32) (short : whole.length < 2 ^ 31) {their : List Byte} {off to : Nat} {d : BitVec 32} {α β : Type} [Passed α] [Passed β] {x : α} {y : β}
    {k : Nat} {P : Pool} (r : Returns linux their x y k) (deep : k + 8 ≤ S) (mem : (Passed.memory x : Piece) = P.bytes.out) (no : (Passed.lent x : List Piece) = []) (inside : ∀ a, P.bytes.out.Has a → row desk N a)
    {c : Core} {m : Mem 64} (there : P.bytes.out.In m) (ready : Ready whole off c m) (sp : c.r rsp = top N S)
    (words : ∀ i (h : i < (Passed.words 64 x).length), linux.argument[i]?.map (· c) = some (Passed.words 64 x)[i])
    (sits : Sits whole (Instr.call d).bytes off) (sits' : Sits whole their to) (away : off + 5 < to) (is : d = BitVec.ofNat 32 to - BitVec.ofNat 32 (off + 5)) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole (off + 5) c' m' ∧ Holds (T := linux) linux.answer y (c', m') ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  have long := sits'.long
  have poolIs (a : Word) (h : row desk N a) : memoryAt ≤ a.toNat ∧ a.toNat < memoryAt + N := by
    have := a.isLt
    simp only [row, BitVec.toNat_sub, show desk.toNat = memoryAt from rfl] at h; simp only [memoryAt] at *; omega
  have aim : codeAt + BitVec.ofNat 64 off + 5 + d.signExtend 64 = codeAt + BitVec.ofNat 64 to := by
    have pos : d.signExtend 64 = BitVec.ofNat 64 (to - (off + 5)) := by
      have is : d = BitVec.ofNat 32 (to - (off + 5)) := by
        rw [is]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [is, BitVec.signExtend_eq_setWidth_of_msb_false]
      · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
    rw [pos, show (5 : Word) = BitVec.ofNat 64 5 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  obtain ⟨⟨c', m'⟩, path, pc, holds, loaded, sp', kept⟩ := call_it room sits sits' aim away (by omega) r ready.loaded ready.pc ⟨words, by rw [mem]; exact there, by rw [no]; nofun⟩ no
    (fun a h => by
      have := a.isLt; have tn := top_is small
      rw [sp] at h
      simp only [row, BitVec.toNat_sub, tn, BitVec.toNat_ofNat] at h
      have : memoryAt + N ≤ a.toNat ∧ a.toNat < memoryAt + (N + S) := by simp only [memoryAt] at *; omega
      refine ⟨(owned_iff small a).2 (by omega), fun h' => ?_⟩
      rw [mem] at h'; have := poolIs a (inside a h'); omega)
    (fun a h => (owned_iff small a).2 (by rw [mem] at h; have := poolIs a (inside a h); omega))
  refine ⟨c', m', path, ⟨pc, loaded⟩, holds, fun q hq => ?_⟩
  simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact sp'
  all_goals exact kept _ (by decide)

/-! ## The code in front

`rbx` keeps the thing that's shown now, `r12` how many pictures are left, and `r13` the text while it's printed. Every number behind a jump or a call says how many bytes to skip. -/

/-- The stack begins at `top`. The first number on the pool's desk says that everything behind the desk is free, and the second one where that ends. -/
def openUp (N S : Nat) : List Instr :=
  [.num rsp (BitVec.ofNat 32 (memoryAt + (N + S))), .num rdi (BitVec.ofNat 32 memoryAt), .num rax (BitVec.ofNat 32 (memoryAt + 4096)), .storeWord rdi 0 rax, .num rax (BitVec.ofNat 32 (memoryAt + N)), .storeWord rdi 8 rax]
def keepFirst (count : Nat) : List Instr := [.mov rbx rax, .num 12 (BitVec.ofNat 32 count)]
def withIt : List Instr := [.num rdi (BitVec.ofNat 32 memoryAt), .mov rsi rbx]
/-- A text has its size in front, and that counts the 0 at the end too. -/
def findText : List Instr := [.mov 13 rax, .loadWord rdx rax 8, .subNum rdx 1, .mov rsi rax, .addNum rsi 32, .num r8 1, .cmpNum rdx 0]
def dropText : List Instr := [.num rdi (BitVec.ofNat 32 memoryAt), .mov rsi 13]
/-- The two numbers that say how long to wait are in the file, right behind these instructions. -/
def askToWait : List Instr := [.num rax 35, .num rdi (BitVec.ofNat 32 (fileAt + front + 277)), .num rsi 0]
def oneLess : List Instr := [.mov rbx rax, .subNum 12 1]
def waitTime (nanos : Nat) : List Byte := little 8 (nanos / 1000000000) ++ little 8 (nanos % 1000000000)

/-- A call at byte `off` of a function at byte `to`. -/
def callTo (off to : Nat) : List Byte := (Instr.call (BitVec.ofNat 32 to - BitVec.ofNat 32 (off + 5))).bytes

/-- Everything from the first instruction up to the first function. The five numbers say where the functions are. -/
def goAround (N S count nanos share drop first look next : Nat) : List Byte :=
  assemble (openUp N S) ++ (callTo 38 first ++ (assemble (keepFirst count) ++
  (assemble withIt ++ (callTo 61 share ++ (assemble withIt ++ (callTo 75 look ++
  (assemble findText ++ ((Instr.jne 5).bytes ++ ((Instr.jmp 41).bytes ++ (writeAll 103 ++
  (assemble dropText ++ (callTo 181 drop ++
  (assemble askToWait ++ (syscall ++ (assemble [.cmpNum rax 0] ++ ((Instr.jne 44).bytes ++
  (assemble withIt ++ (callTo 228 next ++ (assemble oneLess ++ ((Instr.jne (-197)).bytes ++
  ((assemble (askToQuit 0) ++ syscall) ++ ((assemble (askToQuit 1) ++ syscall) ++ waitTime nanos))))))))))))))))))))))

/-- Where each piece is. -/
structure Placed (whole : List Byte) (N S count nanos share drop first look next : Nat) : Prop where
  openUp : Sits whole (assemble (openUp N S)) 0
  first  : Sits whole (callTo 38 first) 38
  keep   : Sits whole (assemble (keepFirst count)) 43
  it₁    : Sits whole (assemble withIt) 52
  share  : Sits whole (callTo 61 share) 61
  it₂    : Sits whole (assemble withIt) 66
  look   : Sits whole (callTo 75 look) 75
  find   : Sits whole (assemble findText) 80
  some_  : Sits whole (Instr.jne 5).bytes 120
  none_  : Sits whole (Instr.jmp 41).bytes 126
  write  : Sits whole (writeAll 103) 131
  text   : Sits whole (assemble dropText) 172
  drop   : Sits whole (callTo 181 drop) 181
  wait   : Sits whole (assemble askToWait) 186
  ask    : Sits whole syscall 204
  awake  : Sits whole (assemble [.cmpNum rax 0]) 206
  bad    : Sits whole (Instr.jne 44).bytes 213
  it₃    : Sits whole (assemble withIt) 219
  next   : Sits whole (callTo 228 next) 228
  less   : Sits whole (assemble oneLess) 233
  again  : Sits whole (Instr.jne (-197)).bytes 243
  good   : Sits whole (assemble (askToQuit 0) ++ syscall) 249
  quit   : Sits whole (assemble (askToQuit 1) ++ syscall) 263
  time   : Sits whole (waitTime nanos) 277

theorem placed {N S count nanos share drop first look next : Nat} (sits : Sits whole (goAround N S count nanos share drop first look next) 0) : Placed whole N S count nanos share drop first look next := by
  have five (off to : Nat) : (callTo off to).length = 5 := rfl
  have l₁ : (assemble (openUp N S)).length = 38 := rfl
  have l₂ : (assemble (keepFirst count)).length = 9 := rfl
  have l₃ : (assemble withIt).length = 9 := rfl
  have l₄ : (assemble findText).length = 40 := rfl
  have l₅ : (Instr.jne 5).bytes.length = 6 := rfl
  have l₆ : (Instr.jmp 41).bytes.length = 5 := rfl
  have l₇ : (writeAll 103).length = 41 := rfl
  have l₈ : (assemble dropText).length = 9 := rfl
  have l₉ : (assemble askToWait).length = 18 := rfl
  have l₁₀ : syscall.length = 2 := rfl
  have l₁₁ : (assemble [.cmpNum rax 0]).length = 7 := rfl
  have l₁₂ : (Instr.jne 44).bytes.length = 6 := rfl
  have l₁₃ : (assemble oneLess).length = 10 := rfl
  have l₁₄ : (Instr.jne (-197)).bytes.length = 6 := rfl
  have l₁₅ : (assemble (askToQuit 0) ++ syscall).length = 14 := rfl
  have l₁₆ : (assemble (askToQuit 1) ++ syscall).length = 14 := rfl
  obtain ⟨s₁, q⟩ := sits.split; obtain ⟨s₂, q⟩ := q.split; obtain ⟨s₃, q⟩ := q.split; obtain ⟨s₄, q⟩ := q.split; obtain ⟨s₅, q⟩ := q.split; obtain ⟨s₆, q⟩ := q.split
  obtain ⟨s₇, q⟩ := q.split; obtain ⟨s₈, q⟩ := q.split; obtain ⟨s₉, q⟩ := q.split; obtain ⟨s₁₀, q⟩ := q.split; obtain ⟨s₁₁, q⟩ := q.split; obtain ⟨s₁₂, q⟩ := q.split
  obtain ⟨s₁₃, q⟩ := q.split; obtain ⟨s₁₄, q⟩ := q.split; obtain ⟨s₁₅, q⟩ := q.split; obtain ⟨s₁₆, q⟩ := q.split; obtain ⟨s₁₇, q⟩ := q.split; obtain ⟨s₁₈, q⟩ := q.split
  obtain ⟨s₁₉, q⟩ := q.split; obtain ⟨s₂₀, q⟩ := q.split; obtain ⟨s₂₁, q⟩ := q.split; obtain ⟨s₂₂, q⟩ := q.split; obtain ⟨s₂₃, q⟩ := q.split
  simp only [five, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁, l₁₂, l₁₃, l₁₄, l₁₅, l₁₆, Nat.zero_add, Nat.reduceAdd] at *
  exact ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂, s₁₃, s₁₄, s₁₅, s₁₆, s₁₇, s₁₈, s₁₉, s₂₀, s₂₁, s₂₂, s₂₃, q⟩

/-! ## Waiting -/

theorem word_little {m : Mem 64} {a : Word} {v : Nat} (there : ∀ k (h : k < (little 8 v).length), m (a + BitVec.ofNat 64 k) = (little 8 v)[k]) : wordAt m a = BitVec.ofNat 64 v := by
  refine wordAt_is fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := of_row hb
  rw [there k (by simpa [little] using hk), Address.from_start a (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [little, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega

/-- **English:** ask Linux to wait, and see if it did. -/
theorem waits (room : Room whole codeAt mine lent) {N S count nanos share drop first look next : Nat} (at_ : Placed whole N S count nanos share drop first look next) (few : nanos < 2 ^ 63)
    {c : Core} {m : Mem 64} (r : Ready whole 186 c m) (replies : Nat → Reply) :
    Leads (row codeAt whole.length) mine lent (⟨c, replies, false⟩, m) [.waited nanos] fun t => ∃ c' r', t = (⟨c', r', false⟩, m) ∧ Ready whole 219 c' m ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  obtain ⟨p₁, r₁⟩ := go_through room at_.wait r (by intro i h; simp only [askToWait, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
    (by intro i h; simp only [askToWait, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have ax₁ : (asChip.run (c, m) askToWait).1.r rax = 35 := rfl
  have di₁ : (asChip.run (c, m) askToWait).1.r rdi = codeAt + BitVec.ofNat 64 277 := rfl
  have si₁ : (asChip.run (c, m) askToWait).1.r rsi = 0 := rfl
  have o₁ : ∀ q ∈ ours, (asChip.run (c, m) askToWait).1.r q = c.r q := by intro q hq; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  have r₁ : Ready whole 204 (asChip.run (c, m) askToWait).1 m := r₁
  generalize (asChip.run (c, m) askToWait).1 = c₁ at *
  -- The two numbers are in the file.
  obtain ⟨t₁, t₂⟩ := at_.time.split
  have length8 (v : Nat) : (little 8 v).length = 8 := by simp [little]
  rw [length8] at t₂
  have num {v off : Nat} (sits : Sits whole (little 8 v) off) : wordAt m (codeAt + BitVec.ofNat 64 off) = BitVec.ofNat 64 v := word_little fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, r.loaded.bytes _ (by have := sits.long; omega), sits.get k hk]
  have n₁ := num t₁
  have n₂ : wordAt m (codeAt + BitVec.ofNat 64 277 + 8) = BitVec.ofNat 64 (nanos % 1000000000) := by
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; exact num t₂
  have able : (Wish.wait (codeAt + BitVec.ofNat 64 277)).Able m := by
    simp only [Wish.Able, n₁, n₂, BitVec.toNat_ofNat]; omega
  have time : nanosAt m (codeAt + BitVec.ofNat 64 277) = nanos := by simp only [nanosAt, n₁, n₂, BitVec.toNat_ofNat]; omega
  have p₂ := Trail.ask (code := row codeAt whole.length) (mine := mine) (lent := lent) (p := ⟨c₁, replies, false⟩) (w := .wait (codeAt + BitVec.ofNat 64 277)) rfl (r₁.asks at_.ask)
    (by simp only [Core.wish, ax₁, di₁, si₁]; rfl) able (fun a h => at_.ask.row (by rw [← r₁.pc]; exact h)) room.lends (fun a h => .inr (room.lends _ (at_.time.row (by simp only [waitTime, List.length_append, length8]; exact h))))
  have pre := (Trail.of_path (r := replies) p₁).trans p₂
  obtain ⟨re, hre⟩ : ∃ re, re = replies 0 := ⟨_, rfl⟩
  simp only [Process.ask, ← hre, time] at pre
  have ax₂ : (c₁.back re.awake re.rcx re.r11).r rax = re.awake := rfl
  have o₂ : ∀ q ∈ ours, (c₁.back re.awake re.rcx re.r11).r q = c.r q := by
    intro q hq; rw [← o₁ q hq]; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  have r₂ : Ready whole 206 (c₁.back re.awake re.rcx re.r11) m := ⟨further_on r₁.pc 2, r₁.loaded.bytes, r₁.loaded.fresh, r₁.loaded.even⟩
  generalize c₁.back re.awake re.rcx re.r11 = c₂ at *
  -- Is it 0?
  obtain ⟨p₃, r₃⟩ := go_through room at_.awake r₂ (by intro i h; cases List.mem_singleton.1 h; trivial) (by intro i h; cases List.mem_singleton.1 h; exact fun _ _ => ⟨id, id⟩)
  have fl₃ : (asChip.run (c₂, m) [.cmpNum rax 0]).1.flags = .ofSub (c₂.r rax) 0 := rfl
  have o₃ : ∀ q ∈ ours, (asChip.run (c₂, m) [.cmpNum rax 0]).1.r q = c.r q := o₂
  have r₃ : Ready whole 213 (asChip.run (c₂, m) [.cmpNum rax 0]).1 m := r₃
  generalize (asChip.run (c₂, m) [.cmpNum rax 0]).1 = c₃ at *
  have zero : c₃.flags.zero = some (decide (re.awake = 0)) := by rw [fl₃, Flags.ofSub, ax₂]
  obtain ⟨p₄, l₄⟩ := one_of onLinux room (i := Instr.jne 44) (c := c₃) (m := m) at_.bad (Nat.one_dvd _) r₃.loaded r₃.pc (by show c₃.flags.zero ≠ none; rw [zero]; nofun) (fun a h => h.elim) fun a h => h.elim
  have p₄ := p₄.alone rfl
  have pre := (pre.trans (Trail.of_path p₃)).trans (Trail.of_path p₄)
  have sets (c c' : Core) : onLinux.set c c' = c' := rfl
  have gets (c : Core) : onLinux.get c = c := rfl
  simp only [List.nil_append, List.append_nil, sets, gets] at pre l₄
  cases h : re.error with
  | some e =>
    have no : re.awake ≠ 0 := by
      simp only [Reply.awake, h]; intro z
      have z := congrArg BitVec.toNat z; have := e.isLt
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat] at z; simp at z; omega
    have jump : (c₃.exec m (.jne 44)) = ({ c₃ with pc := c₃.pc + 6 + 44 }, m) := by simp only [Core.exec, zero, no]; rfl
    simp only [jump, h] at pre l₄
    exact .stop pre (List.nil_prefix) (.head _) (quits room at_.quit (c := { c₃ with pc := c₃.pc + 6 + 44 }) (m := m) ⟨further_on (further_on r₃.pc 6) 44, l₄⟩ _)
  | none =>
    have yes : re.awake = 0 := by simp only [Reply.awake, h]
    have stay : (c₃.exec m (.jne 44)) = ({ c₃ with pc := c₃.pc + 6 }, m) := by simp only [Core.exec, zero, yes]; rfl
    simp only [stay, h] at pre l₄
    exact .inl ⟨_, _, pre, rfl, by simp, _, _, rfl, ⟨further_on r₃.pc 6, l₄⟩, o₃⟩

/-! ## Around once -/

/-- What the program does with `count` pictures, from the thing `x` on.

**Math:** reel(0, x) is empty, and reel(n + 1, x) = print(look(x)), wait(nanos), reel(n, next(x)) -/
def reel {σ : Type} (look : σ → String) (next : σ → σ) (nanos : Nat) : (count : Nat) → σ → List Act
  | 0, _ => []
  | n + 1, x => .print (look x) :: .wait nanos :: reel look next nanos n (next x)

/-- How much new memory that can take, if `forLook x` and `forNext x` say how much one picture and one step can. -/
def reelRoom {σ : Type} (next : σ → σ) (forLook forNext : σ → Nat) : (count : Nat) → σ → Nat
  | 0, _ => 0
  | n + 1, x => forLook x + forNext x + reelRoom next forLook forNext n (next x)

/-- **English:** a pool with these holders is in memory, at the start of the program's own memory, and at least `left` boxes in it were never used. -/
def Pooled (N : Nat) (R : List Holder) (left : Nat) (m : Mem 64) : Prop :=
  ∃ P : Pool, (∀ a, P.bytes.out.Has a → row desk N a) ∧ P.bytes.out.In m ∧ Fine leanCounts desk P.bytes.out R ∧ left ≤ P.bytes.out.left desk

/-- The program doesn't say which cells stay for good, because its own promise is only about what it prints. -/
theorem nobody_knows {w : Word} {m : Made} {n : Nat} : Space leanCounts [.value w m] n := fun _ _ h => by cases List.mem_singleton.1 h

section
variable {σ : Type} [MadeOf σ] {first : σ} {look : σ → String} {next : σ → σ} {codeFirst codeLook codeNext : List Byte} {forFirst : Nat} {forLook forNext : σ → Nat} {k₁ k₂ k₃ : Nat}
  {count nanos toShare toDrop toFirst toLook toNext : Nat}

/-- Memory of what goes into a call: the numbers have none, so it's the pool's. -/
theorem pool_memory₂ (w : Word) (P : Pool) : (Passed.memory (w, P) : Piece) = P.bytes.out := by funext a; exact Option.none_or
theorem pool_memory₃ (d w : Word) (P : Pool) : (Passed.memory (d, w, P) : Piece) = P.bytes.out := by
  funext a; show (none : Option Byte).or ((none : Option Byte).or (P.bytes.out a)) = _; simp

/-- **English:** call a function that makes a value, with a value or without one. If there's enough room, its answer is in `rax`, and everybody else still has what they had. -/
theorem call_makes (room : Room whole codeAt (owned N S) lent) (small : N + S ≤ 2 ^ 32) (short : whole.length < 2 ^ 31) {their : List Byte} {off to k need left : Nat} {α β : Type} [Passed α] [MadeOf β] {x : α} {v : β}
    {others : List Holder} {P : Pool} (makes : Makes linux their leanCounts desk x v others P need k) (deep : k + 8 ≤ S) (mem : (Passed.memory x : Piece) = P.bytes.out) (no : (Passed.lent x : List Piece) = [])
    (inside : ∀ a, P.bytes.out.Has a → row desk N a) (enough : need + left ≤ P.bytes.out.left desk) {c : Core} {m : Mem 64} (there : P.bytes.out.In m) (ready : Ready whole off c m) (sp : c.r rsp = top N S)
    (words : ∀ i (h : i < (Passed.words 64 x).length), linux.argument[i]?.map (· c) = some (Passed.words 64 x)[i])
    (sits : Sits whole (callTo off to) off) (sits' : Sits whole their to) (away : off + 5 < to) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole (off + 5) c' m' ∧ Pooled N (.value (c'.r rax) (made v) :: still leanCounts others k) left m' ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  obtain ⟨⟨w, P'⟩, r, gives, -⟩ := makes
  obtain ⟨c', m', path, ready', holds, kept⟩ := call_pool room small short r deep mem no inside there ready sp words sits sits' away rfl
  have ax : c'.r rax = w := Option.some.inj (holds.words 0 (by show 0 < 1; decide))
  have some_ : w ≠ 0 := fun z => by have := (gives.none z).2; omega
  obtain ⟨fine, left'⟩ := gives.found some_
  have left' : P.bytes.out.left desk ≤ P'.bytes.out.left desk + need := left'
  refine ⟨c', m', path, ready', ⟨P', fun a h => inside a ?_, ?_, by rw [ax]; exact fine, by omega⟩, kept⟩
  · have := r.yours a (by rw [pool_memory₂]; exact h); rwa [mem] at this
  · have := holds.memory; rwa [pool_memory₂] at this

/-- All that's known about the program. -/
structure Reel (whole : List Byte) (lent : Word → Prop) (N S count nanos toShare toDrop toFirst toLook toNext : Nat) (look : σ → String) (next : σ → σ) (codeLook codeNext : List Byte) (forLook forNext : σ → Nat) (k₂ k₃ : Nat) : Prop where
  room  : Room whole codeAt (owned N S) lent
  small : N + S ≤ 2 ^ 32
  short : whole.length < 2 ^ 31
  at_   : Placed whole N S count nanos toShare toDrop toFirst toLook toNext
  shareAt : Sits whole leanCounts.share.code toShare
  dropAt  : Sits whole leanCounts.letGo.code toDrop
  lookAt  : Sits whole codeLook toLook
  nextAt  : Sits whole codeNext toNext
  away  : 293 ≤ toShare ∧ 293 ≤ toDrop ∧ 293 ≤ toLook ∧ 293 ≤ toNext
  deep  : 168 ≤ S ∧ k₂ + 8 ≤ S ∧ k₃ + 8 ≤ S
  time  : nanos < 2 ^ 63
  looks : ∀ x w others (P : Pool), Fine leanCounts desk P.bytes.out (.value w (made x) :: others) → Makes linux codeLook leanCounts desk (desk, w, P) (look x) others P (forLook x) k₂
  nexts : ∀ x w others (P : Pool), Fine leanCounts desk P.bytes.out (.value w (made x) :: others) → Makes linux codeNext leanCounts desk (desk, w, P) (next x) others P (forNext x) k₃

variable (K : Reel whole lent N S count nanos toShare toDrop toFirst toLook toNext look next codeLook codeNext forLook forNext k₂ k₃)
include K

/-- Get the pool and the thing ready for a call. -/
theorem with_it {off : Nat} (sits : Sits whole (assemble withIt) off) {c : Core} {m : Mem 64} (r : Ready whole off c m) :
    ∃ c', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m) ∧ Ready whole (off + 9) c' m ∧ c'.r rdi = desk ∧ c'.r rsi = c.r rbx ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  obtain ⟨p, r⟩ := go_through K.room sits r (by intro i h; simp only [withIt, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [withIt, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  exact ⟨_, p, r, rfl, rfl, by intro q hq; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl⟩

/-- **English:** find out what the thing looks like. It gets shared first, because the next step still needs it. -/
theorem looks_at {x : σ} {left : Nat} {c : Core} {m : Mem 64} (r : Ready whole 52 c m) (sp : c.r rsp = top N S) (has : Pooled N [.value (c.r rbx) (made x)] (forLook x + left) m) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole 80 c' m' ∧ Pooled N [.value (c'.r rax) (made (look x)), .value (c.r rbx) (made x)] left m' ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  obtain ⟨P, inside, there, fine, enough⟩ := has
  obtain ⟨c₁, p₁, r₁, di₁, si₁, o₁⟩ := with_it K K.at_.it₁ r
  have shared := leanCounts.share.compiled desk (c.r rbx) (.mk (made x)) (.mk [.value (c.r rbx) (made x)]) P (by simp only [Erased.out_mk]; exact ⟨Seen.of_fine fine (.head _), nobody_knows⟩)
  have what := (leanCounts.share desk (c.r rbx) (.mk (made x)) (.mk [.value (c.r rbx) (made x)]) P (by simp only [Erased.out_mk]; exact ⟨Seen.of_fine fine (.head _), nobody_knows⟩)).2
  generalize leanCounts.share desk (c.r rbx) (.mk (made x)) (.mk [.value (c.r rbx) (made x)]) P _ = y at shared what
  simp only [Erased.out_mk] at what
  have K1 := K.away.1; have K3 := K.away.2.2.1; have D := K.deep
  obtain ⟨c₂, m₂, p₂, r₂, h₂, o₂⟩ := call_pool K.room K.small K.short shared (by omega) (pool_memory₃ ..) rfl inside there r₁ ((o₁ _ (by decide)).trans sp)
    (fun i hi => match i, hi with | 0, _ => congrArg some di₁ | 1, _ => congrArg some si₁) K.at_.share K.shareAt (by omega) rfl
  obtain ⟨c₃, p₃, r₃, di₃, si₃, o₃⟩ := with_it K K.at_.it₂ r₂
  have bx₂ : c₂.r rbx = c.r rbx := (o₂ _ (by decide)).trans (o₁ _ (by decide))
  obtain ⟨c₄, m₄, p₄, r₄, h₄, o₄⟩ := call_makes (left := left) K.room K.small K.short (K.looks x (c.r rbx) _ y.1 what.fine) (by omega) (pool_memory₃ ..) rfl
    (fun a h => inside a (by have := shared.yours a h; rwa [pool_memory₃] at this)) (by rw [what.left]; exact enough) h₂.memory r₃ ((o₃ _ (by decide)).trans ((o₂ _ (by decide)).trans ((o₁ _ (by decide)).trans sp)))
    (fun i hi => match i, hi with | 0, _ => congrArg some di₃ | 1, _ => congrArg some (si₃.trans bx₂)) K.at_.look K.lookAt (by omega)
  exact ⟨c₄, m₄, (p₁.trans p₂).trans (p₃.trans p₄), r₄, h₄, fun q hq => (o₄ q hq).trans ((o₃ q hq).trans ((o₂ q hq).trans (o₁ q hq)))⟩

/-- **English:** print the text that's in the pool. -/
theorem shows_text {text : String} {R : List Holder} {left : Nat} {c : Core} {m : Mem 64} (r : Ready whole 80 c m) (has : Pooled N (.value (c.r rax) (made text) :: R) left m) (replies : Nat → Reply) :
    Leads (row codeAt whole.length) (owned N S) lent (⟨c, replies, false⟩, m) (Act.print text).marks
      fun t => ∃ c' r', t = (⟨c', r', false⟩, m) ∧ Ready whole 172 c' m ∧ c'.r 13 = c.r rax ∧ c'.r rsp = c.r rsp ∧ c'.r rbx = c.r rbx ∧ c'.r 12 = c.r 12 := by
  obtain ⟨P, inside, there, fine, -⟩ := has
  have small := K.small
  obtain ⟨bs, hbs⟩ : ∃ bs, bs = text.toByteArray.data.toList := ⟨_, rfl⟩
  have fine : Fine leanCounts desk P.bytes.out (.value (c.r rax) (.text bs text.length) :: R) := hbs ▸ fine
  obtain ⟨fits, boxes, size, bytes⟩ := text_there fine
  have mine (a : Word) (lo : (c.r rax).toNat ≤ a.toNat) (hi : a.toNat < (c.r rax).toNat + 32 + bs.length) : owned N S a := by
    have h := inside a (boxes a lo hi)
    have := a.isLt
    refine (owned_iff small a).2 ?_
    simp only [row, BitVec.toNat_sub, show desk.toNat = memoryAt from rfl] at h; simp only [memoryAt] at *; omega
  have few : bs.length < 2 ^ 32 := by
    by_cases z : bs.length = 0
    · omega
    have at_ (n : Nat) (h : n < (c.r rax).toNat + 32 + bs.length) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    have h₁ := (owned_iff small _).1 (mine (BitVec.ofNat 64 ((c.r rax).toNat + 32 + (bs.length - 1))) (by rw [at_ _ (by omega)]; omega) (by rw [at_ _ (by omega)]; omega))
    have h₂ := (owned_iff small _).1 (mine (c.r rax) (Nat.le_refl _) (by omega))
    rw [at_ _ (by omega)] at h₁; omega
  have eight (a : Word) (h : row (c.r rax + 8) 8 a) : (c.r rax).toNat ≤ a.toNat ∧ a.toNat < (c.r rax).toNat + 32 + bs.length := by
    have := a.isLt
    simp only [row, BitVec.toNat_sub, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl] at h; omega
  -- Where it is, and how long.
  have looks (a : Word) (h : asChip.Looks (c, m) findText a) : row (c.r rax + 8) 8 a := by
    simp only [findText, Chip.Looks] at h
    rcases h with h | h | h | h | h | h | h | h
    · exact h.elim
    · exact h
    all_goals exact h.elim
  have stores (a : Word) (h : asChip.Stores (c, m) findText a) : False := by
    simp only [findText, Chip.Stores] at h
    rcases h with h | h | h | h | h | h | h | h <;> exact h.elim
  have goes := onward_goes (is := findText) (by intro i h; simp only [findText, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) (c, m)
  obtain ⟨p₁, l₁⟩ := go_on onLinux K.room (c := c) goes K.at_.find (Nat.one_dvd _) r.loaded r.pc (fun a h => .inl (mine a (eight a (looks a h)).1 (eight a (looks a h)).2)) fun a h => (stores a h).elim
  have p₁ := p₁.alone rfl
  have pc₁ := Chip.run_pc goes
  have mem₁ : (asChip.run (c, m) findText).2 = m := rfl
  have size_ : wordAt m (c.r rax + 8) = BitVec.ofNat 64 (bs.length + 1) := by
    rw [word_in there fun a h => boxes a (eight a h).1 (eight a h).2, ← size, Piece.num]
    congr 1
  have dx₁ : (asChip.run (c, m) findText).1.r rdx = BitVec.ofNat 64 bs.length := by
    show wordAt m (c.r rax + 8) - 1 = _
    rw [size_, BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..
  have si₁ : (asChip.run (c, m) findText).1.r rsi = c.r rax + 32 := rfl
  have e₁ : (asChip.run (c, m) findText).1.r r8 = 1 := rfl
  have t₁ : (asChip.run (c, m) findText).1.r 13 = c.r rax := rfl
  have a₁ : (asChip.run (c, m) findText).1.r rsp = c.r rsp := rfl
  have b₁ : (asChip.run (c, m) findText).1.r rbx = c.r rbx := rfl
  have n₁ : (asChip.run (c, m) findText).1.r 12 = c.r 12 := rfl
  have fl₁ : (asChip.run (c, m) findText).1.flags = .ofSub ((asChip.run (c, m) findText).1.r rdx) 0 := rfl
  have r₁ : Ready whole 120 (asChip.run (c, m) findText).1 m := ⟨by rw [show (asChip.run (c, m) findText).1.pc = _ from pc₁, show asChip.pc (c, m).1 = _ from r.pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl, l₁⟩
  have p₁ : Path linux (row codeAt whole.length) (owned N S) lent (c, m) ((asChip.run (c, m) findText).1, m) := p₁
  rw [dx₁] at fl₁
  generalize (asChip.run (c, m) findText).1 = c₁ at *
  have marks : (Act.print text).marks = (bs.map UInt8.toBitVec).map .byte := by rw [Act.marks, asBytes, hbs]
  -- Is there anything to print?
  have zero : c₁.flags.zero = some (decide (bs.length = 0)) := by
    rw [fl₁, Flags.ofSub]
    refine congrArg some (decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]; rfl⟩)
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; simp at this; omega
  obtain ⟨p₂, l₂⟩ := one_of onLinux K.room (i := Instr.jne 5) (c := c₁) (m := m) K.at_.some_ (Nat.one_dvd _) r₁.loaded r₁.pc (by show c₁.flags.zero ≠ none; rw [zero]; nofun) (fun a h => h.elim) fun a h => h.elim
  have p₂ := p₂.alone rfl
  have sets (c c' : Core) : onLinux.set c c' = c' := rfl
  have gets (c : Core) : onLinux.get c = c := rfl
  simp only [sets, gets] at p₂ l₂
  by_cases none_ : bs.length = 0
  · have stay : (c₁.exec m (.jne 5)) = ({ c₁ with pc := c₁.pc + 6 }, m) := by simp only [Core.exec, zero, none_]; rfl
    simp only [stay] at p₂ l₂
    obtain ⟨p₃, l₃⟩ := one_of onLinux K.room (i := Instr.jmp 41) (c := { c₁ with pc := c₁.pc + 6 }) (m := m) K.at_.none_ (Nat.one_dvd _) l₂ (further_on r₁.pc 6) trivial (fun a h => h.elim) fun a h => h.elim
    have p₃ := p₃.alone rfl
    have over : (Core.exec { c₁ with pc := c₁.pc + 6 } m (.jmp 41)) = ({ c₁ with pc := c₁.pc + 6 + 5 + 41 }, m) := rfl
    simp only [sets, gets, over] at p₃ l₃
    rw [marks, List.eq_nil_of_length_eq_zero none_]
    exact .path (p₁.trans (p₂.trans p₃)) ⟨_, _, rfl, ⟨further_on (further_on (further_on r₁.pc 6) 5) 41, l₃⟩, t₁, a₁, b₁, n₁⟩
  · have jump : (c₁.exec m (.jne 5)) = ({ c₁ with pc := c₁.pc + 6 + 5 }, m) := by simp only [Core.exec, zero, none_]; rfl
    simp only [jump] at p₂ l₂
    have r₂ : Ready whole 131 { c₁ with pc := c₁.pc + 6 + 5 } m := ⟨further_on (further_on r₁.pc 6) 5, l₂⟩
    have w := writes_all K.room K.at_.write K.at_.quit (by rintro _ rfl; exact further_on rfl 103) bs.length (bs.map UInt8.toBitVec) { c₁ with pc := c₁.pc + 6 + 5 } m replies (by simp) (by omega) few r₂ dx₁ e₁
      (by
        show bytesAt m (c₁.r rsi) _ = _
        rw [si₁]
        apply List.ext_getElem (by simp [bytesAt])
        intro i h₁ h₂
        have hi : i < bs.length := by simpa [bytesAt] using h₁
        simp only [bytesAt, List.getElem_map, List.getElem_range]
        rw [← there _ _ (bytes i hi)]
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (32 : Word).toNat = 32 from rfl]; omega)
      (fun a h => by
        have h : row (c₁.r rsi) bs.length a := h
        have := a.isLt
        rw [si₁] at h
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, show (32 : Word).toNat = 32 from rfl] at h
        exact mine a (by omega) (by omega))
    rw [marks]
    refine Leads.quietly (.path (p₁.trans p₂) (Q := fun t => t = (⟨{ c₁ with pc := c₁.pc + 6 + 5 }, replies, false⟩, m)) rfl) ?_
    rintro _ rfl
    rcases w with ⟨es, t, p, e, no, c', r', is, ready, o⟩ | h
    · exact .inl ⟨es, t, p, e, no, c', r', is, ready, (o 13 (by decide)).trans t₁, (o rsp (by decide)).trans a₁, (o rbx (by decide)).trans b₁, (o 12 (by decide)).trans n₁⟩
    · exact .inr h

/-- **English:** nobody needs the text any more. -/
theorem drops_text {text : String} {w : Word} {x : σ} {left : Nat} {c : Core} {m : Mem 64} (r : Ready whole 172 c m) (sp : c.r rsp = top N S) (has : Pooled N [.value (c.r 13) (made text), .value w (made x)] left m) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole 186 c' m' ∧ Pooled N [.value w (made x)] left m' ∧ ∀ q ∈ ours, c'.r q = c.r q := by
  obtain ⟨P, inside, there, fine, enough⟩ := has
  obtain ⟨p₁, r₁⟩ := go_through K.room K.at_.text r (by intro i h; simp only [dropText, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [dropText, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have di₁ : (asChip.run (c, m) dropText).1.r rdi = desk := rfl
  have si₁ : (asChip.run (c, m) dropText).1.r rsi = c.r 13 := rfl
  have o₁ : ∀ q ∈ ours, (asChip.run (c, m) dropText).1.r q = c.r q := by intro q hq; simp only [ours, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl
  have r₁ : Ready whole 181 (asChip.run (c, m) dropText).1 m := r₁
  generalize (asChip.run (c, m) dropText).1 = c₁ at *
  have ok : Fine leanCounts desk P.bytes.out (.value (c.r 13) (Erased.mk (made text)).out :: (Erased.mk [Holder.value w (made x)]).out) ∧ (Erased.mk left).out ≤ P.bytes.out.left desk := by simp only [Erased.out_mk]; exact ⟨fine, enough⟩
  have gone := leanCounts.letGo.compiled desk (c.r 13) (.mk (made text)) (.mk left) (.mk [.value w (made x)]) P ok
  have what := (leanCounts.letGo desk (c.r 13) (.mk (made text)) (.mk left) (.mk [.value w (made x)]) P ok).2
  generalize leanCounts.letGo desk (c.r 13) (.mk (made text)) (.mk left) (.mk [.value w (made x)]) P ok = y at gone what
  simp only [Erased.out_mk] at what
  have K2 := K.away.2.1; have D := K.deep
  obtain ⟨c₂, m₂, p₂, r₂, h₂, o₂⟩ := call_pool K.room K.small K.short gone (by omega) (pool_memory₃ ..) rfl inside there r₁ ((o₁ _ (by decide)).trans sp)
    (fun i hi => match i, hi with | 0, _ => congrArg some di₁ | 1, _ => congrArg some si₁) K.at_.drop K.dropAt (by omega) rfl
  exact ⟨c₂, m₂, p₁.trans p₂, r₂, ⟨y.1, fun a h => inside a (by have := gone.yours a h; rwa [pool_memory₃] at this), h₂.memory, what.fine, what.left⟩, fun q hq => (o₂ q hq).trans (o₁ q hq)⟩

/-- **English:** make the next thing, and count one down. -/
theorem goes_on {x : σ} {left n : Nat} {c : Core} {m : Mem 64} (r : Ready whole 219 c m) (sp : c.r rsp = top N S) (has : Pooled N [.value (c.r rbx) (made x)] (forNext x + left) m) (cx : c.r 12 = BitVec.ofNat 64 (n + 1)) (few : n + 1 < 2 ^ 32) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole 243 c' m' ∧ Pooled N [.value (c'.r rbx) (made (next x))] left m' ∧ c'.r rsp = top N S ∧
      c'.r 12 = BitVec.ofNat 64 n ∧ c'.flags.zero = some (decide (n = 0)) := by
  obtain ⟨P, inside, there, fine, enough⟩ := has
  obtain ⟨c₁, p₁, r₁, di₁, si₁, o₁⟩ := with_it K K.at_.it₃ r
  have K4 := K.away.2.2.2; have D := K.deep
  obtain ⟨c₂, m₂, p₂, r₂, h₂, o₂⟩ := call_makes (left := left) K.room K.small K.short (K.nexts x (c.r rbx) [] P fine) (by omega) (pool_memory₃ ..) rfl inside enough there r₁ ((o₁ _ (by decide)).trans sp)
    (fun i hi => match i, hi with | 0, _ => congrArg some di₁ | 1, _ => congrArg some si₁) K.at_.next K.nextAt (by omega)
  obtain ⟨p₃, r₃⟩ := go_through K.room K.at_.less r₂ (by intro i h; simp only [oneLess, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [oneLess, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have cx₂ : c₂.r 12 = BitVec.ofNat 64 (n + 1) := (o₂ _ (by decide)).trans ((o₁ _ (by decide)).trans cx)
  have bx₃ : (asChip.run (c₂, m₂) oneLess).1.r rbx = c₂.r rax := rfl
  have cx₃ : (asChip.run (c₂, m₂) oneLess).1.r 12 = c₂.r 12 - 1 := rfl
  have sp₃ : (asChip.run (c₂, m₂) oneLess).1.r rsp = c₂.r rsp := rfl
  have fl₃ : (asChip.run (c₂, m₂) oneLess).1.flags = .ofSub (c₂.r 12) 1 := rfl
  refine ⟨_, m₂, (p₁.trans p₂).trans p₃, r₃, by rw [bx₃]; exact h₂, sp₃.trans ((o₂ _ (by decide)).trans ((o₁ _ (by decide)).trans sp)), ?_, ?_⟩
  · rw [cx₃, cx₂, BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..
  · rw [fl₃, cx₂, Flags.ofSub]
    refine congrArg some (decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]; rfl⟩)
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl] at this; omega

/-- **English:** around and around, until no pictures are left, and then it quits. -/
theorem goes_around : ∀ (n : Nat) (x : σ) (c : Core) (m : Mem 64) (replies : Nat → Reply), n + 1 < 2 ^ 32 → Ready whole 52 c m → c.r rsp = top N S → c.r 12 = BitVec.ofNat 64 (n + 1) →
    Pooled N [.value (c.r rbx) (made x)] (reelRoom next forLook forNext (n + 1) x) m →
    Leads (row codeAt whole.length) (owned N S) lent (⟨c, replies, false⟩, m) ((reel look next nanos (n + 1) x).flatMap Act.marks)
      fun t => ∃ u, Trail (row codeAt whole.length) (owned N S) lent t [.quit 0] u ∧ u.1.over = true := by
  -- Everything up to the question whether that was the last one.
  have once (n : Nat) (x : σ) (c : Core) (m : Mem 64) (replies : Nat → Reply) (few : n + 1 < 2 ^ 32) (r : Ready whole 52 c m) (sp : c.r rsp = top N S) (cx : c.r 12 = BitVec.ofNat 64 (n + 1))
      (has : Pooled N [.value (c.r rbx) (made x)] (reelRoom next forLook forNext (n + 1) x) m) :
      Leads (row codeAt whole.length) (owned N S) lent (⟨c, replies, false⟩, m) ((Act.print (look x)).marks ++ [.waited nanos])
        fun t => ∃ c' r' m', t = (⟨c', r', false⟩, m') ∧ Ready whole 243 c' m' ∧ Pooled N [.value (c'.r rbx) (made (next x))] (reelRoom next forLook forNext n (next x)) m' ∧ c'.r rsp = top N S ∧
          c'.r 12 = BitVec.ofNat 64 n ∧ c'.flags.zero = some (decide (n = 0)) := by
    obtain ⟨c₁, m₁, p₁, r₁, h₁, o₁⟩ := looks_at K (left := forNext x + reelRoom next forLook forNext n (next x)) r sp (by rw [reelRoom, Nat.add_assoc] at has; exact has)
    refine Leads.quietly (.path p₁ (Q := fun t => t = (⟨c₁, replies, false⟩, m₁)) rfl) ?_
    rintro _ rfl
    refine (shows_text K r₁ h₁ replies).next ?_
    rintro _ ⟨c₂, replies₂, rfl, r₂, t₂, sp₂, bx₂, cx₂⟩
    rw [← t₂] at h₁
    obtain ⟨c₃, m₃, p₃, r₃, h₃, o₃⟩ := drops_text K r₂ (sp₂.trans ((o₁ _ (by decide)).trans sp)) h₁
    refine Leads.quietly (.path p₃ (Q := fun t => t = (⟨c₃, replies₂, false⟩, m₃)) rfl) ?_
    rintro _ rfl
    refine (List.append_nil [Mark.waited nanos]) ▸ (waits K.room K.at_ K.time r₃ replies₂).next ?_
    rintro _ ⟨c₄, replies₄, rfl, r₄, o₄⟩
    have back {q : Reg} (hq : q ∈ ours) (e : c₂.r q = c₁.r q) : c₄.r q = c.r q := (o₄ q hq).trans ((o₃ q hq).trans (e.trans (o₁ q hq)))
    rw [← back (q := rbx) (by decide) bx₂] at h₃
    obtain ⟨c₅, m₅, p₅, r₅, h₅, sp₅, cx₅, z₅⟩ := goes_on K r₄ ((back (by decide) sp₂).trans sp) h₃ ((back (by decide) cx₂).trans cx) few
    exact .path p₅ ⟨_, _, _, rfl, r₅, h₅, sp₅, cx₅, z₅⟩
  have sets (c c' : Core) : onLinux.set c c' = c' := rfl
  have gets (c : Core) : onLinux.get c = c := rfl
  intro n
  induction n with
  | zero =>
    intro x c m replies few r sp cx has
    rw [show (reel look next nanos (0 + 1) x).flatMap Act.marks = ((Act.print (look x)).marks ++ [.waited nanos]) ++ [] by simp [reel, Act.marks]]
    refine (once 0 x c m replies few r sp cx has).next ?_
    rintro _ ⟨c', r', m', rfl, r₁, -, -, -, z⟩
    obtain ⟨p₂, l₂⟩ := one_of onLinux K.room (i := Instr.jne (-197)) (c := c') (m := m') K.at_.again (Nat.one_dvd _) r₁.loaded r₁.pc (by show c'.flags.zero ≠ none; rw [z]; nofun) (fun a h => h.elim) fun a h => h.elim
    have p₂ := p₂.alone rfl
    have stay : (c'.exec m' (.jne (-197))) = ({ c' with pc := c'.pc + 6 }, m') := by simp only [Core.exec, z]; rfl
    simp only [sets, gets, stay] at p₂ l₂
    exact .path p₂ (quits K.room K.at_.good ⟨further_on r₁.pc 6, l₂⟩ r')
  | succ n ih =>
    intro x c m replies few r sp cx has
    rw [show (reel look next nanos (n + 1 + 1) x).flatMap Act.marks = ((Act.print (look x)).marks ++ [.waited nanos]) ++ (reel look next nanos (n + 1) (next x)).flatMap Act.marks by
      rw [reel, List.flatMap_cons, List.flatMap_cons, List.append_assoc]; rfl]
    refine (once (n + 1) x c m replies few r sp cx has).next ?_
    rintro _ ⟨c', r', m', rfl, r₁, h₁, sp₁, cx₁, z⟩
    obtain ⟨p₂, l₂⟩ := one_of onLinux K.room (i := Instr.jne (-197)) (c := c') (m := m') K.at_.again (Nat.one_dvd _) r₁.loaded r₁.pc (by show c'.flags.zero ≠ none; rw [z]; nofun) (fun a h => h.elim) fun a h => h.elim
    have p₂ := p₂.alone rfl
    have z : c'.flags.zero = some false := z.trans (by simp)
    have jump : (c'.exec m' (.jne (-197))) = ({ c' with pc := c'.pc + 6 + (-197) }, m') := by simp only [Core.exec, z]; rfl
    simp only [sets, gets, jump] at p₂ l₂
    have r₂ : Ready whole 52 { c' with pc := c'.pc + 6 + (-197) } m' := ⟨by
      show c'.pc + 6 + (-197) = _
      rw [r₁.pc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (codeAt + ·) (by decide), l₂⟩
    refine Leads.quietly (.path p₂ (Q := fun t => t = (⟨{ c' with pc := c'.pc + 6 + (-197) }, r', false⟩, m')) rfl) ?_
    rintro _ rfl
    exact ih (next x) _ m' r' (by omega) r₂ sp₁ cx₁ h₁
end

/-! ## The whole program -/

/-- How much stack the program brings along, if none of its functions needs more than `k` boxes. It's a multiple of 16, as the rules for calls want it. -/
def stackFor (k : Nat) : Nat := 16 * ((max k 160 + 23) / 16)

/-- The program: the code in front, the two functions of the pool that it needs, and its own three. `N` is how big the pool is. -/
def picturesCode (codeFirst codeLook codeNext : List Byte) (k N count nanos : Nat) : List Byte :=
  let toDrop := 293 + leanCounts.share.code.length
  let toFirst := toDrop + leanCounts.letGo.code.length
  let toLook := toFirst + codeFirst.length
  goAround N (stackFor k) count nanos 293 toDrop toFirst toLook (toLook + codeLook.length) ++ (leanCounts.share.code ++ (leanCounts.letGo.code ++ (codeFirst ++ (codeLook ++ codeNext))))

def picturesFile (codeFirst codeLook codeNext : List Byte) (k N count nanos : Nat) : List Byte := file (picturesCode codeFirst codeLook codeNext k N count nanos) (N + stackFor k)

theorem goAround_length (N S count nanos a b c d e : Nat) : (goAround N S count nanos a b c d e).length = 293 := by
  have five (off to : Nat) : (callTo off to).length = 5 := rfl
  rw [goAround]
  simp only [List.length_append, five, show (assemble (openUp N S)).length = 38 from rfl, show (assemble (keepFirst count)).length = 9 from rfl, show (assemble withIt).length = 9 from rfl,
    show (assemble findText).length = 40 from rfl, show (Instr.jne 5).bytes.length = 6 from rfl, show (Instr.jmp 41).bytes.length = 5 from rfl, show (writeAll 103).length = 41 from rfl,
    show (assemble dropText).length = 9 from rfl, show (assemble askToWait).length = 18 from rfl, show syscall.length = 2 from rfl, show (assemble [.cmpNum rax 0]).length = 7 from rfl,
    show (Instr.jne 44).bytes.length = 6 from rfl, show (assemble oneLess).length = 10 from rfl, show (Instr.jne (-197)).bytes.length = 6 from rfl, show (assemble (askToQuit 0)).length = 12 from rfl,
    show (assemble (askToQuit 1)).length = 12 from rfl, show (waitTime nanos).length = 16 from rfl]

/-- **English:** the first six instructions make a pool that nobody has anything of. -/
theorem opens (room : Room whole codeAt (owned N S) lent) (small : N + S ≤ 2 ^ 31 + 2 ^ 30) (n16 : N % 16 = 0) (long : 4096 ≤ N) (sits : Sits whole (assemble (openUp N S)) 0) {c : Core} {m : Mem 64} (r : Ready whole 0 c m)
    (zeros : ∀ a, owned N S a → m a = 0) :
    ∃ c' m', Path linux (row codeAt whole.length) (owned N S) lent (c, m) (c', m') ∧ Ready whole 38 c' m' ∧ Pooled N [] (N - 4096) m' ∧ c'.r rsp = top N S ∧ c'.r rdi = desk := by
  have small' : N + S ≤ 2 ^ 32 := by omega
  have num32 (v : Nat) (h : v < 2 ^ 32) : (BitVec.ofNat 32 v).setWidth 64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have inRow (a : Word) (h : row desk 8 a ∨ row (desk + 8) 8 a) : owned N S a := by
    refine (owned_iff small' a).2 ?_
    have := a.isLt
    simp only [row, BitVec.toNat_sub, BitVec.toNat_add, show desk.toNat = memoryAt from rfl, show (8 : Word).toNat = 8 from rfl] at h; simp only [memoryAt] at *; omega
  have stores (a : Word) (h : asChip.Stores (c, m) (openUp N S) a) : row desk 8 a ∨ row (desk + 8) 8 a := by
    simp only [openUp, Chip.Stores] at h
    rcases h with h | h | h | h | h | h | h
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact .inl h
    · exact h.elim
    · exact .inr h
    · exact h.elim
  have looks (a : Word) (h : asChip.Looks (c, m) (openUp N S) a) : False := by
    simp only [openUp, Chip.Looks] at h
    rcases h with h | h | h | h | h | h | h <;> exact h.elim
  have goes := onward_goes (is := openUp N S) (by intro i h; simp only [openUp, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) (c, m)
  obtain ⟨p₁, l₁⟩ := go_on onLinux room (c := c) goes sits (Nat.one_dvd _) r.loaded r.pc (fun a h => (looks a h).elim) fun a h => inRow a (stores a h)
  have p₁ := p₁.alone rfl
  have pc₁ := Chip.run_pc goes
  have mem₁ : (asChip.run (c, m) (openUp N S)).2 = putWord (putWord m desk ((BitVec.ofNat 32 (memoryAt + 4096)).setWidth 64)) (desk + 8) ((BitVec.ofNat 32 (memoryAt + N)).setWidth 64) := rfl
  have sp₁ : (asChip.run (c, m) (openUp N S)).1.r rsp = (BitVec.ofNat 32 (memoryAt + (N + S))).setWidth 64 := rfl
  have di₁ : (asChip.run (c, m) (openUp N S)).1.r rdi = desk := rfl
  rw [num32 _ (by simp only [memoryAt]; omega), num32 _ (by simp only [memoryAt]; omega)] at mem₁
  rw [num32 _ (by simp only [memoryAt]; omega)] at sp₁
  have r₁ : Ready whole 38 (asChip.run (c, m) (openUp N S)).1 (asChip.run (c, m) (openUp N S)).2 :=
    ⟨by rw [show (asChip.run (c, m) (openUp N S)).1.pc = _ from pc₁, show asChip.pc (c, m).1 = _ from r.pc, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl, l₁⟩
  have p₁ : Path linux (row codeAt whole.length) (owned N S) lent (c, m) ((asChip.run (c, m) (openUp N S)).1, (asChip.run (c, m) (openUp N S)).2) := p₁
  refine ⟨_, _, p₁, r₁, ?_, sp₁, di₁⟩
  rw [mem₁]
  generalize hm : putWord (putWord m desk (BitVec.ofNat 64 (memoryAt + 4096))) (desk + 8) (BitVec.ofNat 64 (memoryAt + N)) = m'
  -- The pool is what's there now.
  obtain ⟨P, hP⟩ : ∃ P : Pool, P.bytes.out = fun a => if (a - desk).toNat < N then some (m' a) else none := by
    refine ⟨?P, ?_⟩
    case P =>
      constructor
      case bytes => exact .mk fun a => if (a - desk).toNat < N then some (m' a) else none
      case own => constructor
    exact Erased.out_mk _
  have has (a : Word) : P.bytes.out.Has a ↔ row desk N a := by rw [hP, Piece.Has, row]; split <;> simp_all
  have there : P.bytes.out.In m' := by
    intro a v h; rw [hP] at h; by_cases h' : (a - desk).toNat < N <;> simp only [h', ite_true, ite_false, Option.some.injEq, reduceCtorEq] at h
    exact h
  have poolIs (a : Word) : row desk N a ↔ memoryAt ≤ a.toNat ∧ a.toNat < memoryAt + N := by
    have := a.isLt
    simp only [row, BitVec.toNat_sub, show desk.toNat = memoryAt from rfl]; simp only [memoryAt] at *; omega
  have num (s : Nat) (h : s + 8 ≤ N) : P.bytes.out.num (desk.toNat + s) = wordAt m' (desk + BitVec.ofNat 64 s) := by
    have e : desk + BitVec.ofNat 64 s = BitVec.ofNat 64 (desk.toNat + s) := by rw [BitVec.ofNat_add]; rfl
    rw [Piece.num, ← e]
    refine (word_in there fun a ha => (has a).2 ((poolIs a).2 ?_)).symm
    have := a.isLt
    simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show desk.toNat = memoryAt from rfl] at ha; simp only [memoryAt] at *; omega
  have second : wordAt m' (desk + 8) = BitVec.ofNat 64 (memoryAt + N) := by rw [← hm]; exact wordAt_putWord ..
  have firstOne : wordAt m' desk = BitVec.ofNat 64 (memoryAt + 4096) := by
    rw [← hm]
    refine (wordAt_same fun b hb => ite_eq_right ?_).trans (wordAt_putWord m desk _)
    have := b.isLt
    simp only [row, BitVec.toNat_sub, BitVec.toNat_add, show desk.toNat = memoryAt from rfl, show (8 : Word).toNat = 8 from rfl] at *; simp only [memoryAt] at *; omega
  have start := Fine.start (C := leanCounts) (desk := desk) (c := P.bytes.out) (n := N) (by decide) (by decide) (by decide) (by omega) long (by rw [show desk.toNat = memoryAt from rfl]; simp only [memoryAt]; omega)
    (fun y => by rw [has, poolIs, Tile.Has]; rfl)
    (by have := num 0 (by omega); rw [Nat.add_zero, BitVec.add_zero, firstOne] at this; rw [this, BitVec.ofNat_add]; rfl)
    (by rw [num 8 (by omega), show BitVec.ofNat 64 8 = (8 : Word) from rfl, second, BitVec.ofNat_add])
    (fun s s8 lo hi => by
      have hi : s < 4096 := hi
      rw [num s (by omega)]
      refine wordAt_is fun b hb => ?_
      have := b.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, show desk.toNat = memoryAt from rfl] at hb
      have zero : m b = 0 := zeros b ((owned_iff small' b).2 (by simp only [memoryAt] at *; omega))
      rw [← hm]
      simp only [putWord, BitVec.toNat_sub, BitVec.toNat_add, show desk.toNat = memoryAt from rfl, show (8 : Word).toNat = 8 from rfl]
      rw [ite_eq_right (by simp only [memoryAt] at *; omega), ite_eq_right (by simp only [memoryAt] at *; omega), zero]
      apply BitVec.eq_of_toNat_eq; simp)
  exact ⟨P, fun a h => (has a).1 h, there, Fine.less (R := [.forGood (fun _ => False) N]) (R' := []) rfl rfl ⟨nofun, Nat.zero_le _, Nat.zero_le _, fun ⟨_, h, k⟩ => by cases List.mem_singleton.1 h; cases k⟩ (fun _ _ h => nomatch h) start.1, by rw [start.2]; exact Nat.le_refl _⟩

/-- **Math:** let the three pieces of code come back with first, look(x) and next(x) for every x. If 4096 + room ≤ N, where room is what the first thing, all pictures and all steps can take, then the file
plays reel(look, next, nanos, count, first).

**English:** put three compiled functions in a program, and the program shows one picture after the other, with a wait after each. There's enough memory if the pool is big enough, and that's up to
whoever makes the program to show.

**Extra:** Lean doesn't show one picture after the other, so this isn't the theorem for it. But it takes a step that Lean needs too, from proofs about functions to a proof about a whole file.

**If:**
- `firsts`: the first code comes back with the first thing to show, or with no room.
- `looks`: the second code comes back with the text for a thing, whichever thing it gets.
- `nexts`: the third code comes back with the next thing.
- `deep`: none of the three needs more than `k` boxes of stack, and `k` isn't huge.
- `some_`: there's at least one picture, and their number fits in 32 bits.
- `time`: the wait after a picture fits in a number that Linux takes.
- `pool`: the pool is made of whole pieces of 16 boxes, and it isn't larger than 2 GB.
- `short`: each of the three pieces of code is shorter than 16 MB. So every jump and every call gets where it has to go.
- `enough`: the pool has room for the first thing, for all pictures and for all steps.

**Proof:** a proof for each of the three functions, from `compile_def`. And enough memory for all of them, which whoever makes the program has to show.
- `S1`, `shareLength`, `dropLength`, `total`, `small`: all the sizes are small enough.
  Why: we know how long each piece is, and `omega` adds them up. The two functions that share a value and let go of it are always the same, so Lean counts their bytes.
- `is`, `flen`: the file says what we meant.
  Why: our description of Linux says how it reads a file: this part goes there, that much memory comes with it, and the program starts here. Reading our file that way gives our code, zeros for the
  memory, and a start at the first instruction.
- `codeIs`, `fileIs`, `room`: the code, the memory and the rest of the file don't get in each other's way.
  Why: the file says where each of them begins and how long it is. So whether two of them share a box is a question about four numbers.
- `parts`, `begin_, parts`, `shareSits, parts`, `dropSits, parts`, `firstSits, parts`, `lookSits, nextSits`, `at_`: each piece of code is at its place in the file.
  Why: we made the file by putting them one after the other. Each one begins where the one in front of it ends.
- `K`: so everything is there that the loop needs.
  Why: that's a list, and each line on it is a condition of this theorem or one of the steps so far.
- `run`: from the first instruction on, the program does what it should, and it gets to the end.
  Why: Linux puts the core at the first instruction and leaves the rest of the memory empty. The steps below begin there, each one where the last one ended.
- `X86.opens`: the first instructions get the memory ready.
  Why: all of it is zeros at the start. They write two numbers at the front, and then it's a pool that's in order, with nothing in it.
- `X86.call_makes`: the first function makes the first thing to show.
  Why: its proof says that it comes back with the right value or with no room, and there's enough room.
- `X86.Reel`: once around: make the text, show it, let go of it, wait, and go on to the next thing.
  Why: each piece has its own proof, and they fit together, because each one ends where the next one starts. Showing and waiting are up to Linux. If it takes only a part of the text, the code asks
  again for the rest.
- `X86.goes_around`: go around as often as there are pictures.
  Why: one turn shows one picture and leaves one less to go, with enough memory for the rest. If it's right for some number of pictures, it's right for one more.
- `X86.Trail`: if Linux says no, stop.
  Why: Linux may refuse to show something. Then the program quits right away and says that it failed. What came out until then is right.
- `ownsIs`, `lentIs`: the program only gets to use the memory and to look at the file.
  Why: that's what the file asks Linux for. The memory is the only part of it that anybody may write to.
- `ends`: at the end, it quits.
  Why: no picture is left, so the last instructions ask Linux to end the program.
- `safe`: at every moment until then, it's allowed to do what it does.
  Why: each step of the run says which boxes it touches, and all of them are in its own memory or in the file.
- `stays`: and it's always at one of its own instructions.
  Why: each step says that too. So the program never runs into bytes that aren't code.

It covers every instruction in the file, from the first one to the last. What Linux does with a file, with a text and with a wait is our description of it. Writing the file to the disk isn't part of
the proof either. -/
theorem plays_pictures {σ : Type} [MadeOf σ] {first : σ} {look : σ → String} {next : σ → σ} {codeFirst codeLook codeNext : List Byte} {forFirst : Nat} {forLook forNext : σ → Nat} {k₁ k₂ k₃ k N count nanos : Nat}
    (firsts : ∀ (desk : Word) others (P : Pool), Fine leanCounts desk P.bytes.out others → Makes linux codeFirst leanCounts desk (desk, P) first others P forFirst k₁)
    (looks : ∀ x (desk w : Word) others (P : Pool), Fine leanCounts desk P.bytes.out (.value w (made x) :: others) → Makes linux codeLook leanCounts desk (desk, w, P) (look x) others P (forLook x) k₂)
    (nexts : ∀ x (desk w : Word) others (P : Pool), Fine leanCounts desk P.bytes.out (.value w (made x) :: others) → Makes linux codeNext leanCounts desk (desk, w, P) (next x) others P (forNext x) k₃)
    (deep : k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k ∧ k ≤ 2 ^ 29) (some_ : 0 < count ∧ count < 2 ^ 32) (time : nanos < 2 ^ 63) (pool : N % 16 = 0 ∧ N ≤ 2 ^ 31)
    (short : codeFirst.length < 2 ^ 24 ∧ codeLook.length < 2 ^ 24 ∧ codeNext.length < 2 ^ 24) (enough : 4096 + forFirst + reelRoom next forLook forNext count first ≤ N) :
    Plays (picturesFile codeFirst codeLook codeNext k N count nanos) (reel look next nanos count first) := by
  obtain ⟨whole, hw⟩ : ∃ whole, whole = picturesCode codeFirst codeLook codeNext k N count nanos := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = stackFor k := ⟨_, rfl⟩
  have S1 : k + 8 ≤ S ∧ 168 ≤ S ∧ S ≤ 2 ^ 30 := by simp only [stackFor] at hS; omega
  have shareLength : leanCounts.share.code.length < 2 ^ 20 := by decide +kernel
  have dropLength : leanCounts.letGo.code.length < 2 ^ 20 := by decide +kernel
  have total : whole.length = 293 + (leanCounts.share.code.length + (leanCounts.letGo.code.length + (codeFirst.length + (codeLook.length + codeNext.length)))) := by
    rw [hw, picturesCode]; simp only [List.length_append, goAround_length]
  have is : loads (picturesFile codeFirst codeLook codeNext k N count nanos) = some ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole (N + S), false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate (N + S) 0, true⟩]⟩ := by
    rw [picturesFile, ← hw, ← hS]; exact loads_file whole (N + S) (by simp only [front]; omega) (by omega) (by omega)
  let lent : Word → Prop := row (BitVec.ofNat 64 fileAt) (file whole (N + S)).length
  have flen : (file whole (N + S)).length = 232 + whole.length := file_length ..
  have small : N + S ≤ 2 ^ 32 := by omega
  have codeIs (a : Word) : row codeAt whole.length a ↔ fileAt + 232 ≤ a.toNat ∧ a.toNat < fileAt + 232 + whole.length := by
    have := a.isLt
    simp only [row, BitVec.toNat_sub, show codeAt.toNat = fileAt + 232 from rfl]; simp only [fileAt]; omega
  have fileIs (a : Word) : lent a ↔ fileAt ≤ a.toNat ∧ a.toNat < fileAt + (232 + whole.length) := by
    have := a.isLt
    simp only [lent, flen, row, BitVec.toNat_sub, show (BitVec.ofNat 64 fileAt).toNat = fileAt from rfl]; simp only [fileAt]; omega
  have room : Room whole codeAt (owned N S) lent := by
    refine ⟨fun a h => (fileIs a).2 (by have := (codeIs a).1 h; omega), fun a h h' => ?_⟩
    have := (owned_iff small a).1 h; have := (codeIs a).1 h'
    simp only [memoryAt, fileAt] at *; omega
  -- What's where in the code.
  have parts : Sits whole whole 0 := ⟨[], [], by simp, rfl⟩
  have parts : Sits whole (picturesCode codeFirst codeLook codeNext k N count nanos) 0 := hw ▸ parts
  rw [picturesCode, ← hS] at parts
  obtain ⟨begin_, parts⟩ := parts.split
  obtain ⟨shareSits, parts⟩ := parts.split
  obtain ⟨dropSits, parts⟩ := parts.split
  obtain ⟨firstSits, parts⟩ := parts.split
  obtain ⟨lookSits, nextSits⟩ := parts.split
  simp only [goAround_length, Nat.zero_add] at shareSits dropSits firstSits lookSits nextSits
  have at_ := placed begin_
  have K := Reel.mk (σ := σ) room small (by omega) at_ shareSits dropSits lookSits nextSits (by omega) (by omega : 168 ≤ S ∧ k₂ + 8 ≤ S ∧ k₃ + 8 ≤ S) time (fun x w o P => looks x desk w o P) fun x w o P => nexts x desk w o P
  -- The run.
  have run : ∀ s, Starts ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole (N + S), false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate (N + S) 0, true⟩]⟩ s →
      ∃ es code t, Trail (row codeAt whole.length) (owned N S) lent s (es ++ [.quit code]) t ∧ t.1.over = true ∧
        (code = 0 ∧ seen es = (reel look next nanos count first).flatMap Act.marks ∧ .refused ∉ es ∨ code = 1 ∧ seen es <+: (reel look next nanos count first).flatMap Act.marks ∧ .refused ∈ es) := by
    rintro ⟨⟨c, replies, over⟩, m⟩ start_
    obtain rfl : over = false := start_.runs
    have r₀ : Ready whole 0 c m := by
      refine ⟨start_.begins.trans (BitVec.add_zero _).symm, fun k hk => ?_, fun a _ => start_.fresh a, Nat.one_dvd _⟩
      have at_ := start_.there _ (.head _) (232 + k) (by rw [flen]; omega)
      have at_ : m (BitVec.ofNat 64 fileAt + BitVec.ofNat 64 (232 + k)) = (file whole (N + S))[232 + k]'(by rw [flen]; omega) := at_
      rw [show codeAt + BitVec.ofNat 64 k = BitVec.ofNat 64 fileAt + BitVec.ofNat 64 (232 + k) by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, at_]
      have := file_code whole (N + S)
      have : ((file whole (N + S)).drop front)[k]? = whole[k]? := by rw [this]
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by rw [flen]; simp only [front]; omega)] at this
      exact Option.some.inj this
    have zeros (a : Word) (h : owned N S a) : m a = 0 := by
      obtain ⟨i, hi, rfl⟩ := of_row h
      have := start_.there _ (.tail _ (.head _)) i (by simpa using hi)
      simpa using this
    obtain ⟨c₁, m₁, p₁, r₁, h₁, sp₁, di₁⟩ := opens room (by omega) pool.1 (by omega) at_.openUp r₀ zeros
    obtain ⟨P, inside, there, fine, left⟩ := h₁
    obtain ⟨c₂, m₂, p₂, r₂, h₂, o₂⟩ := call_makes (left := reelRoom next forLook forNext count first) room small (by omega) (firsts desk [] P fine) (by omega) (pool_memory₂ ..) rfl inside (by omega) there r₁ sp₁
      (fun i hi => match i, hi with | 0, _ => congrArg some di₁) at_.first firstSits (by omega)
    obtain ⟨p₃, r₃⟩ := go_through room at_.keep r₂ (by intro i h; simp only [keepFirst, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
      (by intro i h; simp only [keepFirst, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have bx₃ : (asChip.run (c₂, m₂) (keepFirst count)).1.r rbx = c₂.r rax := rfl
    have cx₃ : (asChip.run (c₂, m₂) (keepFirst count)).1.r 12 = (BitVec.ofNat 32 count).setWidth 64 := rfl
    have sp₃ : (asChip.run (c₂, m₂) (keepFirst count)).1.r rsp = c₂.r rsp := rfl
    obtain ⟨n, rfl⟩ : ∃ n, count = n + 1 := ⟨count - 1, by omega⟩
    have go := goes_around K n first _ m₂ replies some_.2 r₃ (sp₃.trans ((o₂ _ (by decide)).trans sp₁))
      (cx₃.trans (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)) (by rw [bx₃]; exact h₂)
    have pre := (Trail.of_path (r := replies) (p₁.trans (p₂.trans p₃)))
    rcases go with ⟨es, t, p, e, no, u, last, over⟩ | ⟨es, t, p, over, e, no⟩
    · exact ⟨es, 0, u, pre.trans (p.trans last), over, .inl ⟨rfl, e, no⟩⟩
    · exact ⟨es, 1, t, pre.trans p, over, .inr ⟨rfl, e, no⟩⟩
  have ownsIs : Image.owns ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole (N + S), false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate (N + S) 0, true⟩]⟩ = owned N S := by
    funext a; simp [Image.owns, owned]
  have lentIs : Image.lent ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole (N + S), false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate (N + S) 0, true⟩]⟩ = lent := by
    funext a; simp [Image.lent, lent]
  refine ⟨⟨_, is⟩, fun i s is' start_ => ?_, fun i s is' start_ => ?_, fun i s is' start_ => ?_⟩ <;> cases is.symm.trans is' <;> obtain ⟨es, code, t, trail, over, went⟩ := run s start_
  · exact ⟨es, code, t, (trail.whole over).1, over, went⟩
  · rw [ownsIs, lentIs]; exact (trail.whole over).2.1
  · rw [lentIs]; exact fun u hu => ((trail.whole over).2.2 u hu).imp id (room.lends _)

end LeanLean.X86
