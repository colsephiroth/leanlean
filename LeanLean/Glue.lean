import LeanLean.Middle

/-! # Layer 5: small steps for the command

The command in `Compile.lean` puts the proof for each function together out of these. Each one says what some part of the middle means, in the way that Lean
says it: that a sum of registers is `x + y`, or that comparing two registers answers `i < b.size`. Nobody has to read this file to know what the compiler promises.
Nothing in it is about a particular chip. -/

namespace LeanLean.Compile

variable {bits : Nat}

variable {xs : List Word} {gs : List (Got bits)} {a b : Num}

/-! ## Numbers -/

theorem arg_is (i : Nat) (w : Word) (h : xs[i]? = some w) : (Num.arg i).eval xs gs = w := by rw [Num.eval, h]; rfl
theorem word_is (k : Nat) (w : Word) (h : (gs[k]?.getD default).value = .word w) : (Num.got k).eval xs gs = w := by rw [Num.eval, h]; rfl
theorem byte_is (k : Nat) (v : UInt8) (h : (gs[k]?.getD default).value = .byte v.toBitVec) : (Num.got k).eval xs gs = v.toBitVec.setWidth 64 := by rw [Num.eval, h]; rfl
theorem lit_is (n : Nat) : (Num.lit n).eval xs gs = BitVec.ofNat 64 n := rfl
theorem add_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.add a b).eval xs gs = u + v := by rw [Num.eval, ha, hb]
theorem sub_is {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Num.sub a b).eval xs gs = u - v := by rw [Num.eval, ha, hb]

/-! A `Nat` is a register as long as it's below 2⁶⁴. Adding works anyway, because what doesn't fit is cut off on both sides. -/

theorem add_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) :
    (Num.add a b).eval xs gs = BitVec.ofNat 64 (m + n) := by rw [Num.eval, ha, hb, BitVec.ofNat_add]
theorem sub_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (h : n ≤ m) :
    (Num.sub a b).eval xs gs = BitVec.ofNat 64 (m - n) := by
  rw [Num.eval, ha, hb]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
theorem nat_back {m k : Nat} (h : k ≤ m) (ha : a.eval xs gs = BitVec.ofNat 64 m) : a.eval xs gs = BitVec.ofNat 64 (m - k + k) := by
  rw [Nat.sub_add_cancel h, ha]
theorem nat_of_word {w : Word} (h : a.eval xs gs = w) : a.eval xs gs = BitVec.ofNat 64 w.toNat := by rw [h]; simp
theorem nat_of_byte {v : UInt8} (h : a.eval xs gs = v.toBitVec.setWidth 64) : a.eval xs gs = BitVec.ofNat 64 v.toNat := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp

/-! Bytes. What's in a register can be more than the byte, as long as only the lowest eight bits get used. `byte` cuts the rest off. -/

theorem cut_is {v : UInt8} (h : a.low xs gs = v.toBitVec) : (Num.byte a).eval xs gs = v.toBitVec.setWidth 64 := by rw [Num.eval, Num.low_eval, h]
theorem low_clean {v : UInt8} (h : a.eval xs gs = v.toBitVec.setWidth 64) : a.low xs gs = v.toBitVec := by rw [← Num.low_eval, h]; simp
theorem low_word {w : UInt64} (h : a.eval xs gs = w.toBitVec) : a.low xs gs = w.toUInt8.toBitVec := by rw [← Num.low_eval, h]; simp
theorem low_lit (n : Nat) (v : UInt8) (h : BitVec.ofNat 8 n = v.toBitVec) : (Num.lit n).low xs gs = v.toBitVec := h
theorem low_add {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.add a b).low xs gs = (u + v).toBitVec := by
  rw [Num.low, ha, hb]; rfl
theorem low_sub {u v : UInt8} (ha : a.low xs gs = u.toBitVec) (hb : b.low xs gs = v.toBitVec) : (Num.sub a b).low xs gs = (u - v).toBitVec := by
  rw [Num.low, ha, hb]; rfl

/-! Places in memory. -/

/-- If the code works out the number `w`, then that's the address that it ends up at. -/
theorem place_is {p : Place} {w : Word} {at_ : Address bits} (h : p.number xs gs = w) (is : w.setWidth bits = at_) : p.eval xs gs = at_ := by rw [Place.eval, h, is]

/-- If an address has 64 bits, it's the number itself. -/
theorem same_width {w : Word} (h : a.eval xs gs = w) : a.eval xs gs = w.setWidth 64 := by rw [h, BitVec.setWidth_eq]

/-! Several numbers. -/

theorem none_are : ([] : List Num).map (·.eval xs gs) = [] := rfl
theorem more_are {as : List Num} {w : Word} {ws : List Word} (h : a.eval xs gs = w) (rest : as.map (·.eval xs gs) = ws) :
    (a :: as).map (·.eval xs gs) = w :: ws := by rw [List.map_cons, h, rest]

/-! ## Choices -/

theorem same_word {u v : Word} (ha : a.eval xs gs = u) (hb : b.eval xs gs = v) : (Cond.same a b).holds xs gs ↔ u = v := by rw [Cond.holds, ha, hb]

theorem same_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Cond.same a b).holds xs gs ↔ u = v :=
  (same_word ha hb).trans UInt64.toBitVec_inj
theorem below_u64 {u v : UInt64} (ha : a.eval xs gs = u.toBitVec) (hb : b.eval xs gs = v.toBitVec) : (Cond.below a b).holds xs gs ↔ u < v := by
  rw [Cond.holds, ha, hb]; exact UInt64.lt_iff_toNat_lt.symm

theorem same_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Cond.same a b).holds xs gs ↔ u = v := by
  refine (same_word ha hb).trans ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (BitVec.setWidth 8) h
  simpa [UInt8.toBitVec_inj] using this
theorem below_u8 {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Cond.below a b).holds xs gs ↔ u < v := by
  rw [Cond.holds, ha, hb, UInt8.lt_iff_toNat_lt]; simp

theorem same_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Cond.same a b).holds xs gs ↔ m = n := by
  refine (same_word ha hb).trans ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega
theorem below_nat {m n : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Cond.below a b).holds xs gs ↔ m < n := by
  rw [Cond.holds, ha, hb]; simp only [BitVec.toNat_ofNat]; omega

/-- A `Bool` is 1 or 0. So asking for it is asking whether it isn't 0. -/
theorem is_no {v : Bool} (h : a.eval xs gs = if v then 1 else 0) : (Cond.same a (.lit 0)).holds xs gs ↔ ¬ v = true := by
  rw [Cond.holds, h]; cases v <;> simp [Num.eval]

theorem yes_is : (Num.lit 1).eval xs gs = if true then 1 else 0 := rfl
theorem no_is : (Num.lit 0).eval xs gs = if false then 1 else 0 := rfl

/-! What a question says about the code: the first answer, or the second one. `flip` is for questions that the machine asks the other way around. -/

theorem goes_yes {c : Cond} {p : Prop} (is : c.holds xs gs ↔ p) (h : p) : c.holds xs gs := is.2 h
theorem goes_no {c : Cond} {p : Prop} (is : c.holds xs gs ↔ p) (h : ¬ p) : ¬ c.holds xs gs := fun h' => h (is.1 h')
theorem flip_yes {c : Cond} {p : Prop} (is : c.holds xs gs ↔ ¬ p) (h : p) : ¬ c.holds xs gs := fun h' => is.1 h' h
theorem flip_no {c : Cond} {p : Prop} (is : c.holds xs gs ↔ ¬ p) (h : ¬ p) : c.holds xs gs := is.2 h

/-! ## Steps -/

theorem load_does {g : Nat} {p : Place} {w : Address bits} {v : Byte} (hp : p.eval xs gs = w) (hv : (gs[g]?.getD default).value = .byte v) :
    (Step.load p).act xs gs g = .got w v := by rw [Step.act, hp, hv]; rfl
theorem store_does {g : Nat} {p : Place} {w : Address bits} {v : Byte} (hp : p.eval xs gs = w) (hv : a.low xs gs = v) :
    (Step.store p a).act xs gs g = .put w v := by rw [Step.act, hp, hv]
theorem loadWord_does {g : Nat} {p : Place} {w : Address bits} {v : Word} (hp : p.eval xs gs = w) (hv : (gs[g]?.getD default).value = .word v) :
    (Step.loadWord p).act xs gs g = .gotWord w v := by rw [Step.act, hp, hv]; rfl
theorem storeWord_does {g : Nat} {p : Place} {w : Address bits} {v : Word} (hp : p.eval xs gs = w) (hv : a.eval xs gs = v) :
    (Step.storeWord p a).act xs gs g = .putWord w v := by rw [Step.act, hp, hv]
theorem call_does {g : Nat} {f : Option Nat} {args : List Num} {kept info : Nat} (got : Got bits) (h : gs[info]?.getD default = got) :
    (Step.call f args kept info).act xs gs g = .called got.gave got.lent got.back := by rw [Step.act, h]

theorem nothing_more (g : Nat) : acts xs gs g [] = [] := rfl
theorem and_then {g : Nat} {s : Step} {ss : List Step} {act : Act bits} {as : List (Act bits)} (h : s.act xs gs g = act) (rest : acts xs gs (s.after g) ss = as) :
    acts xs gs g (s :: ss) = act :: as := by rw [acts, h, rest]

theorem Gets.nil {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} : Gets T whole fns xs gs g [] := trivial
theorem Gets.load {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step} (v : Byte)
    (is : (gs[g]?.getD default).value = .byte v) (rest : Gets T whole fns xs gs (g + 1) ss) : Gets T whole fns xs gs g (.load p :: ss) := ⟨⟨v, is⟩, rest⟩
theorem Gets.store {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.store p a :: ss) := rest
theorem Gets.loadWord {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step} (w : Word)
    (is : (gs[g]?.getD default).value = .word w) (rest : Gets T whole fns xs gs (g + 1) ss) : Gets T whole fns xs gs g (.loadWord p :: ss) := ⟨⟨w, is⟩, rest⟩
theorem Gets.storeWord {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} {p : Place} {ss : List Step}
    (rest : Gets T whole fns xs gs g ss) : Gets T whole fns xs gs g (.storeWord p a :: ss) := rest
theorem Gets.call {T : Target bits} {whole : List Byte} {fns : List Fn} {g : Nat} {f : Option Nat} {args : List Num} {kept info : Nat} {ss : List Step}
    (answers : Answers T (codeOf whole fns f) (f ≠ none) (args.map (·.eval xs gs)) (gs[g]?.getD default) (gs[g + 1]?.getD default) (gs[info]?.getD default) kept)
    (rest : Gets T whole fns xs gs (g + kept) ss) : Gets T whole fns xs gs g (.call f args kept info :: ss) := ⟨answers, rest⟩

/-- What a function answers is what its promise says. -/
theorem Answers.of_works {T : Target bits} {code : List Byte} {far : Prop} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [i : Passed α bits] [j : Passed β bits]
    (x : α) (y : β) (w : Works T code x y info.stack far) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code far args got second info kept :=
  ⟨α, β, i, j, x, y, w, words.symm, answer, more, gave, lent, back⟩

/-! ## Memory that comes with several arguments -/

theorem only_first {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) {c : Piece bits} (h : Passed.memory x = c) (rest : (Passed.memory y : Piece bits) = .empty) :
    Passed.memory (x, y) = c := by
  show (Passed.memory x).join (Passed.memory y) = c
  rw [h, rest]; funext a; simp [Piece.join, Piece.empty]
theorem not_first {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) {c : Piece bits} (h : (Passed.memory x : Piece bits) = .empty) (rest : Passed.memory y = c) :
    Passed.memory (x, y) = c := by
  show (Passed.memory x).join (Passed.memory y) = c
  rw [h, rest]; funext a; simp [Piece.join, Piece.empty]

/-- If one of the two has no memory, they share none. -/
theorem apart_none {a b : Piece bits} (h : a = .empty) : a.Apart b := fun _ => .inl (by rw [h]; rfl)
theorem apart_none' {a b : Piece bits} (h : b = .empty) : a.Apart b := fun _ => .inr (by rw [h]; rfl)

theorem same_piece {a b : Piece bits} (h : a = b) : (Erased.mk a).out = (Erased.mk b).out := by rw [h]
/-! ## Several pieces at once -/

theorem join_none {a b : Piece bits} (h : b = .empty) : a.join b = a := by rw [h]; funext x; simp [Piece.join, Piece.empty]
theorem none_join {a b : Piece bits} (h : a = .empty) : a.join b = b := by rw [h]; funext x; simp [Piece.join, Piece.empty]
theorem both_none {a b : Piece bits} (h : a = .empty) (h' : b = .empty) : a.join b = .empty := by rw [h, h']; funext x; simp [Piece.join, Piece.empty]

/-- Two pieces came as one. Cut the first one out, and what's left is the second one. -/
theorem first_part {a b : Piece bits} : (Erased.mk a).out.PartOf (Erased.mk (a.join b)).out := by
  intro x v h; rw [Erased.out_mk] at h ⊢; simp [Piece.join, h]
theorem second_rest {a b : Piece bits} (h : a.Apart b) : (Erased.mk ((Erased.mk (a.join b)).out.without (Erased.mk a).out)).out = (Erased.mk b).out := by
  simp only [Erased.out_mk]
  funext x; rcases h x with h | h <;> cases h' : a x <;> simp_all [Piece.without, Piece.join]
theorem joined {a b : Piece bits} : (Erased.mk ((Erased.mk a).out.join (Erased.mk b).out)).out = (Erased.mk (a.join b)).out := by simp only [Erased.out_mk]

theorem apart_from {a b c : Piece bits} (h : a.Apart b) (h' : a.Apart c) : a.Apart (b.join c) := fun x => (h x).elim .inl fun hb => (h' x).elim .inl fun hc => .inr (by simp [Piece.join, hb, hc])
theorem apart_from' {a b c : Piece bits} (h : a.Apart c) (h' : b.Apart c) : (a.join b).Apart c := (apart_from h.symm h'.symm).symm

theorem is_out {a b : Piece bits} (h : a = b) : a = (Erased.mk b).out := by rw [h, Erased.out_mk]
theorem on_loan {ls : List (Piece bits)} (i : Nat) {l : Piece bits} (h : ls[i]? = some l) : (Erased.mk l).out ∈ ls := by
  rw [Erased.out_mk]; exact List.mem_of_getElem? h

/-! ## Choices in the Lean function

What a Lean function does is worked out one step at a time, and most steps are true by definition. A choice isn't: it takes the answer to the question. -/

/-- The code comes back with `y`, and `y` is the function's answer. -/
theorem Works.answers {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {bytes : List Byte} {x : α} {y y' : β} {n : Nat} {far : Prop} (h : y = y')
    (w : Works T bytes x y' n far) : Works T bytes x y n far := h ▸ w

theorem Works.named {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {bytes code : List Byte} {x : α} {y : β} {n : Nat} {far : Prop} (h : bytes = code)
    (w : Works T bytes x y n far) : Works T code x y n far := h ▸ w
theorem whole_answers {β : Type} [Passed β bits] {y y' : β} (h : y = y') (w : Passed.whole bits y') : Passed.whole bits y := h ▸ w

theorem ite_yes (c : Prop) (d : Decidable c) {α : Sort _} (x y : α) (h : c) : @ite α c d x y = x := ite_eq_left h
theorem ite_no (c : Prop) (d : Decidable c) {α : Sort _} (x y : α) (h : ¬ c) : @ite α c d x y = y := ite_eq_right h
theorem dite_yes (c : Prop) (d : Decidable c) {α : Sort _} (x : c → α) (y : ¬ c → α) (h : c) : @dite α c d x y = x h := dite_eq_left h
theorem dite_no (c : Prop) (d : Decidable c) {α : Sort _} (x : c → α) (y : ¬ c → α) (h : ¬ c) : @dite α c d x y = y h := dite_eq_right h
theorem ndrec_same {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : b = a) : @Eq.ndrec_symm α a (fun _ => β) m b h = m := by cases h; rfl
theorem ndrec_same' {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : a = b) : @Eq.ndrec α a (fun _ => β) m b h = m := by cases h; rfl
theorem rec_same {α : Sort _} {β : Sort _} {a b : α} (m : β) (h : a = b) : @Eq.rec α a (fun _ _ => β) m b h = m := by cases h; rfl
theorem before_it {n : Nat} (h : ¬ n = 0) : n = (n - 1) + 1 := by omega
theorem not_true {b : Bool} (h : ¬ b = true) : b = false := by simpa using h
theorem not_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]
theorem and_yes {a b : Bool} (h : a = true) (h' : b = true) : (a && b) = true := by rw [h, h']; rfl
theorem and_go {a b : Bool} (h : a = true) : (a && b) = b := by rw [h]; rfl
theorem or_go {a b : Bool} (h : a = false) : (a || b) = b := by rw [h]; rfl
theorem and_no {a b : Bool} (h : a = false) : (a && b) = false := by rw [h]; rfl
theorem and_no' {a b : Bool} (h : b = false) : (a && b) = false := by rw [h]; cases a <;> rfl
theorem or_yes {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_yes' {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl
theorem or_no {a b : Bool} (h : a = false) (h' : b = false) : (a || b) = false := by rw [h, h']; rfl
theorem bang_yes {a : Bool} (h : a = false) : (!a) = true := by rw [h]; rfl
theorem bang_no {a : Bool} (h : a = true) : (!a) = false := by rw [h]; rfl
theorem cond_yes {α : Sort _} {b : Bool} (x y : α) (h : b = true) : cond b x y = x := by rw [h]; rfl
theorem cond_no {α : Sort _} {b : Bool} (x y : α) (h : b = false) : cond b x y = y := by rw [h]; rfl
theorem and_no_left {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun h' => h h'.1
theorem and_no_right {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun h' => h h'.2
theorem or_neither {p q : Prop} (h : ¬ p) (h' : ¬ q) : ¬ (p ∨ q) := (·.elim h h')
theorem swap_yes {a b : Prop} (h : a = b) (h' : b) : a := h ▸ h'
theorem swap_no {a b : Prop} (h : a = b) (h' : ¬ b) : ¬ a := h ▸ h'
theorem same_bool {a b : Bool} (h : a = true) : (a = b) = (b = true) := by subst h; exact propext eq_comm
theorem same_bool' {a b : Bool} (h : a = false) : (a = b) = ¬ b = true := by subst h; cases b <;> simp
theorem no_less {n m : Nat} (h : ¬ m ≤ n) : n - m = 0 := by omega

theorem low_nat {xs : List Word} {gs : List (Got bits)} {a : Num} {n : Nat} (h : a.eval xs gs = BitVec.ofNat 64 n) : a.low xs gs = (UInt8.ofNat n).toBitVec := by
  rw [← Num.low_eval, h]; apply BitVec.eq_of_toNat_eq; simp

/-! ## One way through a tree -/

/-- Follow the tree for these answers: the questions and the steps on the way, how many things it got by then, and where that ends. -/
def Tree.follow : Tree → List Bool → Nat → List Cond × List Step × Nat × Tree
  | .step s rest, as, g => let (cs, ss, e) := rest.follow as (s.after g); (cs, s :: ss, e)
  | .choose c yes no, a :: as, g => let (cs, e) := if a then yes.follow as g else no.follow as g; (c :: cs, e)
  | t, _, g => ([], [], g, t)

/-- **English:** these are the right answers to these questions. -/
def Agree (xs : List Word) (gs : List (Got bits)) : List Cond → List Bool → Prop
  | c :: cs, a :: as => (if a then c.holds xs gs else ¬ c.holds xs gs) ∧ Agree xs gs cs as
  | _, _ => True

theorem agree_nil : Agree xs gs [] [] := trivial
theorem agree_yes {c : Cond} {cs : List Cond} {as : List Bool} (h : c.holds xs gs) (rest : Agree xs gs cs as) : Agree xs gs (c :: cs) (true :: as) := ⟨h, rest⟩
theorem agree_no {c : Cond} {cs : List Cond} {as : List Bool} (h : ¬ c.holds xs gs) (rest : Agree xs gs cs as) : Agree xs gs (c :: cs) (false :: as) := ⟨h, rest⟩

theorem Takes.follow {xs : List Word} {gs : List (Got bits)} (t : Tree) (as : List Bool) (g : Nat) (right : Agree xs gs (t.follow as g).1 as) :
    Takes xs gs g t (t.follow as g).2.1 (t.follow as g).2.2.1 (t.follow as g).2.2.2 := by
  induction t generalizing as g with
  | step s rest ih => exact .step (ih as _ right)
  | choose c yes no ihy ihn =>
    cases as with
    | nil => exact .here
    | cons a as =>
      cases a with
      | true => exact .yes right.1 (ihy as g right.2)
      | false => exact .no right.1 (ihn as g right.2)
  | done | again => exact .here

theorem Takes.of {xs : List Word} {gs : List (Got bits)} (t : Tree) (as : List Bool) {cs : List Cond} {ss : List Step} {g : Nat} {e : Tree}
    (is : t.follow as 0 = (cs, ss, g, e)) (right : Agree xs gs cs as) : Takes xs gs 0 t ss g e := by
  have := Takes.follow (xs := xs) (gs := gs) t as 0 (by rw [is]; exact right)
  rwa [is] at this

/-- The first number of the answer. The others are the argument's own. -/
theorem first_is {w : Word} (h : a.eval xs gs = w) (rest : List Word) : a.eval xs gs :: rest = w :: rest := by rw [h]

theorem on_loan' {ls : List (Piece bits)} (i : Nat) {l : Piece bits} {c : Erased (Piece bits)} (h : ls[i]? = some l) (is : c.out = l) : c.out ∈ ls := by
  rw [is]; exact List.mem_of_getElem? h

theorem loans_none {ls : List (Piece bits)} : ∀ l ∈ ([] : List (Piece bits)), l ∈ ls := nofun
theorem loans_more {ls looks : List (Piece bits)} {l : Piece bits} (i : Nat) (h : ls[i]? = some l) (rest : ∀ k ∈ looks, k ∈ ls) : ∀ k ∈ l :: looks, k ∈ ls := by
  intro k hk; rcases List.mem_cons.1 hk with rfl | hk
  · exact List.mem_of_getElem? h
  · exact rest k hk

/-! ## Calls -/

/-- What the function got as number `k`. -/
abbrev gotAt (gs : List (Got bits)) (k : Nat) : Got bits := gs[k]?.getD default
theorem only_one (ws : List Word) (second : Got bits) : 2 ≤ 1 → ws[1]? = some second.value.full := fun h => absurd h (by decide)
theorem none_kept (ws : List Word) (i : Nat) (k : Nat) (got : Got bits) : k + 1 ≤ 0 → ws[i]? = some got.value.full := fun h => absurd h (Nat.not_succ_le_zero k)

theorem Answers.of_returns {T : Target bits} {code : List Byte} {i : Nat} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (r : Returns T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code (some i ≠ none) args got second info kept :=
  .of_works x y (far := some i ≠ none) ⟨fun place back s e out => (Works.of_returns r).runs place back s e fun _ => out nofun, r.yours, r.over⟩
    words answer more gave lent back

/-- For a function that calls itself, the promise is the one about something smaller. -/
theorem Answers.of_self {T : Target bits} {code : List Byte} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (w : Works T code x y info.stack False) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code ((none : Option Nat) ≠ none) args got second info kept :=
  .of_works x y ⟨fun place back s e _ => w.runs place back s e nofun, w.yours, w.over⟩ words answer more gave lent back

/-- What comes back is part of what was handed over. The others in the same call had no memory to hand over. -/
theorem yours_too {α : Type} [Passed α bits] {x : α} {gave back : Piece bits} (h : Passed.memory x = gave) (yours : ∀ a, back.Has a → (Passed.memory x).Has a) :
    ∀ a, back.Has a → gave.Has a := h ▸ yours

theorem keeps_too {α : Type} [Passed α bits] {x : α} {gave back : Piece bits} (h : Passed.memory x = gave) (keeps : ∀ a, (Passed.memory x).Has a → back.Has a) :
    ∀ a, gave.Has a → back.Has a := h ▸ keeps

/-- **Math:** dom(memory(x)) ⊆ dom(memory(y))

**English:** no box gets lost on the way from the argument to the answer. -/
def Keeps (bits : Nat) {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) : Prop := ∀ a : Address bits, (Passed.memory x).Has a → (Passed.memory y).Has a

theorem Keeps.answers {α β : Type} [Passed α bits] [Passed β bits] {x : α} {y y' : β} (h : y = y') (k : Keeps bits x y') : Keeps bits x y := h ▸ k
theorem Keeps.trans {α β γ : Type} [Passed α bits] [Passed β bits] [Passed γ bits] {x : α} {y : β} {z : γ} (h : Keeps bits x y) (h' : Keeps bits y z) : Keeps bits x z := fun a ha => h' a (h a ha)

/-- What the command proves about a function: the code works, and maybe also that nothing gets lost in registers, and that no box gets lost. -/
structure Does (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (bytes : List Byte) (x : α) (y : β) (n : Nat) (W K : Prop) : Prop where
  works : Works T bytes x y n False
  whole : W
  keeps : K

/-! ## Functions that call themselves -/

/-- If it holds for `k` whenever it holds for everything smaller, it holds for every `k`. -/
theorem climb (P : Nat → Prop) (h : ∀ k, (∀ j, j < k → P j) → P k) (k : Nat) : P k := Nat.strongRecOn k h

/-- The stack for one call deeper. `f` is what one call takes, and `b` is what it takes when it doesn't call itself again. -/
theorem deeper {f b m m' : Nat} (h : m' < m) : f + (f * m' + b) ≤ f * m + b := by
  have : f * (m' + 1) ≤ f * m := Nat.mul_le_mul_left f h
  rw [Nat.mul_add] at this; omega
theorem not_deeper {f b m m' : Nat} (h : m' < m) : f * m' + b ≤ f * m + b := Nat.le_trans (Nat.le_add_left ..) (deeper h)

end LeanLean.Compile
