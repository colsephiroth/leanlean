import LeanLean.Compiler.X86.Straight
import LeanLean.Compiler.Arm.Straight

/-! # Nothing of ours below the stack pointer

Sometimes somebody else uses our stack for a moment. When a signal comes, Linux puts some thousand boxes on it, right in the middle of whatever is running, and calls the function that the program has for that signal. That
goes on at the stack pointer and further down. On x86-64, Linux leaves the first 128 boxes below it alone, and on Arm not even one. With no operating system, an interrupt can do the same. Afterwards all the registers are
as they were, but what was below the stack pointer is gone.

`Returns` doesn't see that. It hands over `stack` boxes for the whole run, wherever the stack pointer is meanwhile. So two kinds of code have a claim and still go wrong, and both are here with their proof:

- `keepsBelow` puts something below the stack pointer and reads it again.
- `readsAgain` never does that. It takes something off the stack, goes down again, and reads it once more, because it was still there. So it isn't enough that every read is at or above the stack pointer.

Our compiler makes neither. This file has the check that says so for some bytes, and `AllSignals.lean` does it for all the code that we make. -/

namespace Tests.Signals
open LeanLean Compile

-- This only looks at code. No claim is built from it, and a wrong default could only make the check fail.
set_option linter.panic false

/-! ## The check -/

/-- What an instruction does with the stack. Every number counts boxes from the stack pointer up. -/
inductive Move where
  /-- The stack pointer goes down. What's there now is left over from before. -/
  | down (n : Nat)
  /-- It goes up again. -/
  | up (n : Nat)
  /-- `n` boxes get something new. -/
  | puts (at_ n : Nat)
  /-- `n` boxes are read. -/
  | takes (at_ n : Nat)
  /-- It starts somewhere else, with nothing on it. Only the first instruction of a whole program does that. -/
  | anew
  /-- Anything else, with why that's no good. -/
  | bad (why : String)

/-- Where the core goes on. The numbers count boxes from the first one of the instruction. -/
inductive Next where
  | on
  /-- There, and back here afterwards. -/
  | call (to : Int)
  | jump (to : Int)
  /-- There or right behind this. -/
  | either (to : Int)
  /-- Back to the caller, or to the start of another function. -/
  | away
  /-- Nowhere: the program is over. -/
  | over

private def below : Move := .bad "it reaches below the stack pointer"
private def copies : Move := .bad "it does something else with the stack pointer, so nobody can tell where that goes"

open X86 in
/-- What each instruction of x86-64 does with the stack. Only the ones on this list may use `rsp`, and only like this. So no other register ever has an address that was worked out from it. -/
def onX86 (i : X86.Instr) : List Move × Next :=
  let long : Int := i.bytes.length
  let reach (b : X86.Reg) (k : BitVec 32) (m : Nat → Move) : List Move := if b ≠ rsp then [] else if k.toInt < 0 then [below] else [m k.toNat]
  let without (rs : List X86.Reg) : List Move := if rs.contains rsp then [copies] else []
  match i with
  | .push s => (without [s] ++ [.down 8, .puts 0 8], .on)
  | .pop d => (without [d] ++ [.takes 0 8, .up 8], .on)
  | .ret => ([.takes 0 8], .away)
  | .call k => ([], .call (long + k.toInt))
  | .jmp k => ([], .jump (long + k.toInt))
  | .jne k | .jae k => ([], .either (long + k.toInt))
  | .jmpReg s => (without [s], .away)
  | .load d b k => (without [d] ++ reach b k (.takes · 1), .on)
  | .loadWord d b k => (without [d] ++ reach b k (.takes · 8), .on)
  | .store b k s => (without [s] ++ reach b k (.puts · 1), .on)
  | .storeWord b k s => (without [s] ++ reach b k (.puts · 8), .on)
  | .addNum d v => (if d ≠ rsp then [] else if v.toInt < 0 then [.down v.toInt.natAbs] else [.up v.toNat], .on)
  | .subNum d v => (if d ≠ rsp then [] else if v.toInt < 0 then [.up v.toInt.natAbs] else [.down v.toNat], .on)
  | .num d _ => (if d ≠ rsp then [] else [.anew], .on)
  | .mov d s | .add d s | .sub d s | .low d s | .cmp d s | .mul d s | .and d s | .or d s | .xor d s | .movne d s | .movp d s | .low32 d s => (without [d, s], .on)
  | .div d | .not d | .shl d | .shr d | .andNum d _ | .orNum d _ | .cmpNum d _ | .shlNum d _ | .shrNum d _ => (without [d], .on)
  -- In the others, the numbers are the ones of the registers for numbers with a point.
  | .toPoint _ s | .ofWhole _ s => (without [s], .on)
  | .ofPoint d _ | .toWhole d _ => (without [d], .on)
  | .reckon .. | .ask .. | .order .. => ([], .on)

/-- The same for Arm. -/
def onArm (i : Arm.Instr) : List Move × Next :=
  let reach (n : Arm.Reg) (m : Move) : List Move := if n ≠ 31 then [] else [m]
  match i with
  | .strb _ n k => (reach n (.puts k.toNat 1), .on)
  | .ldrb _ n k => (reach n (.takes k.toNat 1), .on)
  | .str _ n k => (reach n (.puts (8 * k.toNat) 8), .on)
  | .ldr _ n k => (reach n (.takes (8 * k.toNat) 8), .on)
  | .subNum d n k => (if d = 31 && n = 31 then [.down k.toNat] else if d = 31 || n = 31 then [copies] else [], .on)
  | .addNum d n k => (if d = 31 && n = 31 then [.up k.toNat] else if d = 31 || n = 31 then [copies] else [], .on)
  | .cmpNum n _ => (reach n copies, .on)
  | .ret _ => ([], .away)
  | .b k => ([], .jump (k.toInt * 4))
  | .bl k => ([], .call (k.toInt * 4))
  | .bne k | .bhs k => ([], .either (k.toInt * 4))
  -- In all the others, number 31 isn't the stack pointer. It's always 0.
  | .add .. | .mov .. | .movk .. | .sub .. | .uxtb .. | .cmp .. | .mul .. | .udiv .. | .msub .. | .and .. | .orr .. | .eor .. | .mvn .. | .lsl .. | .lsr .. | .ubfm .. => ([], .on)

/-- What's known about the stack at one place in the code. -/
structure Known where
  /-- How far down the stack pointer is, from where it was when the function started. -/
  deep  : Nat := 0
  /-- Which boxes have nothing new in them since the stack pointer went down over them: bit `i` is for the one `i` above the stack pointer. -/
  stale : Nat := 0
  /-- The byte where this function starts. -/
  from_ : Nat := 0
  deriving BEq, Inhabited

/-- What's known after that, or what's wrong with it. What a function does with the part of its caller is for `Known.above`. -/
def Known.after (k : Known) : Move → Except String Known
  | .down n => .ok { k with deep := k.deep + n, stale := k.stale <<< n ||| (2 ^ n - 1) }
  | .up n => if k.deep < n then .error "it takes more off the stack than it put there" else .ok { k with deep := k.deep - n, stale := k.stale >>> n }
  | .puts at_ n => .ok { k with stale := k.stale ^^^ (k.stale &&& ((2 ^ n - 1) <<< at_)) }
  | .takes at_ n =>
    if k.stale &&& ((2 ^ n - 1) <<< at_) ≠ 0 then .error "it reads something from the stack that it hasn't put there since the stack pointer went down" else .ok k
  | .anew => if k == {} then .ok k else .error "it moves the stack pointer to another place"
  | .bad why => .error why

/-- How many boxes of its caller's part this uses. The numbers of an argument that don't fit in registers are there, from the first box on, and a function may read them and write over them. -/
def Known.above (k : Known) : Move → Nat
  | .puts at_ n | .takes at_ n => at_ + n - k.deep
  | _ => 0

/-- How to go through the code for one kind of chip.

- `start`: what's on the stack when a function starts. On x86-64 that's the eight boxes that say where to go back to.
- `look`: how many bytes the instruction at some place has, and what it does. -/
structure Reader where
  start : Known
  look  : ByteArray → Nat → Option (Nat × List Move × Next)

/-- `mov rax, 231`, which is what a program has in `rax` when it asks Linux to end it. -/
def askToEnd : List UInt8 := [0x40, 0xb8, 231, 0, 0, 0]

/-- x86-64. -/
def x64 : Reader where
  start := { deep := 8 }
  look code at_ :=
    -- Only whole programs have a `syscall`. Our description of the chip leaves it to the one of Linux.
    if code[at_]? == some 0x0f && code[at_ + 1]? == some 0x05 then
      some (2, [], if (code.extract (at_.saturatingSub 6) at_).toList == askToEnd then .over else .on)
    else (X86.Instr.decode fun k => (code[at_ + k]?.getD 0).toBitVec).bind fun i =>
      if at_ + i.bytes.length ≤ code.size then let (moves, next) := onX86 i; some (i.bytes.length, moves, next) else none

/-- Arm. -/
def arm64 : Reader where
  start := {}
  look code at_ :=
    if code.size < at_ + 4 then none else
    let b (k : Nat) : Byte := (code[at_ + k]?.getD 0).toBitVec
    (Arm.Instr.decode (b 3 ++ b 2 ++ b 1 ++ b 0)).map fun i => let (moves, next) := onArm i; (4, moves, next)

/-- Go through all of the code, from the first byte to the last. The answer is how many instructions there are, or what's wrong with one of them.

It doesn't run anything. It follows every jump and every call, and where two ways meet, the stack has to be the same for both. A function may only go to the start of another one with the stack pointer where it was, so
each can be looked at by itself. What a function looks for in its caller's part of the stack has to be there: the caller put it there since the stack pointer went down, and nothing takes more than that.

- `other` says how many bytes at some place aren't ours, like a bit of C, and how many boxes on the stack that C gets.
- `first` is what's on the stack at the first byte, if that's not where a function starts.
- `more` is how many boxes on the stack the first function gets. -/
def check (reader : Reader) (code : ByteArray) (other : Nat → Nat × Nat := fun _ => (0, 0)) (first : Known := reader.start) (more : Nat := 0) : Except String Nat := do
  let mut at_ := 0
  let mut now : Option Known := some first
  -- What was known at each instruction that's done, and at each one that something further up goes to.
  let mut done : Std.HashMap Nat Known := {}
  let mut ahead : Std.HashMap Nat Known := {}
  -- How many boxes of its caller's part each function uses, who goes on in which other one, and what each caller has at a call.
  let mut above : Std.HashMap Nat Nat := {}
  let mut goesOn : Array (Nat × Nat) := #[]
  let mut calls : Array (Nat × Nat × Known) := #[]
  while at_ < code.size do
    if now.isNone && (other at_).1 ≠ 0 then
      above := above.insert at_ (other at_).2
      ahead := ahead.erase at_
      at_ := at_ + (other at_).1
      continue
    let here ← match now, ahead[at_]? with
      | none, k => pure (k.getD { reader.start with from_ := at_ })
      | some k, none => pure k
      | some k, some l =>
        if k.from_ ≠ l.from_ then goesOn := goesOn.push (k.from_, l.from_)
        if k.deep = l.deep then pure { l with stale := k.stale ||| l.stale } else throw s!"byte {at_}: two ways lead here, and the stack isn't the same"
    done := done.insert at_ here
    ahead := ahead.erase at_
    let some (long, moves, next) := reader.look code at_ | throw s!"byte {at_}: that's no instruction that we know"
    let mut k := here
    for m in moves do
      let n := k.above m
      if k.from_ = 0 && more < n then throw s!"byte {at_}: it uses {n} boxes of its caller's part of the stack, and it gets {more} there"
      above := above.insert k.from_ (max n (above[k.from_]?.getD 0))
      match k.after m with
      | .ok l => k := l
      | .error why => throw s!"byte {at_}: {why}"
    let goes : Option (Int × Known) := match next with
      | .on | .away | .over => none
      | .call to => some (to, { reader.start with from_ := (at_ + to).toNat })
      | .jump to | .either to => some (to, k)
    if let .call to := next then calls := calls.push (at_, (at_ + to).toNat, k)
    if let some (to, l) := goes then
      let there := at_ + to
      if there < 0 || code.size ≤ there then throw s!"byte {at_}: it goes on outside of the code"
      let there := there.toNat
      if at_ < there then
        match ahead[there]? with
        | none => ahead := ahead.insert there l
        | some o =>
          unless l.deep = o.deep do throw s!"byte {at_}: it goes to {there}, and the stack isn't the same there"
          if l.from_ ≠ o.from_ then goesOn := goesOn.push (l.from_, o.from_)
          ahead := ahead.insert there { o with stale := l.stale ||| o.stale }
      else
        let some o := done[there]? | throw s!"byte {at_}: it goes back into the middle of an instruction"
        unless l.deep = o.deep && l.stale ||| o.stale = o.stale do throw s!"byte {at_}: it goes back to {there}, and the stack isn't the same there"
        if l.from_ ≠ o.from_ then goesOn := goesOn.push (l.from_, o.from_)
    if next matches .away && k.deep ≠ reader.start.deep then throw s!"byte {at_}: it goes away, and the stack pointer isn't where it was"
    now := match next with | .jump _ | .away | .over => none | _ => some k
    at_ := at_ + long
  if now.isSome then throw "it runs off the end of the code"
  if let some (to, _) := ahead.toList.head? then throw s!"it goes to {to}, and that's in the middle of an instruction"
  -- Whoever goes on in another function uses what that one uses.
  for _ in goesOn do
    for (a, b) in goesOn do above := above.insert a (max (above[a]?.getD 0) (above[b]?.getD 0))
  if more < above[0]?.getD 0 then throw s!"it uses {above[0]?.getD 0} boxes of its caller's part of the stack, and it gets {more} there"
  for (from_, there, k) in calls do
    let n := above[there]?.getD 0
    if k.deep < n then throw s!"byte {from_}: what it calls uses {n} boxes from the stack pointer up, and they aren't all its own"
    if k.stale &&& (2 ^ n - 1) ≠ 0 then throw s!"byte {from_}: what it calls uses {n} boxes from the stack pointer up, and it hasn't put something in all of them since the stack pointer went down"
  return done.size

/-- The bytes of some code, the way the check wants them. -/
def packed (code : List Byte) : ByteArray := ⟨(code.map UInt8.ofBitVec).toArray⟩

/-! ## What it catches -/

section
open X86

/-! ### The claim lets both through -/

/-- Some instructions that keep to their piece of the stack, wherever the stack pointer is meanwhile, and leave the argument in `rax`. They have a claim. -/
theorem lets_through {is : List Instr} {stack : Nat} (small : stack < 2 ^ 31) (on : ∀ i ∈ is, Onward i)
    (gives : ∀ c m, (asChip.run (c, m) is).1.r rax = c.r rdi ∧ (asChip.run (c, m) is).1.r rsp = c.r rsp ∧ ∀ q ∈ theirs, (asChip.run (c, m) is).1.r q = c.r q)
    (inside : ∀ c m a, asChip.Looks (c, m) is a ∨ asChip.Stores (c, m) is a → row (c.r rsp - BitVec.ofNat 64 stack) stack a) (x : UInt64) :
    Returns linux (assemble is ++ Instr.ret.bytes) x x stack := by
  refine Works.returns (far := False) ⟨?_, fun _ h => h, rfl⟩ rfl (.regs (show 1 ≤ 6 by decide)) small ⟨trivial, trivial⟩ trivial
  rintro place back ⟨c, m⟩ ⟨loaded, begins, argument, ⟨fresh, slip⟩, apart, room, -, -⟩ -
  replace begins : c.pc = place := begins.trans (BitVec.add_zero _)
  have came : c.r rdi = x.toBitVec := Option.some.inj (argument.words 0 (show 0 < 1 by decide))
  generalize hw : assemble is ++ Instr.ret.bytes = whole at *
  let mine : Word → Prop := fun a => (Passed.memory x : Piece).Has a ∨ linux.Free x c stack a
  let lent : Word → Prop := fun a => row place whole.length a ∨ Passed.Lends x a ∨ linux.slip c a
  have r : Room whole place mine lent := ⟨fun _ => .inl, fun a h k => h.elim (fun h => (apart a h).1 k) fun h => (room a h).1 k⟩
  obtain ⟨rax_, sp, keep⟩ := gives c m
  have goes := onward_goes on (c, m)
  obtain ⟨p, l⟩ := go_on onLinux r (c := c) (m := m) goes ⟨[], Instr.ret.bytes, by rw [← hw]; rfl, rfl⟩ (Nat.one_dvd _) ⟨loaded, fresh, Nat.one_dvd _⟩ (by show c.pc = _; simp [begins])
    (fun a h => .inl (.inr (.inl (inside c m a (.inl h))))) fun a h => .inr (.inl (inside c m a (.inr h)))
  have other (a : Word) (h : ¬ mine a) : (asChip.run (c, m) is).2 a = m a := Chip.run_other fun h' => h (.inr (.inl (inside c m a (.inr h'))))
  have back_ : wordAt (asChip.run (c, m) is).2 (c.r rsp) = back := (wordAt_same fun b hb => other b fun h => h.elim (fun h => h rfl) fun h => (room b h).2.2.1 hb).trans slip
  obtain ⟨p', -⟩ := one_of onLinux r (i := Instr.ret) (c := (asChip.run (c, m) is).1) (m := (asChip.run (c, m) is).2) ⟨assemble is, [], by rw [← hw]; simp, rfl⟩ (Nat.one_dvd _) l
    ((Chip.run_pc goes).trans (congrArg (· + _) begins)) trivial (fun a (h : row ((asChip.run (c, m) is).1.r rsp) 8 a) => .inr (.inr (.inr (show row (c.r rsp) 8 a from sp ▸ h)))) fun a h => h.elim
  refine ⟨_, p.trans p', by show wordAt _ ((asChip.run (c, m) is).1.r rsp) = back; rw [sp]; exact back_, ⟨fun i hi => ?_, nofun, nofun⟩, fun a h h' => other a fun k => k.elim h h', ⟨?_, fun q hq => ?_⟩⟩
  · match i, hi with | 0, _ => exact congrArg some (((set_other (asChip.run (c, m) is).1 (d := rsp) (q := rax) ((asChip.run (c, m) is).1.r rsp + 8) (by decide)).trans rax_).trans came)
  · exact (set_same (asChip.run (c, m) is).1 rsp ((asChip.run (c, m) is).1.r rsp + 8)).trans (congrArg (· + 8) sp)
  · exact (set_other (asChip.run (c, m) is).1 ((asChip.run (c, m) is).1.r rsp + 8) (by rintro rfl; revert hq; decide)).trans (keep q hq)

/-- `mov [rsp - 1024], rdi`, `mov rax, [rsp - 1024]` -/
def keepsBelow : List Instr := [.storeWord rsp (-1024) rdi, .loadWord rax rsp (-1024)]

/-- Put the argument `v + 8` boxes down, take it off the stack with all the rest, go down again, and take it once more. -/
def readsAgain (v w : BitVec 32) : List Instr := [.subNum rsp v, .push rdi, .addNum rsp w, .subNum rsp w, .pop rax, .addNum rsp v]

/-- **English:** it answers with its argument, says the claim. These bytes ran on an Intel chip, with a signal every 50 microseconds: 33,659 of 8 billion answers were wrong. -/
theorem keepsBelow_returns (x : UInt64) : Returns linux (assemble keepsBelow ++ Instr.ret.bytes) x x 1024 := by
  refine lets_through (by decide) (by simp [keepsBelow, Onward]) (fun c m => ⟨?_, rfl, ?_⟩) ?_ x
  · exact (set_same _ _ _).trans (wordAt_putWord ..)
  · intro q hq; exact set_other _ _ (by rintro rfl; revert hq; decide)
  · intro c m a h
    have h : row (c.r rsp + (-1024 : BitVec 32).signExtend 64) 8 a := by
      rcases h with (h | h | h) | (h | h | h) <;> first | exact h.elim | exact h
    rw [show (-1024 : BitVec 32).signExtend 64 = - 1024#64 from by decide] at h
    unfold row at *; bv_omega

private theorem readsAgain_run (v w : BitVec 32) (c : Core) (m : Mem 64) :
    let low := c.r rsp - v.signExtend 64 - 8
    let again := low + w.signExtend 64 - w.signExtend 64
    let t := asChip.run (c, m) (readsAgain v w)
    t.1.r rax = wordAt (putWord m low (c.r rdi)) again ∧ t.1.r rsp = again + 8 + v.signExtend 64 ∧ (∀ q ∈ theirs, t.1.r q = c.r q) ∧
      ∀ a, asChip.Looks (c, m) (readsAgain v w) a ∨ asChip.Stores (c, m) (readsAgain v w) a → row low 8 a ∨ row again 8 a := by
  refine ⟨rfl, rfl, fun q hq => ?_, fun a h => ?_⟩
  · obtain ⟨a, b⟩ : q ≠ 4#4 ∧ q ≠ 0#4 := by revert q; decide
    simp [readsAgain, Chip.run, Core.exec, Core.pushed, Core.set, a, b]
  · rcases h with (h | h | h | h | h | h | h) | (h | h | h | h | h | h | h) <;> first | exact h.elim | exact .inl h | exact .inr h

/-- **English:** the same here, though it never reads or writes below the stack pointer. On the chip, 140 of 8 billion answers were wrong. There are fewer because the signal has to come right between the two instructions in the middle. -/
theorem readsAgain_returns (x : UInt64) : Returns linux (assemble (readsAgain 1016 1024) ++ Instr.ret.bytes) x x 1024 := by
  have low (sp : Word) : sp - (1016 : BitVec 32).signExtend 64 - 8 = sp - 1024#64 := by
    rw [show (1016 : BitVec 32).signExtend 64 = 1016#64 from by decide]; bv_omega
  have again (sp k : Word) : sp + k - k = sp := by bv_omega
  refine lets_through (by decide) (by simp [readsAgain, Onward]) (fun c m => ?_) (fun c m a h => ?_) x <;> obtain ⟨h₁, h₂, h₃, h₄⟩ := readsAgain_run 1016 1024 c m
  · rw [again] at h₁ h₂
    refine ⟨h₁.trans (wordAt_putWord ..), h₂.trans ?_, h₃⟩
    rw [low, show (1016 : BitVec 32).signExtend 64 = 1016#64 from by decide]; bv_omega
  · have h := h₄ a h
    rw [again, low, or_self] at h
    unfold row at *; bv_omega

/-! ### The check doesn't -/

/-- What the check says about these instructions, with a `ret` behind them. -/
def says (is : List Instr) (more : Nat := 0) : String := match check x64 (packed (assemble is ++ Instr.ret.bytes)) (more := more) with | .ok n => s!"fine, {n} instructions" | .error e => e

/-- info: "byte 0: it reaches below the stack pointer" -/
#guard_msgs in #eval says keepsBelow
/-- info: "byte 23: it reads something from the stack that it hasn't put there since the stack pointer went down" -/
#guard_msgs in #eval says (readsAgain 1016 1024)
-- The same through another register.
/-- info: "byte 0: it does something else with the stack pointer, so nobody can tell where that goes" -/
#guard_msgs in #eval says [.mov rcx rsp, .storeWord rcx (-1024) rdi, .loadWord rax rcx (-1024)]
/-- info: "byte 0: it moves the stack pointer to another place" -/
#guard_msgs in #eval says [.num rsp 4096]
-- Something that `pop` has just taken off.
/-- info: "byte 4: it reaches below the stack pointer" -/
#guard_msgs in #eval says [.push rdi, .pop rcx, .loadWord rax rsp (-8)]
-- Only one of two ways puts something there.
/-- info: "byte 24: it reads something from the stack that it hasn't put there since the stack pointer went down" -/
#guard_msgs in #eval says [.subNum rsp 8, .cmp rdi rsi, .jne 8, .storeWord rsp 0 rdi, .pop rax]
/-- info: "fine, 4 instructions" -/
#guard_msgs in #eval says [.push rdi, .loadWord rcx rsp 0, .pop rax]
-- Number 7 of an argument comes on the stack, 8 boxes further up than the place to go back to. A function that doesn't get that many has no business there.
/-- info: "byte 0: it uses 8 boxes of its caller's part of the stack, and it gets 0 there" -/
#guard_msgs in #eval says [.loadWord rax rsp 8]
/-- info: "fine, 2 instructions" -/
#guard_msgs in #eval says [.loadWord rax rsp 8] (more := 8)
-- Whoever calls such a function has to put something there first. It's 6 bytes for the call, and 7 for each of the others that aren't a `push`.
/-- info: "fine, 6 instructions" -/
#guard_msgs in #eval says [.push rdi, .call 8, .addNum rsp 8, .ret, .loadWord rax rsp 8]
/-- info: "byte 7: what it calls uses 8 boxes from the stack pointer up, and it hasn't put something in all of them since the stack pointer went down" -/
#guard_msgs in #eval says [.subNum rsp 8, .call 8, .addNum rsp 8, .ret, .loadWord rax rsp 8]
/-- info: "byte 0: what it calls uses 16 boxes from the stack pointer up, and they aren't all its own" -/
#guard_msgs in #eval says [.call 1, .ret, .loadWord rax rsp 16]
end

section
open Arm

/-- The same for Arm. -/
def saysArm (is : List Instr) : String := match check arm64 (packed (is.flatMap Instr.bytes ++ (Instr.ret 30).bytes)) with | .ok n => s!"fine, {n} instructions" | .error e => e

-- On Arm, no load or store can go below the stack pointer by itself. But an address can be worked out first.
/-- info: "byte 0: it does something else with the stack pointer, so nobody can tell where that goes" -/
#guard_msgs in #eval saysArm [.subNum 1 31 1024, .str 0 1 0, .ldr 0 1 0]
/-- info: "byte 16: it reads something from the stack that it hasn't put there since the stack pointer went down" -/
#guard_msgs in #eval saysArm [.down 16, .str 0 31 0, .up 16, .down 16, .ldr 0 31 0, .up 16]
/-- info: "fine, 5 instructions" -/
#guard_msgs in #eval saysArm [.down 16, .str 0 31 0, .ldr 0 31 0, .up 16]
end

end Tests.Signals
