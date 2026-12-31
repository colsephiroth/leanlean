import LeanLean.Machine.X86

/-! # Layer 3: a program that has nothing but Linux under it

`chip` in `Machine/X86.lean` is a core by itself. It can work things out, but nobody sees that. A program that wants something from outside asks Linux, with the instruction `syscall`. The core
then goes on in Linux, and comes back when Linux is done. So for the program that's one step, and this file says what comes of it. The rest of what a program does is what `chip` says.

Only three things that a program can ask for are here: write some bytes to its standard output, wait for a while, and quit. Anything else has no meaning yet.

This description is trusted. It's written after Linux's own pages `syscall(2)`, `write(2)`, `nanosleep(2)`, `exit_group(2)` and the part of the System V ABI about Linux. `scripts/chips/compare_linux.py`
compares it with the Linux of the computer it runs on.

## Linux decides, and the program finds out

Linux may take only some of the bytes, or none, or say that something went wrong. The program can't know that beforehand, and neither can we. But a step has one outcome here, so what Linux
is going to say is written down in the state from the start, in `replies`. The program can't look at that, and a claim about a program has to hold for every such list.

That leaves nothing out, also if Linux makes up its mind as it goes. However a run went, Linux said something each time, and there's a list with just that.

## What it leaves out

- Linux can stop a program at any moment, and no program can see that coming. Somebody pressed Ctrl-C, or the computer ran out of memory. The same happens to a program that writes to
  another one that's gone, unless it asked Linux beforehand not to do that. What such a program wrote until then is the start of what it would have written.
- What Linux took isn't on paper yet, or on a disk. It's only out of the program's hands.
- How long things take. A write can take forever, if nobody reads what comes out. And a program that waits can wait longer than it asked for, but not shorter. -/

namespace LeanLean.Linux

/-- What Linux says when a program wants to write something, or to wait. For waiting, `took` means nothing.

**English:**
- `took`: how many bytes it takes, if there are that many.
- `error`: if something went wrong, the number of the error, less one. Linux's own list of errors starts at 1. Usually `took` is 0 then, but not always: `write(2)` says that some of the bytes
  may be out all the same.
- `rcx` and `r11`: what's in those two registers afterwards. Linux doesn't promise anything about them. -/
structure Reply where
  took  : Nat
  error : Option (Fin 4095)
  rcx   : Word
  r11   : Word

/-- What somebody outside can see of a program.

**English:**
- `wrote`: these bytes came out of its standard output.
- `waited`: the program did nothing for at least so many nanoseconds, because it wanted to.
- `refused`: Linux said that something went wrong, or it took nothing at all.
- `quit`: the program is over, and left this number for whoever started it. 0 means that all went well. -/
inductive Event where
  | wrote (bytes : List Byte)
  | waited (nanos : Nat)
  | refused
  | quit (code : Byte)
  deriving DecidableEq, Repr

/-- **Math:** m(a), m(a + 1), …, m(a + n - 1) -/
def bytesAt (m : Mem 64) (a : Word) (n : Nat) : List Byte := (List.range n).map fun i => m (a + BitVec.ofNat 64 i)

/-- How many of `n` bytes come out.

**Math:** min(took, n) -/
def Reply.much (r : Reply) (n : Nat) : Nat := min r.took n

/-- **Math:** 2⁶⁴ - e if there's the error e, and min(took, n) otherwise

**English:** the number that the program gets back. Errors are the 4095 biggest ones. -/
def Reply.answer (r : Reply) (n : Nat) : Word := match r.error with
  | some e => - BitVec.ofNat 64 (e + 1)
  | none => BitVec.ofNat 64 (r.much n)

/-- **Math:** 2⁶⁴ - e if there's the error e, and 0 otherwise

**English:** the number that the program gets back after waiting. An error means that something woke it up too early. -/
def Reply.awake (r : Reply) : Word := match r.error with
  | some e => - BitVec.ofNat 64 (e + 1)
  | none => 0

/-- **English:** is this a no? Taking nothing of nothing is fine. -/
def Reply.no (r : Reply) (n : Nat) : Bool := r.error.isSome || (r.much n = 0 && n ≠ 0)

end LeanLean.Linux

namespace LeanLean.X86
open Linux

/-- The core of a program that runs by itself, together with what Linux is going to say, the next reply first, and whether the program has quit. Like `wrote` in `Core`, those two aren't
there for the program to see. -/
structure Process where
  core    : Core
  replies : Nat → Reply
  over    : Bool

/-- **English:** the two bytes of `syscall` are at `pc`, and the core didn't write them itself. -/
def Core.Asks (c : Core) (m : Mem 64) : Prop := m c.pc = 0x0f ∧ m (c.pc + 1) = 0x05 ∧ c.wrote c.pc = false ∧ c.wrote (c.pc + 1) = false

instance (c : Core) (m : Mem 64) : Decidable (c.Asks m) := by unfold Core.Asks; infer_instance

/-- What a program can ask Linux for. -/
inductive Wish where
  /-- Write the `n` bytes from the address `a` on to the standard output. -/
  | write (a : Word) (n : Nat)
  /-- Wait as long as the two numbers at the address `a` say: first the seconds, and then the nanoseconds on top. -/
  | wait (a : Word)
  /-- Quit, and leave this number. -/
  | quit (code : Byte)

/-- **Math:** rax = 1 and rdi = 1 mean write(rsi, rdx), rax = 35 and rsi = 0 mean wait(rdi), and rax = 231 means quit(rdi mod 2⁸)

**English:** `rax` says what the program wants. 1 is `write`, and then `rdi` says where to: 1 is the standard output. 35 is `nanosleep`, and with 0 in `rsi`, Linux doesn't write down how much was left when something
woke the program up. 231 is `exit_group`, which ends the whole program. Whoever started it
gets to see only the lowest eight bits of the number that it leaves. -/
def Core.wish (c : Core) : Option Wish :=
  if c.r rax = 1 then if c.r rdi = 1 then some (.write (c.r rsi) (c.r rdx).toNat) else none
  else if c.r rax = 35 then if c.r rsi = 0 then some (.wait (c.r rdi)) else none
  else if c.r rax = 231 then some (.quit ((c.r rdi).setWidth 8))
  else none

/-- **Math:** 10⁹ · s + n, where s is the number at a and n the one at a + 8 -/
def nanosAt (m : Mem 64) (a : Word) : Nat := 1000000000 * (wordAt m a).toNat + (wordAt m (a + 8)).toNat

/-- **Math:** able(m, wait(a)) means n < 10⁹ and s < 2⁶³, where s is the number at a and n the one at a + 8. The others always are.

**English:** the nanoseconds have to be less than one second, and Linux reads the seconds as a number that can be negative. We don't say what happens with anything else. -/
def Wish.Able (m : Mem 64) : Wish → Prop
  | .wait a => (wordAt m (a + 8)).toNat < 1000000000 ∧ (wordAt m a).toNat < 2 ^ 63
  | _ => True

instance (m : Mem 64) (w : Wish) : Decidable (w.Able m) := by unfold Wish.Able; split <;> infer_instance

/-- What the core is like when Linux is done: `rax` has the answer, `rcx` and `r11` have anything, nobody knows what's in the flags, and the rest is as it was. -/
def Core.back (c : Core) (answer rcx' r11' : Word) : Core :=
  { ((c.set rcx rcx').set 11 r11').set rax answer with pc := c.pc + 2, flags := .unknown }

/-- **Math:** write(a, n), with the next reply r, shows m(a), …, m(a + k - 1) for k = min(took(r), n), then `refused` if r is a no, and rax is the answer of r. wait(a) shows
how long that was, or `refused` if there's an error. quit(e) shows e, and then there's no next step. None of them changes the memory.

**English:** one step of Linux. -/
def Process.ask (p : Process) (m : Mem 64) : Wish → Process × List Event
  | .write a n =>
    let r := p.replies 0
    ({ p with core := p.core.back (r.answer n) r.rcx r.r11, replies := fun i => p.replies (i + 1) }, .wrote (bytesAt m a (r.much n)) :: if r.no n then [.refused] else [])
  | .wait a =>
    let r := p.replies 0
    ({ p with core := p.core.back r.awake r.rcx r.r11, replies := fun i => p.replies (i + 1) }, [if r.error.isSome then .refused else .waited (nanosAt m a)])
  | .quit code => ({ p with over := true }, [.quit code])

/-- **English:** the boxes that Linux looks at. -/
def Wish.looks : Wish → Word → Prop
  | .write a n => row a n
  | .wait a => row a 16
  | .quit _ => fun _ => False

/-- **Math:** step(p, m) is undefined if p has quit. Otherwise it's what `chip` does, and if that's undefined and the bytes of `syscall` are at pc, it's ask(p, m, w) if rax and the others say w, and able(m, w).

**English:** a chip with Linux, and one program on it. An instruction that `chip` knows does what it always does, and shows nothing. `syscall` does what Linux does. It reads its own two
bytes and what it's asked to write, or how long to wait. It writes nothing to memory. No box ever goes from the program to Linux or back: it only looks. -/
def process : Hardware 64 Event where
  Core := Process
  step := fun (p, m) =>
    if p.over then none else match here p.core m with
      | some i => some (({ p with core := (p.core.exec m i).1 }, (p.core.exec m i).2), [])
      | none => if p.core.Asks m then p.core.wish.bind fun w => if w.Able m then some (((p.ask m w).1, m), (p.ask m w).2) else none else none
  reads := fun (p, m) a => match here p.core m with
    | some i => row p.core.pc i.bytes.length a ∨ p.core.loads i a
    | none => row p.core.pc 2 a ∨ ∃ w, p.core.wish = some w ∧ w.looks a
  writes := fun (p, m) a => ∃ i, here p.core m = some i ∧ p.core.stores i a
  gives _ _ := False
  gets _ _ := False

/-- No instruction of `chip` has the bytes of `syscall`. So nothing here changes what `chip` says. -/
theorem not_ours {c : Core} {m : Mem 64} (asks : c.Asks m) : here c m = none := by
  cases h : here c m with
  | none => rfl
  | some i =>
    have fits := (Instr.decode_iff _ i).1 (Option.filter_eq_some_iff.1 h).1
    have h0 : ∀ k (hk : 0 < i.bytes.length), i.bytes[0] = k → k = 0x0f := fun k hk e => e ▸ (fits 0 hk).symm.trans (by simpa using asks.1)
    have h1 : ∀ k (hk : 1 < i.bytes.length), i.bytes[1] = k → k = 0x05 := fun k hk e => e ▸ (fits 1 hk).symm.trans asks.2.1
    have front : ∀ (w : Bool) (r b : Reg), Instr.front w r b ≠ 0x0f := by decide +kernel
    have pos : 0 < i.bytes.length := by cases i <;> simp [Instr.bytes]
    cases i with
    | call => exact absurd (h0 0xe8 pos rfl) (by decide)
    | jmp => exact absurd (h0 0xe9 pos rfl) (by decide)
    | jne => exact absurd (h1 0x85 (by simp [Instr.bytes]) rfl) (by decide)
    | jae => exact absurd (h1 0x83 (by simp [Instr.bytes]) rfl) (by decide)
    | ret => exact absurd (h0 0xc3 pos rfl) (by decide)
    | toPoint | ofPoint | order => exact absurd (h0 0x66 pos rfl) (by decide)
    | reckon | ask | ofWhole | toWhole => exact absurd (h0 0xf2 pos rfl) (by decide)
    | _ => exact absurd (h0 _ pos rfl) (front _ _ _)

end LeanLean.X86

namespace LeanLean.Hardware
variable {bits : Nat} {Event : Type}

/-- **Math:** start →* s, and the events on the way are es, in this order

**English:** the machine gets from `start` to `s`, and this is what somebody outside sees until then. -/
inductive Shows (h : Hardware bits Event) (start : h.S) : List Event → h.S → Prop where
  | here : h.Shows start [] start
  | next {s t : h.S} {es es' : List Event} : h.Shows start es s → h.step s = some (t, es') → h.Shows start (es ++ es') t

end LeanLean.Hardware
