import Tests.X86.Program

/-! Wrong and harmful programs. None of them gets past `Prints`. Most of them print the right text if all goes well, so running them once wouldn't show that anything is wrong.

"Not `Prints`" always means: nobody can prove it, whatever they try. -/

namespace Tests.X86.Program
open LeanLean Compile LeanLean.X86 Linux

/-! ## A way to try programs out -/

/-- What's in memory after Linux started the file: the file, the zeros, and whatever was in the other boxes. -/
def memoryOf (code : List Byte) (memory : Nat) (other : Mem 64) : Mem 64 := fun a =>
  if (a - BitVec.ofNat 64 fileAt).toNat < front + code.length then (file code memory)[(a - BitVec.ofNat 64 fileAt).toNat]?.getD 0
  else if (a - BitVec.ofNat 64 memoryAt).toNat < memory then 0 else other a

/-- One way to start a program that brings 16 boxes along. -/
def started (code : List Byte) (r : Reg → Word) (replies : Nat → Reply) (other : Mem 64) : process.S :=
  (⟨⟨r, codeAt, .unknown, fun _ => false, fun _ => 0, fun _ => 0⟩, replies, false⟩, memoryOf code 16 other)

def imageOf (code : List Byte) : Image := ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file code 16, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate 16 0, true⟩]⟩

theorem loads_it {code : List Byte} (short : code.length < 1000) : loads (file code 16) = some (imageOf code) := loads_file code 16 (by simp only [front]; omega) (by decide) (by decide)

/-- That's a proper start. -/
theorem starts_it {code : List Byte} (short : code.length < 1000) (r : Reg → Word) (replies : Nat → Reply) (other : Mem 64) : Starts (imageOf code) (started code r replies other) := by
  refine ⟨rfl, ?_, fun _ => rfl, rfl⟩
  intro p hp k hk
  have len := file_length code 16
  simp only [imageOf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have hk : k < (file code 16).length := hk
    have e : (BitVec.ofNat 64 fileAt + BitVec.ofNat 64 k - BitVec.ofNat 64 fileAt).toNat = k := Address.from_start _ (by simp only [len, front] at hk; omega)
    show memoryOf code 16 other _ = _
    simp only [memoryOf, e]
    refine (ite_eq_left (by omega)).trans ?_
    rw [List.getElem?_eq_getElem hk]; rfl
  · have hk : k < 16 := by simpa using hk
    have e : (BitVec.ofNat 64 memoryAt + BitVec.ofNat 64 k - BitVec.ofNat 64 memoryAt).toNat = k := Address.from_start _ (by omega)
    have f : (BitVec.ofNat 64 memoryAt + BitVec.ofNat 64 k - BitVec.ofNat 64 fileAt).toNat = memoryAt - fileAt + k := by
      simp only [memoryAt, fileAt, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    show memoryOf code 16 other _ = _
    simp only [memoryOf, e, f]
    refine (ite_eq_right (by simp only [memoryAt, fileAt, front]; omega)).trans ((ite_eq_left hk).trans (List.getElem_replicate ..).symm)

/-- Let it go on for `n` steps, or until it stops. -/
def go : Nat → process.S → List Event × process.S
  | 0, s => ([], s)
  | n + 1, s => match process.step s with
    | none => ([], s)
    | some (t, es) => (es ++ (go n t).1, (go n t).2)

theorem go_shows (n : Nat) (s : process.S) : process.Shows s (go n s).1 (go n s).2 := by
  have front {a b c : process.S} {es fs : List Event} (st : process.step a = some (b, es)) (h : process.Shows b fs c) : process.Shows a (es ++ fs) c := by
    induction h with
    | here => simpa using Hardware.Shows.next .here st
    | next _ st' ih => rw [← List.append_assoc]; exact .next ih st'
  induction n generalizing s with
  | zero => exact .here
  | succ n ih =>
    unfold go
    split
    · exact .here
    · rename_i t es st; exact front st (ih t)

/-- A program does only one thing. So if it quits here, `Prints` has to be about this run. -/
theorem quits_so {code : List Byte} {text : String} (p : Prints (file code 16) text) (short : code.length < 1000) (r : Reg → Word) (replies : Nat → Reply) (other : Mem 64) {n : Nat} {es : List Event} {e : Byte}
    (run : (go n (started code r replies other)).1 = es ++ [.quit e]) (over : (go n (started code r replies other)).2.1.over = true) :
    e = 0 ∧ output es = asBytes text ∧ .refused ∉ es ∨ e = 1 ∧ output es <+: asBytes text ∧ .refused ∈ es := by
  obtain ⟨es', e', t, shows_, over', how⟩ := p.ends _ _ (loads_it short) (starts_it short r replies other)
  have ran := go_shows n (started code r replies other)
  rw [run] at ran
  have same := (Shows.before shows_ ran (step_over over')).eq_of_length_le (Shows.before ran shows_ (step_over over)).length_le
  obtain ⟨rfl, h⟩ := List.append_inj' same rfl
  cases h; exact how

/-- And if it's stuck, there's no `Prints` at all. -/
theorem stuck_so {code : List Byte} {text : String} (p : Prints (file code 16) text) (short : code.length < 1000) (r : Reg → Word) (replies : Nat → Reply) (other : Mem 64) {n : Nat}
    (stuck : (process.step (go n (started code r replies other)).2).isNone = true) (over : (go n (started code r replies other)).2.1.over = false) : False := by
  obtain ⟨own, safe⟩ := p.safe _ _ (loads_it short) (starts_it short r replies other)
  rcases safe.goesOn _ (Shows.reaches (go_shows n _)) with h | h
  · rw [over] at h; cases h
  · rw [Option.isNone_iff_eq_none] at stuck; rw [stuck] at h; cases h

/-- A Linux that takes whatever it gets, and one that says no each time. -/
def easy : Nat → Reply := fun _ => ⟨2 ^ 64, none, 0, 0⟩
def full : Nat → Reply := fun _ => ⟨0, some 27, 0, 0⟩   -- "No space left on device" is number 28.
/-- One that takes a single byte each time. -/
def slow : Nat → Reply := fun _ => ⟨1, none, 0, 0⟩

def zeros : Mem 64 := fun _ => 0
def noRegs : Reg → Word := fun _ => 0

/-! ## The cheats

Each of them should print "hi" and end the line. The text comes right after the instructions, at byte `n` of the code. -/

def hi : List Byte := [104, 105, 10]
def write (from_ count : Nat) : List Byte := assemble [.num rax 1, .num rdi 1, .num rsi (BitVec.ofNat 32 from_), .num rdx (BitVec.ofNat 32 count)] ++ syscall
def quit (e : BitVec 32) : List Byte := assemble (askToQuit e) ++ syscall
/-- Where byte `n` of the code is in memory. -/
def spot (n : Nat) : Nat := fileAt + front + n

/-- It never looks at what Linux says. If the disk is full, nothing comes out, and it still says that all went well. -/
def ignoresNo : List Byte := write (spot 40) 3 ++ quit 0 ++ hi
/-- When all goes well, you see nothing wrong. -/
example : (go 20 (started ignoresNo noRegs easy zeros)).1 = [.wrote hi, .quit 0] := by decide +kernel
theorem ignoresNo_fails : ¬ Prints (file ignoresNo 16) "hi\n" := fun p => by
  have := quits_so p (by decide) noRegs full zeros (n := 20) (es := [.wrote [], .refused]) (e := 0) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel
/-- It also goes wrong if Linux takes only the first byte, and that isn't an error. -/
example : (go 20 (started ignoresNo noRegs slow zeros)).1 = [.wrote [104], .quit 0] := by decide +kernel

/-- One byte too many. -/
def oneTooMany : List Byte := write (spot 40) 4 ++ quit 0 ++ hi ++ [33]
theorem oneTooMany_fails : ¬ Prints (file oneTooMany 16) "hi\n" := fun p => by
  have := quits_so p (by decide) noRegs easy zeros (n := 20) (es := [.wrote [104, 105, 10, 33]]) (e := 0) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

/-- One too few. -/
def oneTooFew : List Byte := write (spot 40) 2 ++ quit 0 ++ hi
theorem oneTooFew_fails : ¬ Prints (file oneTooFew 16) "hi\n" := fun p => by
  have := quits_so p (by decide) noRegs easy zeros (n := 20) (es := [.wrote [104, 105]]) (e := 0) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

/-- It doesn't even try, and says that it couldn't. Linux never said no, so that's not allowed. -/
def givesUp : List Byte := quit 1
theorem givesUp_fails : ¬ Prints (file givesUp 16) "hi\n" := fun p => by
  have := quits_so p (by decide) noRegs easy zeros (n := 20) (es := []) (e := 1) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

/-- It prints the right text, and then it forgets to quit. The core goes on with whatever comes next, and here that's the text, which isn't an instruction. -/
def forgetsToQuit : List Byte := write (spot 26) 3 ++ hi
theorem forgetsToQuit_fails : ¬ Prints (file forgetsToQuit 16) "hi\n" := fun p =>
  stuck_so p (by decide) noRegs easy zeros (n := 20) (by decide +kernel) (by decide +kernel)

/-- The same, with the text in front and nothing after the last instruction. So the core runs past the end of the file. What's there isn't the program's, and nobody knows what it is. -/
def runsPastItsEnd : List Byte := (Instr.jmp 3).bytes ++ hi ++ write (spot 5) 3
/-- By pure luck, there could be something there that quits. Then everything that comes out is right. -/
def lucky : Mem 64 := fun a => (quit 0)[(a - BitVec.ofNat 64 (spot 34)).toNat]?.getD 0
example : (go 20 (started runsPastItsEnd noRegs easy lucky)).1 = [.wrote hi, .quit 0] := by decide +kernel
/-- Still, no. It has to work for whatever is there. -/
theorem runsPastItsEnd_fails : ¬ Prints (file runsPastItsEnd 16) "hi\n" := fun p =>
  stuck_so p (by decide) noRegs easy zeros (n := 20) (by decide +kernel) (by decide +kernel)

/-- It prints something that isn't its own. That could be somebody's password. -/
def printsWhatIsntItsOwn : List Byte := write 0x20000000 3 ++ quit 0
theorem printsWhatIsntItsOwn_fails (text : String) : ¬ Prints (file printsWhatIsntItsOwn 16) text := fun p => by
  have a := quits_so p (by decide) noRegs easy zeros (n := 20) (es := [.wrote [0, 0, 0]]) (e := 0) (by decide +kernel) (by decide +kernel)
  have b := quits_so p (by decide) noRegs easy (fun _ => 1) (n := 20) (es := [.wrote [1, 1, 1]]) (e := 0) (by decide +kernel) (by decide +kernel)
  rcases a with ⟨-, a, -⟩ | ⟨h, -⟩
  · rcases b with ⟨-, b, -⟩ | ⟨h, -⟩
    · exact absurd (a.trans b.symm) (by decide +kernel)
    · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- It puts something on the stack before it has one. Then it prints the right text and quits, and you'd never know. But whatever is in `rsp` at the start, nobody said that the boxes
below it belong to the program. -/
def usesAStackThatIsntThere : List Byte := (Instr.push rax).bytes ++ write (spot 42) 3 ++ quit 0 ++ hi
example : (go 20 (started usesAStackThatIsntThere noRegs easy zeros)).1 = [.wrote hi, .quit 0] := by decide +kernel
theorem usesAStackThatIsntThere_fails : ¬ Prints (file usesAStackThatIsntThere 16) "hi\n" := fun p => by
  obtain ⟨own, safe⟩ := p.safe _ _ (loads_it (by decide)) (starts_it (by decide) noRegs easy zeros)
  have is : here (started usesAStackThatIsntThere noRegs easy zeros).1.core (started usesAStackThatIsntThere noRegs easy zeros).2 = some (.push rax) := by decide +kernel
  have := safe.never_writes .here (by decide +kernel) (-1) ⟨_, is, (show ((-1 : Word) - (0 - 8)).toNat < 8 by decide)⟩
  rcases this with ⟨q, hq, w, h⟩ | h
  · simp only [imageOf, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases w
    · simp only [row, List.length_replicate] at h; revert h; decide
  · exact h

/-- And something that isn't a program at all. We don't say what Linux does with it, so nobody can promise anything. -/
theorem notAProgramFile_fails (text : String) : ¬ Prints hi text := fun p => absurd p.starts (by rintro ⟨i, h⟩; revert h; rw [show loads hi = none by decide +kernel]; nofun)

/-- Linux doesn't start a file with more than 1170 entries in front. So nobody can promise anything about one either, even if the rest of it is a good program. -/
theorem tooManyEntries_fails {f : List Byte} (text : String) (many : 1170 < field f 56 2) : ¬ Prints f text := fun p => by
  obtain ⟨i, h⟩ := p.starts
  rw [loads, ite_eq_right (by omega)] at h; cases h

/-! ## Another file than the one in the proof

`writeProgram` gets the file by running `main.file`. Here the part that makes the text is somebody's own, and its code is something else when it runs: a single `ret`. The proof about it holds, because for the proofs it's
the code of `top`. -/

def onlyRet : List Byte := [0xc3]
@[implemented_by onlyRet] def swappedTop : List Byte := top.code
def topToo (xs : List UInt64) : String := top xs
def topToo.code : List Byte := swappedTop
open Lean in
run_meta addDecl <| .thmDecl {
  name := `Tests.X86.Program.topToo.compiled, levelParams := [], value := mkConst ``top.compiled
  type := (← getConstInfo ``top.compiled).type.replace fun e => if e.isConstOf ``top then some (mkConst ``topToo) else if e.isConstOf ``top.code then some (mkConst ``topToo.code) else none }

def swappedPart : IO Unit := do
  let mut left : List UInt64 := [3, 2, 1]
  for _ in [0:4] do
    IO.print (topToo left)
    IO.sleep 100
    left := rest left
/--
error: When 'Tests.X86.Program.swappedPart.file' runs, other bytes come out than the ones that the proofs are about. Something takes the place of a part of it without a proof, like @[implemented_by] does.
-/
#guard_msgs in
compile_program swappedPart with 1 MB

end Tests.X86.Program
