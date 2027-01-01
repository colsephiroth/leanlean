import LeanLean.Programs.X86.MakeProgram
import Tests.X86.Choices

/-! Small whole programs, each a file that Linux can run, with nothing in it from Lean's runtime or from C. `scripts/chips/compare_linux.py` runs all of them. There's a bigger one in `Demo/`. `ProgramCheats.lean` tries to get wrong ones past the same promise. -/

namespace Tests.X86.Program
open LeanLean LeanLean.X86 Linux

/-- An ordinary Lean program. It runs as one too. -/
def main : IO Unit := IO.println (gcd 1071 462)

compile_program main

/-- **Math:** Prints(main.file, "21\n")

**English:** start the file, and it prints 21, ends the line and quits. The proof covers everything that the program does, from the first instruction to the last. -/
theorem main_prints : Prints main.file "21\n" := by
  have is : gcd 1071 462 = 21 := (gcd_eq ..).trans rfl
  have h := main.prints (by rw [is]; decide)
  rwa [is, show toString 21 ++ "\n" = "21\n" by decide] at h

/-- The whole file: 232 bytes that tell Linux what to do with it, 126 that start the program, 294 that make text out of a number, and 107 that work out the number. -/
example : main.file.length = 759 := by decide +kernel

/-- Linux can start it. So the promise isn't empty. -/
example (r x upper : Reg → Word) (flags : Flags) (replies : Nat → Reply) : ∃ i m, loads main.file = some i ∧ Starts i (⟨⟨r, i.entry, flags, fun _ => false, x, upper⟩, replies, false⟩, m) :=
  let ⟨i, is⟩ := main_prints.starts
  let ⟨m, start⟩ := can_start is r x upper flags replies
  ⟨i, m, is, start⟩

/-! ## A few more -/

/-- The sum of the numbers from 1 to ten thousand. This one calls itself for each of them and has something left to do each time, so it needs 320 kB of stack. The program brings its own, so it
doesn't depend on how much Linux would give it. -/
def tenThousand : IO Unit := IO.println (sumTo 10000)
compile_program tenThousand
example : Prints tenThousand.file (toString (sumTo 10000) ++ "\n") := tenThousand.prints

/-- The shortest text. -/
def zero : IO Unit := IO.println 0
compile_program zero
theorem zero_prints : Prints zero.file "0\n" := zero.prints

/-- And the longest one: 20 digits. -/
def biggest : IO Unit := do
  let x : UInt64 := 0
  IO.println (x.wrappingSub 1)
compile_program biggest
theorem biggest_prints : Prints biggest.file "18446744073709551615\n" := biggest.prints

/-! ## Several texts, with a wait after each -/

def top (xs : List UInt64) : String := match xs with
  | [] => "Go!\n"
  | x :: _ => toString x ++ "\n"
def rest (xs : List UInt64) : List UInt64 := match xs with
  | [] => []
  | _ :: xs => xs

/-- It counts down. What it goes through is a list, and it could be any type. -/
def countdown : IO Unit := do
  let mut left : List UInt64 := [3, 2, 1]
  for _ in [0:4] do
    IO.print (top left)
    IO.sleep 100
    left := rest left
compile_program countdown with 1 MB

/-- **Math:** Plays(countdown.file, print "3\n", wait 0.1 s, print "2\n", wait 0.1 s, print "1\n", wait 0.1 s, print "Go!\n", wait 0.1 s)

**English:** start the file, and it prints 3, 2, 1 and Go!, each on its own line, with at least a tenth of a second after each. Then it quits. -/
theorem countdown_plays : Plays countdown.file [.print "3\n", .wait 100000000, .print "2\n", .wait 100000000, .print "1\n", .wait 100000000, .print "Go!\n", .wait 100000000] := by
  have top_room (x : UInt64) (xs : List UInt64) (h : (toString x).utf8ByteSize ≤ 30) : top.room (x :: xs) ≤ 168 := by
    have : textNeed 32 1 ((toString x).utf8ByteSize + "\n".utf8ByteSize) ≤ 2 ^ 6 := rowRoom_le 6 (by decide) (by rw [show "\n".utf8ByteSize = 1 by decide]; omega)
    show 64 + (40 + textNeed 32 1 ((toString x).utf8ByteSize + "\n".utf8ByteSize)) ≤ 168
    omega
  have none_ : top.room [] = 40 := rfl
  exact countdown.plays (by
    have := top_room 3 [2, 1] (by decide); have := top_room 2 [1] (by decide); have := top_room 1 [] (by decide)
    simp only [reelRoom, rest.room, countdown.first.room, rest]; omega)

/-- All of them, with the normal program next to the file. -/
def all : List (String × IO Unit × List Byte) :=
  [("gcd", main, main.file), ("tenThousand", tenThousand, tenThousand.file), ("zero", zero, zero.file), ("biggest", biggest, biggest.file), ("countdown", countdown, countdown.file)]

/-! ## What the command says no to -/

/-- This one has to know how much memory to bring along. -/
def unsaid : IO Unit := do
  let mut left : List UInt64 := [3, 2, 1]
  for _ in [0:4] do
    IO.print (top left)
    IO.sleep 100
    left := rest left
/--
error: This program makes values, so say how much memory it brings along for them, like this:
  compile_program unsaid with 64 MB
-/
#guard_msgs in
compile_program unsaid
def one : IO Unit := IO.println 1
/-- error: Only a program that shows pictures brings memory along. -/
#guard_msgs in
compile_program one with 1 MB

def later : IO Unit := do
  let mut left : List UInt64 := [3, 2, 1]
  for _ in [0:[3, 2, 1].length] do
    IO.print (top left)
    IO.sleep 100
    left := rest left
/--
error: How many pictures there are has to be a number that's written there, and this is
  [3, 2, 1].length
-/
#guard_msgs in
compile_program later with 1 MB

def greets : IO Unit := do
  IO.println 1
  IO.println 2
/--
error: So far I can only make a program that prints one number, like this:
  def greets : IO Unit := IO.println (gcd 1071 462)
Or one that shows one picture after the other. The comment of `compile_program` has an example.
-/
#guard_msgs in
compile_program greets

def hello : IO Unit := IO.println "hello"
/--
error: So far a program can print a Nat or a UInt64, and this has the type
  String
-/
#guard_msgs in
compile_program hello

/-- Somebody else's idea of how to write a number. -/
def shout : IO Unit := @IO.println Nat ⟨fun n => toString n ++ "!"⟩ 7
/-- error: So far a program can only print a number the way Lean normally does. -/
#guard_msgs in
compile_program shout

def notAProgram : Nat := 7
/--
error: A program has the type IO Unit, and 'Tests.X86.Program.notAProgram' has the type
  Nat
-/
#guard_msgs in
compile_program notAProgram

end Tests.X86.Program
