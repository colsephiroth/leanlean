import LeanLean.X86.MakeProgram
import Tests.X86.Choices

/-! Whole programs, each a file that Linux can run, with nothing in it from Lean's runtime or from C. `lake exe program` writes the first one to the disk, and
`scripts/compare_linux.py` runs all of them. `ProgramCheats.lean` tries to get wrong ones past the same promise. -/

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

/-- The whole file: 232 bytes that tell Linux what to do with it, 126 that start the program, 310 that make text out of a number, and 111 that work out the number. -/
example : main.file.length = 779 := by decide +kernel

/-- Linux can start it. So the promise isn't empty. -/
example (r : Reg → Word) (flags : Flags) (replies : Nat → Reply) : ∃ i m, loads main.file = some i ∧ Starts i (⟨⟨r, i.entry, flags, fun _ => false⟩, replies, false⟩, m) :=
  let ⟨i, is⟩ := main_prints.starts
  let ⟨m, start⟩ := can_start is r flags replies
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

/-- All of them, with the normal program next to the file. -/
def all : List (String × IO Unit × List Byte) :=
  [("gcd", main, main.file), ("tenThousand", tenThousand, tenThousand.file), ("zero", zero, zero.file), ("biggest", biggest, biggest.file)]

/-! ## What the command says no to -/

def greets : IO Unit := do
  IO.println 1
  IO.println 2
/--
error: So far I can only make a program that prints one number, like this:
  def greets : IO Unit := IO.println (gcd 1071 462)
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
