import LeanLean

/-! A tiny made-up machine to try `Safe` on. It isn't Arm. A program is a list of instructions, and there is one register. -/

namespace Tests
open LeanLean

inductive Instr where
  /-- Copy a box into the register. -/
  | load (a : Word)
  /-- Copy the register into a box. -/
  | store (a : Word)
  /-- Show the register to the outside. -/
  | say
  /-- Hand a box to somebody else. -/
  | give (a : Word)
  /-- Report that somebody else handed over a box. -/
  | get (a : Word)
  /-- Use a device at an address, without changing a byte. -/
  | use (a : Word)
  /-- Do something that has no meaning. -/
  | garbage

inductive Seen where
  | said (b : Byte) | gave (a : Word) | got (a : Word) | used (a : Word)

def toy : Hardware 64 Seen where
  Core := List Instr × Byte
  step
    | ((.load a :: rest, _), m) => some (((rest, m a), m), [])
    | ((.store a :: rest, r), m) => some (((rest, r), fun x => if x = a then r else m x), [])
    | ((.say :: rest, r), m) => some (((rest, r), m), [.said r])
    | ((.give a :: rest, r), m) => some (((rest, r), m), [.gave a])
    | ((.get a :: rest, r), m) => some (((rest, r), m), [.got a])
    | ((.use a :: rest, r), m) => some (((rest, r), m), [.used a])
    | ((.garbage :: _, _), _) => none
    | (([], _), _) => none
  reads
    | ((.load a :: _, _), _), b => b = a
    | _, _ => False
  writes
    | ((.store a :: _, _), _), b | ((.use a :: _, _), _), b => b = a
    | _, _ => False
  gives e a := e = .gave a
  gets e a := e = .got a

/-- A program at its start: 7 in the register, and 0 in every box. -/
def start (prog : List Instr) : toy.S := ((prog, 7), fun _ => 0)

/-- The proper end: no instructions left. -/
def finished (s : toy.S) : Prop := s.1.1 = []

/-- What every program here is handed: box 0 and nothing else. -/
def boxZero : Word → Prop := fun a => a = 0

/-- What every program here is lent: box 2 and nothing else. -/
def boxTwo : Word → Prop := fun a => a = 2

/-- Somebody can prove this program Safe, whatever they claim it owns. -/
def CanBeSafe (prog : List Instr) (later : Word → Prop := nothing) : Prop :=
  ∃ own, Safe toy boxZero boxTwo later finished (start prog) own

end Tests
