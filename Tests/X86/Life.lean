import LeanLean.X86.MakeProgram
import Tests.X86.LifeMemory

/-! Game of Life as a whole program: a file that Linux can run, with nothing in it from Lean's runtime or from C. `lake exe program` writes it to the disk, and `scripts/compare_linux.py` runs it. The rules and the quick
functions are in `Tests/Life.lean`, with the proof that they agree. -/

namespace Life
open LeanLean LeanLean.X86 Linux

/-- An ordinary Lean program. It runs as one too. -/
def main : IO Unit := do
  let mut board := gun
  for _ in [0:840] do
    IO.print board.show
    IO.sleep 50
    board := board.next

compile_program main with 256 MB

/-- What the rules say that there is to see.

**Math:** film(n, w) = picture(22, w), wait, picture(22, life(w)), wait, …, picture(22, lifeⁿ⁻¹(w)), wait

**English:** the first `n` steps of a world, and 50 million nanoseconds after each picture. That's 0.05 seconds. -/
def film (n : Nat) (w : World) : List Act := (List.range n).flatMap fun k => [.print (picture 22 (Nat.repeat life k w)), .wait 50000000]

private theorem reel_is (n : Nat) (b : Board) (rows : b.rows.length = 44) : reel Board.show Board.next 50000000 n b = film n b.world := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have again (k : Nat) (w : World) : Nat.repeat life k (life w) = Nat.repeat life (k + 1) w := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.repeat, ih]; rfl
    rw [reel, ih _ (by rw [next_length, rows]), show_right, rows, next_right, film, film, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [again]; rfl

/-- `n` pictures and `n` steps, for boards with `rows` rows, if one picture needs `k` boxes at most. -/
private theorem enough {rows k : Nat} (each : ∀ b : Board, b.rows.length = rows → Board.show.room b ≤ k) :
    ∀ n (b : Board), b.rows.length = rows → reelRoom Board.next Board.show.room Board.next.room n b ≤ n * (k + (72 * rows + 96))
  | 0, _, _ => Nat.zero_le _
  | n + 1, b, h => by
    have := enough each n b.next (by rw [next_length, h]); have := each b h; have := next_room b
    rw [reelRoom, Nat.succ_mul]; rw [h] at this; omega

/-- **Math:** Plays(main.file, film(840, world(gun)))

**English:** start the file, and it shows the gun, then what the rules make of it, and so on, 840 pictures in all, with a wait of at least 0.05 seconds after each. Then it quits. Each cell in each picture is the way the
rules say, and the proof covers everything that the program does, from the first instruction to the last. `film` knows nothing about the quick functions: it's only about `life` and `picture`. -/
theorem main_plays : Plays main.file (film 840 gun.world) := by
  have rows : gun.rows.length = 44 := by decide
  rw [← reel_is 840 gun rows]
  exact main.plays (by have := enough show_room 840 gun rows; rw [gun_room]; omega)

/-- Linux can start it. So the promise isn't empty. -/
example (r : Reg → Word) (flags : Flags) (replies : Nat → Reply) : ∃ i m, loads main.file = some i ∧ Starts i (⟨⟨r, i.entry, flags, fun _ => false⟩, replies, false⟩, m) :=
  let ⟨i, is⟩ := main_plays.starts
  let ⟨m, start⟩ := can_start is r flags replies
  ⟨i, m, is, start⟩

/-- The whole file. -/
example : main.file.length = 44042 := by decide +kernel

/-! ## A short one

`scripts/compare_linux.py` goes through this one instruction by instruction. It has the smallest board, and the text in it is all that the program prints. -/

def tiny : Board := .row 7 (.row 2 .edge)
compile_def tiny

def short : IO Unit := do
  let mut board := tiny
  for _ in [0:2] do
    IO.print board.show
    IO.sleep 1
    board := board.next

compile_program short with 1 MB
theorem short_plays : Plays short.file (reel Board.show Board.next 1000000 2 tiny) := short.plays (by have := enough show_room_small 2 tiny rfl; have room : tiny.room = 48 := rfl; omega)

/-! ## What the command says no to -/

def unsaid : IO Unit := do
  let mut board := tiny
  for _ in [0:2] do
    IO.print board.show
    IO.sleep 1
    board := board.next

/--
error: This program makes values, so say how much memory it brings along for them, like this:
  compile_program unsaid with 64 MB
-/
#guard_msgs in
compile_program unsaid

def later : IO Unit := do
  let mut board := tiny
  for _ in [0:gun.rows.length] do
    IO.print board.show
    IO.sleep 1
    board := board.next
/--
error: How many pictures there are has to be a number that's written there, and this is
  gun.rows.length
-/
#guard_msgs in
compile_program later with 1 MB

def one : IO Unit := IO.println 1
/-- error: Only a program that shows pictures brings memory along. -/
#guard_msgs in
compile_program one with 1 MB

end Life
