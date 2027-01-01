import LeanLean.Programs.X86.MakeProgram
import Demo.Memory

/-! Game of Life as a whole program: a file that Linux can run, with nothing in it from Lean's runtime or from C. `lake exe leanlean Demo/Program.lean --out life` writes it to the disk. The rules and the quick
functions are in `Demo/Life.lean`, with the proof that they agree. -/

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

private theorem enough : ∀ n (b : Board), b.rows.length = 44 → reelRoom Board.next Board.show.room Board.next.room n b ≤ n * 310880
  | 0, _, _ => Nat.zero_le _
  | n + 1, b, rows => by
    have := enough n b.next (by rw [next_length, rows]); have := show_room b rows; have := next_room b
    rw [reelRoom]; omega

/-- **Math:** Plays(main.file, film(840, world(gun)))

**English:** start the file, and it shows the gun, then what the rules make of it, and so on, 840 pictures in all, with a wait of at least 0.05 seconds after each. Then it quits. Each cell in each picture is the way the
rules say, and the proof covers everything that the program does, from the first instruction to the last. `film` knows nothing about the quick functions: it's only about `life` and `picture`. -/
theorem main_plays : Plays main.file (film 840 gun.world) := by
  have rows : gun.rows.length = 44 := by decide
  rw [← reel_is 840 gun rows]
  exact main.plays (by have := enough 840 gun rows; rw [gun_room]; omega)

/-- Linux can start it. So the promise isn't empty. -/
example (r x upper : Reg → Word) (flags : Flags) (replies : Nat → Reply) : ∃ i m, loads main.file = some i ∧ Starts i (⟨⟨r, i.entry, flags, fun _ => false, x, upper⟩, replies, false⟩, m) :=
  let ⟨i, is⟩ := main_plays.starts
  let ⟨m, start⟩ := can_start is r x upper flags replies
  ⟨i, m, is, start⟩

/-- The whole file: about 20 kB, and that's what the README and the site say. It isn't the exact number, because that changes with nearly everything we do to the compiler. The compiler says it when it writes the file. -/
example : 15000 < main.file.length ∧ main.file.length < 25000 := by decide +kernel

end Life
