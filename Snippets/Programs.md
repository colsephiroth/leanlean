# Layer 6: programs, and what they may reach

*A chapter of the design. [README.md](../README.md#the-layers) has the rest.*

## A whole program

You write a normal Lean program, and it runs as one. This one plays Conway's Game of Life on the screen:

```lean
def main : IO Unit := do
  let mut board := gun
  for _ in [0:840] do
    IO.print board.show
    IO.sleep 50
    board := board.next

compile_program main with 256 MB
```

- **Math:** let b₀ = gun and bₖ₊₁ = next(bₖ). For k = 0, …, 839, in this order, the program prints show(bₖ) and waits 0.05 seconds.
- **English:** `gun` is a pattern that sends out a new glider every 30 steps. `main.file` is a program file of about 20 kB that does the same as this `main`. There's nothing in it from Lean's runtime or from C: it makes its own boards and strings, and cleans up behind itself. It asks for 256 MB of memory, and uses very little of that. The proof counts every new block as if nobody ever used it again.

The rules are written down the way anybody would tell them:

```lean
abbrev World := Int → Int → Bool

def neighbors (w : World) (r c : Int) : Nat :=
  [w (r - 1) (c - 1), w (r - 1) c, w (r - 1) (c + 1),
   w r       (c - 1),              w r       (c + 1),
   w (r + 1) (c - 1), w (r + 1) c, w (r + 1) (c + 1)].count true

def life (w : World) : World := fun r c =>
  match neighbors w r c with
  | 2 => w r c
  | 3 => true
  | _ => false
```

- **Math:** neighbors(w, r, c) = |{(i, j) ∈ {−1, 0, 1}² ∖ {(0, 0)} : w(r + i, c + j)}|. Then life(w)(r, c) is true if that's 3, it's w(r, c) if that's 2, and else it's false.
- **English:** the world is a plane without an end, and each cell is alive or not. With three neighbors a cell is alive next, with two it stays as it is, and with any other number it's dead.

The program doesn't do it like that, because it would take too long. A row of its board is 64 cells in one number, and `board.next` adds up the neighbors of all 64 at once. `board.show` makes the letters right out of those bits. Both are proved to be the same as the plain way, for every board:

```lean
theorem next_right (b : Board) : b.next.world = life b.world
theorem show_right (b : Board) : b.show = picture (b.rows.length / 2) b.world
```

- **Math:** world(next(b)) = life(world(b)), and show(b) = picture(⌊n / 2⌋, world(b)) for a board b with n rows
- **English:** `b.world` is the whole plane, covered with copies of the board. So whoever leaves on the right comes back in on the left. `picture` says which letter goes where: each letter shows two cells, one above the other.

With that, the promise of the whole file says nothing about how it's done. It's only about the rules and the pictures:

```lean
def film (n : Nat) (w : World) : List Act := (List.range n).flatMap fun k => [.print (picture 22 (Nat.repeat life k w)), .wait 50000000]

theorem main_plays : Plays main.file (film 840 gun.world)
```

- **Math:** film(n, w) = picture(22, w), wait, picture(22, life(w)), wait, …, picture(22, lifeⁿ⁻¹(w)), wait. The theorem says Plays(main.file, film(840, world(gun))).
- **English:** start the file, and it shows the gun, then what the rules make of it, and so on, 840 pictures in all, and waits for at least 50 million nanoseconds after each. Then it quits. The proof covers everything from the first instruction to the last. Only Linux and the chip are left to trust, and that the window on the screen shows a text the way it should.

A program has nobody to go back to, so it needs another promise than a function:

```lean
structure Plays (file : List Byte) (acts : List Act) : Prop where
  starts : ∃ i, loads file = some i
  ends : ∀ i s, loads file = some i → Starts i s → ∃ es code t, process.Shows s (es ++ [.quit code]) t ∧ t.1.over = true ∧
    (code = 0 ∧ seen es = acts.flatMap Act.marks ∧ .refused ∉ es ∨ code = 1 ∧ seen es <+: acts.flatMap Act.marks ∧ .refused ∈ es)
  safe : ∀ i s, loads file = some i → Starts i s → ∃ own, Safe process i.owns i.lent nothing (fun t => t.1.over = true) s own
  stays : ∀ i s, loads file = some i → Starts i s → ∀ u, process.Reaches s u → u.1.over = true ∨ i.lent u.1.core.pc
```

- **Math:** let i = loads(file), and let w be the bytes and the waits of acts, one after the other. For every start s of i and all replies, the program shows some events es, then quit(e), and that's the end. Either e = 0, seen(es) = w and refused ∉ es, or e = 1, seen(es) is the beginning of w and refused ∈ es. The run is Safe, with the memory from the file handed over and the file itself lent, and pc is in the file until the end.
- **English:** it does all of that in this order and leaves 0 behind. If Linux says no on the way, it stops right there and leaves 1. So a 0 means that everything came out, and a program can't make up an error either. That's more than a normal Lean program does: if the disk is full, a program that prints one number leaves 0, and nothing came out. At the start, the registers can have anything in them.

If Linux does stop it in the middle, what came out so far is still right:

```lean
theorem Plays.so_far {file : List Byte} {acts : List Act} (p : Plays file acts) {i : Image} {s u : process.S} (is : loads file = some i) (start : Starts i s) {es : List Event}
    (run : process.Shows s es u) : seen es <+: acts.flatMap Act.marks
```

- **Math:** if start →\* u shows es, then seen(es) is the beginning of the bytes and waits of acts
- **English:** at any moment, what came out is the first part of all that and nothing else.

**What it can do so far:** two kinds of programs. One kind prints a single `Nat` or `UInt64` with `IO.println`, like the one in `Tests/X86/Program.lean` that works out a `gcd`. Its promise is called `Prints`, and that file has 759 bytes. The other kind looks like the one above, with any `first`, `look` and `next` that `compile_def` can make values with, any number of pictures and any time to wait. `main.plays` has a condition then: all the new values have to fit in the memory that the program brings along. What's after `with` says how much that is.

**How it works:** some bytes come first, 126 for a number and 293 for pictures. They set up the stack and the memory for values, call the compiled functions, ask Linux to write until it's all gone, and to wait. These bytes are written by hand, and proved once for all functions. So `compile_program` only has to put the pieces together. The two functions that make text out of a number are in `Decimal.lean`, with a proof that they do what Lean's own `toString` does.

**From a Lean file to the program:** `lake exe leanlean FILE.lean` does all of this from outside of Lean, and writes the file to the disk. Before that, con-leche has to accept everything that the claim rests on. The [README](../README.md#make-a-program-of-your-own) says how.

**How it grows into any `main : IO Unit`:** Lean itself doesn't say what `IO.print` and `IO.sleep` do. Those are pieces of C with no meaning in Lean. So the claim is about what comes out, and says nothing about `main`. The command puts in what everybody knows about them. A bigger program does more such things, with something to work out in between, and what it does next can depend on what Linux said. That's a list of wishes, just like `Asks` for memory. `process`, `loads` and the loop that writes stay as they are, and each new wish needs a line about what Linux does. The words of the command come from the stack that Linux makes, and `Starts` doesn't say so yet.

## What a program may reach

This part is a sketch. Nothing in it is built yet, so there's no such command so far:

```
run oldProgram (only := [folder "photos"])
```

- **Math:** reach(oldProgram) ⊆ {photos} ⊆ reach(whoever runs it)
- **English:** it can reach at most what you gave it, and you can't give more than you have.

A function's first line says what it **needs**. The caller decides what it **gets**. So `IO` no longer means the whole computer. It means whatever was handed over.

- **New code:** Lean refuses to build a program that reaches past its limits.
- **Old `IO` code:** our runtime refuses while it runs, and the program gets an error, which `IO` already allows for.
- **Code with no proof at all:** a kernel keeps the permission itself and gives out a capability, a ticket that it checks on every use and can stop honoring.

Memory, devices, files, the network and processor time all work the same way: things you hold, lend, split or hand over.
