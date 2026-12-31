Most of the ordinary programs that we try miss nothing big but this.

## Where to start

- **How far it is:** `LeanLean/Programs/X86/MakeProgram.lean` makes two kinds of programs. Everything else gets "So far I can only make a program that prints one number".
- **What a whole program promises:** `Snippets/Programs.md`, "How it grows into any `main : IO Unit`".
- **What Linux does:** `LeanLean/Machine/X86/Linux.lean` knows how to write, wait and quit. Reading needs a line about what Linux does, and `Starts` has to say where the words of the command are.

## Done when

- `lake exe leanlean` makes a program out of a `main` that prints in a loop, reads a line, looks at its arguments, and ends with an exit code.
- Its claim says what comes out for each input.
- Each new line about Linux is compared with a real one by `compare_linux.py`, with wrong versions that it has to notice, and stands in the README's list of what you have to trust.
