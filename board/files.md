Lean reads its own library from files, and writes what it built.

## Where to start

- **What Linux does:** `LeanLean/Machine/X86/Linux.lean`. Opening, reading, writing, closing and listing each need a line there, after Linux's own pages (`open(2)`, `read(2)`, `getdents64(2)`).
- **What Lean's own code asks for:** `Init/System/IO.lean` in Lean, from `IO.FS.Handle.mk` on.

## What to settle first

What a program asks for, without Linux in it. "Any main: read, print, and say what went wrong" says why, and does the same for printing. For files that's what a path is, what's in a file, and what can go wrong. How Linux opens one, with its flags and its numbers, stays in `Linux.lean`.

- **Errors:** Lean's own `IO.Error` has a number from the system in nearly every case, `osCode`. So a claim has to say which part is the same everywhere, like "this file isn't there", and which number Linux puts next to it.
- **No files at all:** a computer without an operating system may have none. Then a program that needs them shouldn't build for it.
- **What needs no system:** cutting a text into lines, or putting a path together, works anywhere. So it doesn't belong with the functions that open files, which go in the library System.

## Done when

- A program that copies a file and one that lists a folder compile, with claims about what they do.
- Errors are ordinary ones: a file that isn't there gives the error that Lean gives.
- Each new line about Linux is compared with a real one by `compare_linux.py`, and stands in `TRUST.md`, the list of what you have to trust.
