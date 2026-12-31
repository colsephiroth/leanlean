Lean reads its own library from files, and writes what it built.

## Where to start

- **What Linux does:** `LeanLean/Machine/X86/Linux.lean`. Opening, reading, writing, closing and listing each need a line there, after Linux's own pages (`open(2)`, `read(2)`, `getdents64(2)`).
- **What Lean's own code asks for:** `Init/System/IO.lean` in Lean, from `IO.FS.Handle.mk` on.

## Done when

- A program that copies a file and one that lists a folder compile, with claims about what they do.
- Errors are ordinary ones: a file that isn't there gives the error that Lean gives.
- Each new line about Linux is compared with a real one by `compare_linux.py`, and stands in the README's list of what you have to trust.
