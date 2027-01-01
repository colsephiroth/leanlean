Lean needs gigabytes for a large file and little for a small one, and nobody knows beforehand.

## Where to start

- **How it is today:** the number after `with` in `compile_program main with 64 MB`. `LeanLean/Machine/X86/File.lean` writes it into the file, and Linux hands over one block when the program starts.
- **The pool:** `LeanLean/Runtime/Alloc/Pool.lean`, and `Fine` in `Books.lean`: which boxes belong to it. It's one piece of memory in a row.
- **What Linux does:** `LeanLean/Machine/X86/Linux.lean`. Asking for more (`mmap(2)`) has no meaning there yet.

## What to settle first

If the pool may be in more than one piece, or if it stays one long row that gets longer. Claims talk about the pool everywhere, so this choice decides how much else has to change. Say which one you'd take and why, in a draft pull request, before you build on it.

The pool shouldn't know who gives it more. It asks for so many boxes, and it gets a block or a no. `mmap` is how Linux answers that. On a computer without an operating system, there's only what's built in, so at some point the answer there is always no. "Any main: read, print, and say what went wrong" has more about keeping the two apart.

## Done when

- A program that starts with little memory makes a list that doesn't fit in there, and goes on.
- If Linux says no, the program gets the ordinary error for no room.
- The new line about Linux is compared with a real one by `compare_linux.py`, and stands in `TRUST.md`, the list of what you have to trust.
