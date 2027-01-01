Some programs don't need to care how a file gets read or where the words of a command are. They want to say what they do, and Lean has no short way for some of that. Basics is a small library for it.

Go's standard library is the example: most programs need little besides it. Ours is in two parts. Basics is the small one that most programs use, and each thing in Extras does one bigger job. "Extras: a library for bigger jobs that Lean doesn't have" is about that one.

## What goes in it

- **Something that Lean doesn't have.** By rule 1 in `CONTRIBUTING.md`, Lean's way comes first. So look through `Init` and `Std` before you write something.
- **Something that most programs want.** These are examples, and nobody has decided on one: going through a file line by line, options on the command line, and errors that say what went wrong and where.
- **A thing at a time.** By rule 8, it goes in when one of our own programs uses it. That's why this waits for "Any main: read, print, and say what went wrong": before that, our programs can't read anything.

## Where it stands among the others

- **Core, Alloc and System** are what compiled code needs while it runs. `compile_def` uses them, and nobody has to know about them to write a program.
- **Basics is for whoever writes a program.** It's ordinary Lean. Its files import only Lean, so anybody can use it with normal Lean, and `compile_def` compiles it like any other Lean.
- **Extras may use Basics,** and never the other way around.

Each function says in math and in plain English what it promises, and the proof is there. Nothing is `partial`, and nothing panics.

## What to settle first

- **Where's the line to Extras?** For now it goes like this: what most programs use is in Basics, and one bigger job, like reading HTML, is in Extras. Ask @colsephiroth when something could be in both.
- **Where do the files go?** We'd put them in a folder next to `LeanLean`, like the demo, so that it's easy to see that nothing in the compiler uses them. But unlike the demo, we'd have the normal build check it.
- **Which thing is first?** The one that the first program with a real `main` misses most.

## Where to start

- **What Lean has:** `Init/System/IO.lean` for files and the command line. `IO.FS.lines` reads a whole file at once, and `IO.FS.Handle.getLine` reads one line. Lake has `Lake/Util/Cli.lean` for options, but only for itself.
- **A library of its own in the build:** `Demo` in `lakefile.toml`. `fromBelow` in `Checks.lean` checks who imports whom, and it doesn't know about a library outside of `LeanLean` yet.

## Done when

- One of our own programs uses something from it, and compiles whole.
- What's in it has its math, its plain English and its proofs, and con-leche has accepted them all.
- It builds with Lean alone. If one of its files imports something from LeanLean or Extras, or if LeanLean imports one of them, the build stops. Try both once, and say so in the pull request.
- The README says what it's for, under "Where everything is".
