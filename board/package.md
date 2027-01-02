A signature says who made a file. It doesn't say that the file is right, so you still trust whoever signed it. A proof says what the file does, and anybody can check it again.

This piece is about one program or one library at a time. "A proof about the compiler: nothing wrong comes out" is about all programs at once. The compiler is a program too, so that proof would travel in a package like this.

## What's in a package

- **The claim:** what the program does, like "it prints 21 and quits". For a library, one for each function.
- **The proof,** with every definition and proof under it that doesn't come from Lean or LeanLean. You have those two yourself.
- **The bytes.** They need no place of their own, because they're written out in the proof.

It's a text that only gets read. So there's no Lean file in it, and nothing that Lean would run, like a tactic.

## What's there already

This is how it was on January 1, 2027.

- **Our own command does it on the way.** `lake exe leanlean` takes nothing from your Lean file but such a text, with the claim at its end. It gives that to con-leche, and takes the bytes out of the proof. But nobody can save that text, and the command always starts from a Lean file, which can run anything. If all you have is the finished program, [you take somebody's word](https://github.com/colsephiroth/leanlean/blob/main/TRUST.md#what-you-have-to-trust) that its proof was checked. That's point 4 there.
- **Lean has the same for theorems.** `leanexport` writes the text, and `lake check --from-export` goes over it. `lake comparator` also asks if it proves a claim that you wrote down yourself, and so does `con-leche --compare`. We tried that one with a small theorem: it said yes, and it said no as soon as our claim was another one.
- **con-leche has a proof about that too.** [`main_compare_json_model`](https://github.com/leanprover/con-leche/blob/61dd3abd7ed891256ca75f5033a3653f2f3d0179/ConLeche/MainTheorem.lean) says: after a yes, there's a world of sets in which everything in your own file is true, with your claim in it. What the other file says about itself doesn't matter.

Lean's tools know nothing about programs. So what's missing is the way from such a text to a program on the disk.

## What's left to trust

Everything on [the list](https://github.com/colsephiroth/leanlean/blob/main/TRUST.md) that the claim rests on: the chip, Linux, con-leche, and that the claim says what you think. Whoever made the package isn't on it, and neither is their compiler.

What checks the package isn't small. It's con-leche and a part of LeanLean, and Lean's own compiler made both. That changes once LeanLean can compile them.

## What to settle first

- **Whose claim is it?** A proof can be right about something that you never asked for. Either the package brings the claim and you read it, as our command shows it today, or you write it first and the package has to prove that one. We'd have both. The second one is better for a large program, because then you read only what you wrote.
- **What if your Lean or LeanLean is another version?** The package rests on definitions that it doesn't bring. We'd have it name the versions, and say no to any others. It could bring all of them instead. Then the check takes longer, and somebody has to compare the words of the claim, like `Prints`, with yours.
- **What about conditions?** The claim about a program can have some, like "if that number fits in a register". Whoever opens the package has to see them, as with `#trusts`.
- **Can a program open it too?** A Claude could find a program that it has never seen, read its claim, check the proof and then start it. With an MCP server, it takes somebody's word for what a tool does. So the claim has to come out in a form that a program can read, and it has to say what the program can't do, like opening your files. Today's claims do that, because they say everything that comes out, and our description of Linux knows only how to write, wait and quit. Once it knows files too, the claim has to say which ones.
- **How does your own proof build on a library?** Lean imports `.olean` files, and not this text. Lean puts such a file into memory as it is, so one from a stranger could do anything there. We'd write one ourselves, from the text that con-leche accepted: `writeConstants` does that for con-leche today. Notation, tactics and marks like `@[simp]` aren't in the text, so they'd be lost.
- **How long does a large one take?** We tried it with the text that our command makes on the way. For the `gcd` program it has 340 kB, and the program has 759 bytes. With everything under it from Lean and LeanLean it's 84 MB, and con-leche went over all of that in 33 seconds, on 4 cores and with 4 GB of memory. Nobody has measured a large program. Somebody could sign that they've checked it, and that's quicker for you. But then you trust them, so it must never look the same as a check of your own.

## Where to start

- **From the text to the program:** `handOver` in `LeanLean/Programs/App.lean` writes the text, and `prove` goes from there to the bytes. `make` does one right after the other, and here they'd be two commands.
- **What you see of a claim:** `say` in the same file, and "Make a program of your own" in `Snippets/Programs.md`.
- **What somebody could try:** `.github/again/fooled.py` has ways to get a false proof past our build.
- **Lean's own tools:** `lake help check` and `lake help comparator`.

The two kinds of programs that we can make today are enough to begin. Larger ones come with "Any main: read, print, and say what went wrong" and "Files and folders".

## Done when

- One computer makes a package out of `Gcd.lean` from `Snippets/Programs.md`. Another one, with Lean and LeanLean but without that file, shows the claim and writes the same 759 bytes.
- If you have the program already, the command says if it's the one in the package, and one changed byte is enough for a no.
- It says no to a false proof, to a package for another claim than the one you wrote, and to one that brings its own meaning for a name of Lean's or LeanLean's. The tests have each of them.
- Nothing from a package runs. A test shows it with a Lean file that leaves something on the disk when Lean reads it: making the package does that, and opening it doesn't.
- A small library goes the same way, and a proof in your own file builds on its claim.
- `TRUST.md` says what somebody trusts who only has a package.
