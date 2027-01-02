Today nobody has to trust the compiler for a function: it makes a proof each time, and con-leche checks it. If you only have the finished program, you don't see that. With one proof about the compiler itself, you'd know it for everything that it will ever write.

"A program that compiles itself", under [Ideas for later](https://github.com/colsephiroth/leanlean/blob/main/Snippets/Programs.md#ideas-for-later), is about carrying the compiler around with a program. This piece is about what can be proved about the compiler.

## Why it's smaller than it sounds

The usual way is a proof for each step of a compiler. Ours needs none of that. It may go wrong anywhere on the way, as long as it writes a program only after con-leche has accepted the proof. So this is about con-leche, and about the few lines that ask it and then write the file. For a program that it can't do, the compiler says no, and the claim allows that.

[Candle](https://research.chalmers.se/en/publication/549726) has done something close to this for another proof assistant, HOL Light: it's a checker that runs as machine code, with a proof that it only ever calls something a theorem if it follows from the rules.

## Can a yes become a proof?

From "the compiled con-leche said yes" to "the claim is true" it's three steps:

1. **The machine code said yes, so con-leche in Lean says yes.** That's an ordinary claim of LeanLean's, like the one about any other function.
2. **con-leche says yes, so the claim is true in a world of sets.** con-leche has that proof already. It holds for every world that follows the rules in its [`SetTheory`](https://github.com/leanprover/con-leche/blob/master/ConLeche/SetTheory/Core.lean).
3. **It's true in such a world, so it's true.** Two things are missing here:
   - **That there is such a world.** Lean can't prove that, because it would follow that Lean's own rules never lead to something false. No system like Lean can prove that about itself, unless it's wrong. So it stays in front, as a condition.
   - **That the claim means the same there.** A number, a list or a step of the chip has to be the same thing in the world of sets as in Lean. con-leche shows this only for `False`. For the words in our claims, somebody has to do it. We think that it can be proved, and nobody has tried.

So yes, it can be a theorem in Lean, with one condition in front: that there's such a world of sets. We trust that today too. It's in point 1 of [TRUST.md](https://github.com/colsephiroth/leanlean/blob/main/TRUST.md).

`never_wrong` above stops after step 2. It has to, because it's about all programs: for Lean, `p` is only data there, and Lean has no word for "true" that fits every piece of Lean. In a world of sets there is one. Step 3 comes when you take one program and want its claim in plain words.

## What it doesn't give you

- **A reason to believe a file from somebody else.** The proof is about what the compiler writes when it runs on your computer. If a friend sends you a program and says that this compiler made it, you need its package, or you compile it again.
- **A first check for free.** Somebody has to check the proof about the compiler too, and not with that compiler. That's once, and it can be several checkers: `lake check --paranoid` runs Lean's own and five more.
- **That Lean read your text the way you meant it.** `p` is what Lean made out of it.
- **The chip and Linux.** They stay on the list.

## What to settle first

- **What does a program say?** Lean itself gives `IO.print` no meaning, so `claim` has to. "Which things got done, and in which order" and "Any main: read, print, and say what went wrong" decide how.
- **Can the condition get weaker?** con-leche wants a world with endlessly many levels, one for each `Type n`. Any one proof uses only a few of them, and [con-leche's authors say](https://github.com/leanprover/con-leche) that Lean can prove that there's a world for any fixed number of levels. So a compiler that says no to proofs with more than that might need no condition at all. Nobody has tried.
- **How does con-leche get the proof?** As a file, somebody has to say what Linux does with files, and con-leche's own proof takes that for granted. If the compiler hands it over in memory, that's one thing less.
- **How do we use con-leche's proof?** We only download the finished program today. For this, its Lean files have to become something that ours can import.

## Where to start

- **The lines that ask and then write:** `prove`, `accept` and `make` in `LeanLean/Programs/App.lean`. Today con-leche is another program there, and a 0 from it counts as a yes.
- **What con-leche proves:** `model_exists` in its [OVERVIEW.md](https://github.com/leanprover/con-leche/blob/master/OVERVIEW.md) is about the function that checks, without any files. `main_no_False` shows how step 3 goes for `False`.
- **What a claim about a program is made of:** `Prints` and `Plays` in `LeanLean/Machine/X86/Program.lean`.

Steps 2 and 3 need no compiled code. So somebody could try them for `Prints` long before Lean compiles, and that would show early if this works.

## Done when

- `never_wrong` is a theorem about the compiler that we really use. Its only condition is the world of sets, and `TRUST.md` says so.
- The machine code of that compiler has a claim of its own: whatever it writes is what `compile` gives. Linux and the chip are in there, as in every claim about a whole program.
- For `Gcd.lean` from `Snippets/Programs.md`, a theorem goes all the way from the compiler's yes to `Prints`, with the same condition.
- A compiler with a mistake put in on purpose still has the theorem, and says no more often. One that writes the file before it asks doesn't have it, and a test shows both.
- Given its own source, the compiler makes the very same bytes again.
