# The board

What's still to build, and what's built. It's on the first page of [the website](https://leanlean.fillinger.xyz), which gets these files from `main` and shows them as they are. So nothing here has to wait for the website, and a change here is on the page the next time that somebody puts it online.

- **`road.json`:** the notes on the board: what has to be built before Lean itself compiles, and what each of those needs first.
- **A file for each note:** a longer text, for somebody who wants to build it.
- **`road-count.json`:** the numbers in the notes. They come from a count, and nobody writes them by hand.
- **`since.json`:** [what got built](#what-got-built), and when.

This says if all of it fits together:

```sh
python3 -I .github/board.py check
```

## The notes

The board shows the way from today to Lean itself, with a note for each thing that has to be built first, and three flags: a proof checker, any Lean program, and Lean itself. `road.json` has it, and the website puts the numbers in.

Each note is also an issue on GitHub that people can claim, with a longer text from here that says where to start and when it's done. [CONTRIBUTING.md](../CONTRIBUTING.md#claim-a-piece) says how that goes. The files here are the list, and `.github/board.py` makes the issues from them after each merge. So nobody keeps two lists, and a change to an issue by hand gets written over.

**When a note is started or built:**

- **Started:** claim it on GitHub, with `/claim` and the name of your branch. We do that too. The page shows it as started the next time that the site gets made. If we've started one and stopped, it gets `"state": "held"`, and `"doing"` is for what nobody can claim: work that was going on before the issues were there, or that never ends, like the daily reviews. That kind has no issue and no file.
- **New:** give it a file with its `id` as the name. If several people can work on it side by side, give it `parts`. Then each part is an issue with a file of its own, and the page still shows one note. `"first": true` marks one that's good to start with.
- **For later:** what no flag needs goes under `later`, at the end of `road.json`. It has a file and an issue like the others, but no `stop` and no `step`. The page shows it under the way to Lean, and it doesn't count as something that's left before Lean compiles. Its issue has the label `later`, and only the owner can claim it. When it's needed on the way after all, move it to `pieces`. When it's built, it goes off the board like the others, and not into `since.json`.
- **Built:** in the same pull request, take the note out, with its file, and its name out of the `needs` of the others. If a visitor should know about it, add it to `today`, with the id of the part of the map that it's about. Those ids are in `ideas.json` of [the website](https://github.com/colsephiroth/leanlean-site), and a name without a part there simply has no link. And put the piece at the end of `pieces` in `since.json`, as [the next section](#what-got-built) says. Its issue closes after the merge, with the name of whoever claimed it. If nobody did, it gets the names from the commit that took the file out: its author, and everybody in a `Co-authored-by`. So if you finish what a friend began, put the friend in there.
- **Another name:** move its file with `git mv`. The old issue closes without a name, because nobody has built it, and the new name gets an issue of its own.
- **Which notes can start:** nobody writes that down. A note without anything in `needs` can, and the website works it out.

The check stops if a note has no file, if it needs something that isn't there, or that only comes after a later flag, if something on the way needs a note that's only for later, or if two notes wait for each other.

**The numbers** in `road-count.json` are from a count over all of Lean, and the page says from which day and which version. So they can be a little behind the notes. Three things go into it:

- **What each function of Lean needs:** a script reads the code that Lean's own compiler keeps for each one, and follows every call.
- **How many compile:** the compiler tries functions picked at random, with 15 seconds for each. The page says how sure that makes the number.
- **Ordinary programs:** the same for programs from Lean's own tests and from HumanEval, and the list in `Corpus/`.

The scripts for it aren't in the repository yet. Words in `road.json` ask for a number by its name, like `{random}`, so nothing there has to be changed after a new count.

## What got built

[leanlean.fillinger.xyz/#since](https://leanlean.fillinger.xyz/#since) shows the way that's behind us, with a note for each piece on the day when it went into main, and a curve of how much of Lean compiled. The website makes it from `since.json`. What's still to build comes from the board, so nobody writes it down twice.

**A piece** in `since.json` is something new that the compiler can do, or that it can't do without, on the way to Lean itself. A mistake that got fixed isn't one, and neither is anything that Lean itself doesn't need. Each one has:

- **`name` and `what`:** a few words, and a sentence or two.
- **`at`:** when it was merged, in UTC. The newest one comes last.
- **`prs`:** the pull requests, each with a simple name.
- **`plan`:** the step in the order of work that the README had at the start, if it stood there by the end of December 26, 2026. No new piece gets one, and the page shows how much turned up after it.

**A count** has the version, how many of the random and the easier functions compiled, and what that makes for all of Lean, with the range. The same functions get tried each time, so the numbers can be compared. After a new count, `road-count.json` and the last line here change together, and the check stops if they don't agree.
