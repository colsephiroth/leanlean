# The proof explorer

A proof only helps if it's the proof of the right claim. Lean's checker says that a proof holds. It can't say if the claim is the one you wanted, or if the words above it tell the truth. The explorer is for that part: it makes a page
for each function, claim and definition, with what Lean says on the left and what somebody wrote about it on the right, step by step. Where the two don't line up, it says so.

It's what rustdoc and its doc tests are for Rust, but for proofs. It uses LeanLean as a library, the way any other package would.

```sh
lake build                                          # the project itself
cd explorer
lake exe explorer --project .. --out /tmp/explorer  # then open /tmp/explorer/index.html
lake exe explorer --project .. --only Tests.gcd     # one function, in a few seconds
lake exe explorer --project .. --check              # everything that still needs words
lake exe explorer --project .. --keep               # bring explained.txt up to date
lake exe explorer --project .. --only Tests.gcd --words /tmp/words   # try new words before they go into the code
```

## How the words look

They stand in the comment above the Lean that they're about, so they change in the same pull request. Each part begins with its name:

```lean
/-- Our `gcd` is the one that everybody means.

**Math:** gcd(a, b) = Nat.gcd(a, b) for all a and b

**English:** our function gives the same as `Nat.gcd`, for any two numbers.

**Goal:** a claim about machine code only says that the code does what our function says. This one says that our function is right.

**Proof:** go through the four ways that the function can go.
- `case1`: if `a` is 0, both sides are `b`.
  Why: the function says so, and `Nat.gcd` does too, because every number divides 0.
- `case2`: …
-/
theorem gcd_eq (a b : Nat) : gcd a b = Nat.gcd a b := by
```

| Part | For | What it says |
| --- | --- | --- |
| **Math** | everything | what it is, in math |
| **English** | everything | the same in plain words |
| **Goal** or **Extra** | everything | how the goal of the project needs it, or what it's for if the goal doesn't |
| **If** | claims | each condition, by its name |
| **Proof** | claims, and functions with proved machine code | each step, by its name, with what's true there and a line with `Why:` |
| **Ways** | functions | the same for each way that the function can go. Its name is the question that leads there, like `a < b`, or `else` |
| **Refuses** | claims about code | theorems that say "not" to the same claim about wrong code |

A block that's marked `lean` runs right there. One that's marked `lean refused: some words` has to fail, and Lean has to say those words. One without a mark is only there to look at.

## What counts as a step

The steps don't come from the comment. The tool reads them out of the proof that Lean has checked:

- **a fact on the way**, from `have h : …` or `obtain ⟨x, h⟩`. It goes by its name.
- **a case**, when the proof looks at several possibilities. It goes by the name of the case, or by the question.
- **a part of the claim**, when the proof does several parts one by one.
- **the end**, with what's left at the bottom. It goes by `end`.

Only the outer steps need words, and if one of those has a proof with two or more steps in it, those need words too. What's further in shows on the page, and nobody has to explain it. What `omega`, `simp` or `grind` finds is one step, however long it is. And a step that follows by plain logic from what's there
needs none: the page shows it and says so.

Several small steps can be one thing to a reader. Then one entry can be about all of them: ``- `small`, `short`: it all fits``, with their names one after the other. A new step still needs to get into one of them.

A label can also be the name of a theorem or a definition that the proof goes by, like `` `Heap.free_iff` ``. The page links to it and shows what it says. If the proof doesn't use it any more, that's an error. Entries inside of it are
about the steps of its own proof. This is how to tell a proof that Lean closes in one go, and why the machine code of a function is right: a command made that proof, so the words go in the comment of the function, under **Proof**.

A line `Math:` behind the reason says the step in math, next to the same in Lean: ``Math: `a <<< k = a * v` is a · 2ᵏ = a · v``. And a paragraph after the last entry says where the proof ends up.

If a label has more in it, like `` `h : a < b` ``, then that has to be what Lean says there. So the words can't go on talking about an older version of a step.

## What gets checked, and what doesn't

- A step, a way, a condition or a whole function without an explanation, or without a reason, is **missing** words.
- Words for a step that isn't there, a name in backticks that nothing has, an example that doesn't hold, and wrong code that the claim doesn't turn down are **wrong**. Then the command ends with an error.
- `explained.txt` keeps every function and claim that has all its words, as Lean writes it. If one of them says something else and its words don't, or if it gets a step without words, the tool stops. `--keep` puts the new lines in once
  somebody has read the words again, and a pull request shows the change as one line. What doesn't have all its words isn't in there, so nothing stops for it.
- `--words FOLDER` takes the comment for `Tests.gcd` from `Tests.gcd.txt` in there. A comment in the code changes the file, and then everything that uses it has to build again.
- A `private` theorem or function is a helper that only its own file can use. It has a page, and it can do without words. If it has some, they have to fit.
- A comment that has at most Math and English is from before there was an explorer. What's off in one of those counts as missing words, until somebody goes over it.
- What a command or `deriving` makes isn't in the list. The page of a function shows what `compile_def` made for it.
- Nobody can check by machine if an explanation is true. So the pages set it in handwriting, and only what comes from Lean is in type.

Each change to LeanLean's proofs goes through this [before it's merged](../CONTRIBUTING.md#before-and-after-a-merge). Something new without words shows on the pages and in the count, and stops nothing.

## For your own project

Put an `explorer.json` next to your lakefile: `name`, `goal`, `repo`, `modules` (folders or files), `first` (what the first page points to), and `trusted`, a list of what nobody can prove, each with the definitions that say it.
