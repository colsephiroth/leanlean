Nearly all of Lean's `MetaM` code hands functions around that read and change the same state. Until this works, most of it can't compile.

## Where to start

- **See it fail:** compile this. (`feed` above answers with a number, and gets stopped even earlier.)

  ```lean
  def feedList (f : Nat → BaseIO (List Nat)) (r : IO.Ref Nat) : BaseIO (List Nat) := do
    let n ← r.get
    f n
  ```

- **How references work today:** "Functions that work with references" in `Snippets/Compiler.md`, then `LeanLean/Machine/Doing.lean`. `Doing` is a list of steps, and `Doing.on` has the four rules that say what comes of each.
- **How handed-over functions work today:** the top of `LeanLean/Compiler/Functions.lean`, and `Lib.Stands`: what a word promises that stands for a function.
- **Where it stops:** `LeanLean/Compiler/Does.lean` ("So far a function that works with references can't get another function in `IO`") and `LeanLean/Compiler/Making.lean` ("So far a function that works with references can't get another function or make one").

## What to settle first

What a function promises that gets handed over and changes a state. Today such a word promises to leave all references as they were, and `changes_nothing` in `Tests/X86/HowOften.lean` proves that. The new promise has to go by the four rules, so that nothing new needs trust. Write the claim about `feed` down first, in Lean and in math, and show it in a draft pull request before you build on it.

## Done when

- `feed` compiles, and so does a function that makes one that changes a reference, and `for` with a body that does.
- Its claim says what's in the references afterwards, also what the handed-over function wrote.
- `Tests/X86/RefCheats.lean` has wrong code for it, with a proof that it has no claim.
