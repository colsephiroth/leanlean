Rust has had something like this in its stable version since December 24, 2026: `#[optimize(size)]` in front of a function, or `speed`, or `none`. [Its manual](https://doc.rust-lang.org/nightly/reference/attributes/codegen.html) says that it's a hint, that the compiler may ignore it, and that a function gets only one. We can go further, because our compiler knows what a function costs and has the proofs.

## What can be wished for

- **`size`:** how many bytes of code there are. That's proved today.
- **`memory`:** how much new memory and how much stack it needs at most. That's proved today too.
- **`reads` and `writes`:** how often it reads and writes memory at most. The proof for that comes with "How many instructions run".
- **`speed`:** how many cycles it takes in the model of a chip. That's an estimate, and it stays one.

Constant time isn't on this list. It's a promise, and "Constant time" is about that.

## How an order fits with what a function costs

The top of `LeanLean/Compiler/Cost.lean` says that the numbers never become one score, because what matters depends on what the code is for. An order isn't a score. Nobody adds up bytes and boxes: each number only gets compared with the same number of another version. And what matters is said by the person who knows what the code is for.

`Cost` stays as it is. The estimate doesn't go in there, and the wish doesn't go in the claim.

## Where to start

- **Two versions of one function:** `half` and `halve` in `Tests/Making.lean`. For a list with n numbers, on x86-64, `half` needs 304 boxes of stack and 64n boxes of new memory, and `halve` needs 48n + 240 and 40n. So neither one is simply better. "What a function costs" in `Snippets/Compiler.md` has the proof.
- **Where versions come from:** today `compile_def` makes only one. In some places it swaps in a loop that's proved to be the same, like `map_way` in `LeanLean/Runtime/Alloc/RowFill.lean`. "Faster code from what somebody proved" brings more of that.
- **The command:** `compile_def` is at the end of `LeanLean/Compiler/Compile.lean`, and it can have more words behind the name already, like `trusting`.

## What to settle first

- **When is one cost less than another?** Many costs are formulas. `halve` needs less stack than `half` for a list with one number, and more from two on. Either a version has to be as good for every input, or somebody says which inputs count.
- **What `memory` means if new memory and stack disagree.** For long lists, `half` wins on one and `halve` on the other. So they may need a name each.
- **What counts as a tie.** Two estimates are hardly ever equal, so the second wish would never get a say. One way: keep every version that's within a few percent of the best one, and let the next wish pick among those.
- **Is a limit a wish or a promise?** Like "at most 64 boxes of stack". We'd make it a promise: whoever writes it counts on it, so the build should stop if no version keeps it. It comes before the wishes, and it only works for what's proved. So there can't be one for speed.
- **How far a wish reaches.** Does it go for the functions that this one calls? And what goes for a function without a wish, or for one chip and not the other?
- **What if an estimate changes?** A better number in the hardware database can change which version wins, and then the bytes and `f.cost` change too. A pull request has to show that, the way `costs.txt` does it today.

Bytes, stack and new memory are proved already. So a first step with only those could start before the instruction counts and the cycles are there.

## Done when

- The same function comes out as another version when its wishes are in another order, on both chips. `half` with the least stack and with the least new memory is one example.
- `speed` goes by the model.
- Each version has the usual claim, and there's nothing new to trust. A version without a proof never gets picked, however good its numbers are, and a test shows that.
- `#cost` says which version it is, what it was compared with, and which wish decided. It calls an estimate an estimate.
- If a wish can't be followed, like `reads` for a function without a limit, there's a sentence that says so.
