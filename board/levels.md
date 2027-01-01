## The three levels

- **Core:** the function uses registers, the stack, and what it was handed or lent. Nobody has to give it new memory, and it asks no system for anything. `sum` above goes through a whole array and is still core, because it only looks: that's what the `@&` says.
- **Alloc:** it needs a heap or a pool. `half` in `Tests/Making.lean` does, because it makes a list.
- **System:** it asks a system for something, like printing, a file or the time.

A function has at least the level of everything that it calls.

Our own libraries `Core` and `Alloc`, in `LeanLean/Runtime`, are sorted the same way, and `System` joins them once there's something in it. The build stops if a file in Core imports one in Alloc. But an import can't say everything: `mapOver` needs a pool once it's compiled, because it makes an array, and it imports nothing about a pool. Arrays and lists are Lean's own, so somebody had to see that by hand, and it's in Alloc now. This piece is about every function that somebody compiles, and it finds what no import shows.

## What's proved already

- **Core and alloc can be read off the claim.** `Returns` says that the code touches only its own stack and what came with the call. So if there's no pool and no heap among that, the function is core. We tried it: the claims about `sum` and `twice` have none, and the ones about `half`, `isThere` and `twice at any size` have a pool in them. `costFrom` in `LeanLean/Compiler/Cost.lean` asks nearly the same question for `room`.
- **System can't yet.** Today, a claim about something in `IO` says what it answers and not what it did. "Which things got done, and in which order" changes that, so the third level waits for it. The first two don't have to.

There's nothing new to trust. The level is one more thing next to `f.cost`, with a proof of its own.

## What to settle first

- **Three levels in a row, or two questions?** Does it need memory, and does it need a system? `main` in `Tests/X86/Program.lean` prints a number. It needs Linux, and no pool. In Rust, that level is called std, and whoever has it has alloc too. We'd keep three names, and let somebody ask for each half by itself: no memory, or no system.
- **"No new memory" isn't core.** `isThere` in `Tests/WhichWay.lean` needs 0 boxes of new memory, and it still needs a pool, because the list is its own and it has to clean that up. So these are two promises, and each needs a name that nobody mixes up.
- **Which version?** `twice` on a `Nat` compiles both ways: in registers if the number fits, and in a pool at any size. So the level belongs to a version and not to the Lean function. If somebody asks for core, `compile_def` may only take the first one, and the claim says that the number has to fit.
- **How somebody asks.** It's a promise, like "Constant time, as a promise with a proof" and the limits in "Wishes for each function, in an order". All of them should be written the same way, and each one stops the build if it can't be kept.
- **What about C?** C can ask for memory without telling anybody. So either the level is somebody's word there, and `#trusts` says so, or the compiler says no.
- **A function that gets another one.** Its level depends on what it's handed. Either the claim says so, or it asks for one of a certain level.
- **Should the build ask it of our own library Core?** We'd say yes: whatever gets compiled from there has to be core.

Core says nothing about how much stack a function needs. On a computer without an operating system, nothing stops a program that goes too far down. So whoever writes for one needs a limit for the stack too, and that's in "Wishes".

## Where to start

- **How a cost gets its proof:** `costFrom`, `addCost` and `costHolds` in `LeanLean/Compiler/Cost.lean`. A level can go the same way: `f.level` and `f.level_holds`.
- **The claims:** `Returns` in `LeanLean/Machine/Call.lean`, and `Makes` with its relatives in `LeanLean/Runtime/Alloc/Steps.lean`. `isMaking` in `Cost.lean` has the list.
- **Which way a function goes:** `compileEither` in `LeanLean/Compiler/Making.lean`, and "Which way a function goes" in `Snippets/Compiler.md`.
- **What a person sees:** `#cost`, and `costs.txt` for all functions in the tests.

## Done when

- On both chips, `sum` and `gcd` are core and `half` is alloc, each with a proof. Once a claim says what got done, a function that prints is system.
- `#cost` says the level, and `costs.txt` has it. So a pull request shows it when a function goes up a level.
- Asking for core on `half` stops the build, and the error says which step needs memory. It's the same if only a function that it calls needs some.
- A level that somebody wrote down by hand doesn't count, as with `f.cost` today.
- A claim says the same as before.
