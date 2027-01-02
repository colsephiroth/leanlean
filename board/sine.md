A sine has three layers, and each one needs only the one below it:

1. **The chip:** a few instructions, each with the exact bits that come out. We trust that, and compare it with real chips.
2. **Our sine:** an ordinary Lean function. The claim says that the machine code does exactly what this function says.
3. **The real sine:** our function is at most so far from it.

The third one is missing. With it, a program that uses a sine needs only that one line. A faster sine or another chip can take the place of ours, and everything above still holds, as long as its line is at least as good.

It needs real numbers, and plain Lean has none. [Mathlib](https://github.com/leanprover-community/mathlib4) does. So this goes into a package of its own, and the compiler still needs nothing but Lean.

## What's there already

This is how it was on January 2, 2027.

- **Our sine is `Point.sin`,** an ordinary Lean function in `LeanLean/Runtime/Alloc/PointWave.lean`. It takes away whole turns, adds up x - x³/6 + x⁵/120 - … with 192 bits after the point, and rounds once at the end. Its machine code is proved for both chips. Tests say that it gives the nearest `Float`, and nobody has proved it.
- **Lean says nothing about `Float.sin`.** It's C there, and `opaque`. So the theorem can only be about our function. If a program says `x.sin`, its claim has one more condition in front: `∀ x, x.sin = Point.sin x`, so that Lean means ours.
- **Mathlib's own bounds are too rough.** It has π to 20 digits, and `Real.sin_bound` stops after x³/6. For the largest `Float`, we need 2/π to more than 1,000 bits.
- **[FloatLib](https://github.com/lean-dojo/FloatLib) has better ones,** for Lean 4.37 and with Mathlib: π to any number of digits, and the sum with as many parts as you like. It also has a sine of its own that always gives the nearest number, with a proof. It works out more and more digits until it's clear which way to round, and that this always ends is proved too. We've read it, and not built it.

## What to settle first

- **How close?** Nobody can do better than half a step, where a step is the distance to the next `Float`. With a fixed number of bits there's always a little more, because the real answer can lie nearly in the middle between two. So for our sine we'd prove half a step plus a tiny part, and the proof says how tiny. "Always the nearest one" needs something else: a list of the hardest cases that somebody proved, or going on with more digits, as FloatLib does.
- **Ours, or FloatLib's?** If we compiled theirs, the third layer would be there from the start. But it works with fractions of any size, so it's slower and needs memory. We'd keep ours, and use their theorems about π and the sum.
- **Where does the package go?** A folder here with a `lakefile.toml` of its own, or a repository of its own. Mathlib has to be there for the same version of Lean, so a new version can't wait for this package.
- **Does it count like our other proofs?** con-leche should go over it too. Find out how long that takes with all of Mathlib under it.

## How it goes with the others

- **"Floats of any width"** has the type for other widths. This theorem is for `Float` only, and its words should be the ones from there: the value of a float as a real number, and a step.
- **"exp, log and the others"** can get the same line later, one function at a time.

## Where to start

- **The smallest part:** for an angle that's at most an eighth of a turn, the sum with 192 bits is close to the sine. That needs nothing about π.
- **Then the turns:** the table with the bits of 2/π is right, and what's left after taking away whole quarters is close enough, also when that's nearly nothing.
- **Then the end:** rounding once adds half a step.

## Done when

- A theorem says for every finite `Float` how far our sine is from `Real.sin`, as a number of steps. There's one for the cosine too.
- It rests on Lean's three axioms only, and `lake build` in our own repository still needs no Mathlib.
- A small program that uses a sine has a claim about real numbers, and its proof uses only that line, and nothing about how our sine works. The test swaps in another sine with a line of its own, and that proof stays the same.
- `TRUST.md` says what this adds: nothing for the machine code, and Mathlib's definition of the sine for the new line.
