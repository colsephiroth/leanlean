`BitVec n` has its width in the type, and what gets proved about it holds for every `n`. This is the same for numbers with a decimal point. `Fp e p` has `e` bits for the exponent and `p` bits of precision, and that makes `e + p` bits with the sign. `Fp 11 53` is Lean's `Float`, and `Fp 8 24` is its `Float32`. `Fp 5 11` is an f16, and `Fp 8 8` is a bfloat16.

How far off a whole calculation is doesn't go in the type, because each step adds to it. That belongs to each function. "How close our sine is" says it for one.

Lean has only `Float` and `Float32`, so those two come first and don't wait for this. `Float` works already, and `Float32` is part of "FloatArray and Float32".

## What's there already

This is how it was on January 2, 2027.

- **Lean 4.37 calculates for every width.** `Float.Model.Format` has the two widths, and `UnpackedFloat.add` and the others take one. `Float` and `Float32` are only two of them. We tried it: with a small `Fp` around that, a proof of two lines says that `+` on a `Float` is `+` on `Fp 11 53`, and the same goes for `Float32` and `Fp 8 24`. What's missing in Lean is the type, and the theorems: that the answer is the nearest number isn't proved there.
- **[FloatLib](https://github.com/lean-dojo/FloatLib) has the theorems.** It's a library for Lean 4.37 from 2026, under the MIT license. It proves for all widths that `+`, `-`, `*`, `/`, the square root and `fma` give the nearest number, and that this is what Lean's own model does. It also has the small formats that treat ∞ in their own way. But it needs Mathlib, and our compiler needs nothing but Lean. We've read it, and not built it.
- **We compile `Float` on x86-64,** with one instruction for each step. Our description of the chip has no smaller ones.

## What to settle first

- **How much of FloatLib do we use?** We'd have `Fp` in plain Lean, around Lean's own model, so the compiler can know it. What rounding means would come from FloatLib, in the package for "How close our sine is". Then nobody proves it a second time. Look again at what both of them have by then, because both are moving fast.
- **What about formats with other rules?** In `Fp`, the largest exponent stands for ∞ and "not a number", as in a `Float`. For an f8 there are two common formats. One of them is `Fp 5 3`. The other one, E4M3, has no ∞ and uses those bits for larger numbers, and the usual f4 has neither. In `Fp 2 2`, 3 + 3 is ∞, and in that f4 it's 6. So the type needs a third part that says which rules go, or these stay out. We'd start without them.
- **How does a small one calculate?** Most chips have no instruction for an f16. One way is to calculate with a `Float` and round once more. That's only right if the second rounding can't change the answer. For `+`, `-`, `*`, `/` and the square root it's known to be fine if the larger format has at least 2p + 2 bits of precision, and room for the exponents. FloatLib has a proof of that for `+`, `-` and `*`, and none for the other two. The other way is whole numbers, which is slower and needs no such proof.

## Where to start

- **Lean's model:** `Init/Data/Float/Model` in Lean's own source, and `LeanLean/Machine/Point.lean` for how our description of the chip uses it.
- **One number, many patterns of bits:** Lean has only one "not a number", and a chip has many. `LeanLean/Machine/Along.lean` deals with that for 64 bits, and here it has to hold for every width.
- **In a register:** an `Fp 5 11` is 16 bits. How they lie there comes from "One proof for every whole number that fits in a register", so that one goes first.

## Done when

- `Fp e p` is there in plain Lean, with `+`, `-`, `*`, `/`, `sqrt`, comparing, and changing from one format to another. Two theorems say that `Fp 11 53` and `Fp 8 24` do the same as `Float` and `Float32`, bit for bit.
- The rules are proved once, for every `e` and `p` that Lean's model allows: at least 2 bits each.
- A function on `Fp 5 11` compiles for x86-64, and for Arm too if `Float` does by then. Its claim has no C in it.
- All pairs of f8 numbers get compared with something that isn't ours, for each step. There are only 65,536.
- The code for a `Float` is the same as before, byte for byte.
