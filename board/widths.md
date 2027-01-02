A `UInt8`, a `UInt32` and a `BitVec 12` are the same thing with other widths: a few bits, in a register with zeros in front. But each type has a proof and a place in a list of its own here, and the types with a sign have hardly any. One proof for every width up to 64 makes all of them work, and the next one too.

Lean has the numbers already, so nobody needs a new type. `UInt8` to `UInt64` and `Int8` to `Int64` are thin layers around a `BitVec`. A `BitVec` has no sign. A few steps have one version for each way to read it, like `ult` and `slt` for "is it less?".

"Floats of any width" builds on this, because the bits of a small float are such a number.

## What's there already

This is how it was on January 2, 2027, on x86-64.

- **`UInt8` to `UInt64` and `BitVec 64`** work, in a register.
- **A `BitVec 12`** goes in a register for `+`. The claim then asks if each number is below 2⁶⁴, which is always true. For `*`, the same type becomes [a number of any size](https://github.com/colsephiroth/leanlean/blob/main/Snippets/Compiler.md#numbers-whose-width-is-an-argument), which needs memory and is slower. Shifting to the right with a sign doesn't compile.
- **An `Int64`** works with `+`, `-`, `*`, `-x` and `==`, and not with `<`, `/` or `>>>`. An `Int32` and an `Int8` have `==`, and not even `+`.
- **A width that's an argument**, like `w` in `BitVec w`, compiles as a number of any size. That stays as it is, because nobody knows if it fits.

## What to settle first

- **What's in the rest of the register?** Today it's zeros. We'd keep that for the types with a sign too. Then an `Int32` lies there like a `UInt32`, and only the steps that look at the sign have more to do. Write down the claim for one of those, like `<`, before you build on it.
- **Where is it in memory?** In a cell of Lean's, an `Int32` takes four boxes, like a `UInt32`. But a `BitVec 12` is a `Nat` there, whatever its width. So this can be one proof in a register, and still be two ways in memory.
- **Is `USize` in it?** Lean leaves open if it has 32 or 64 bits, so it has proofs of its own. We'd leave it and `ISize` out.

## Where to start

- **See it fail:** compile `def less (x y : Int32) : Bool := x < y` and `def times (x y : BitVec 12) : BitVec 12 := x * y`, and look at the claim of the second one.
- **How a number gets passed:** the instances of `Passed` in `LeanLean/Machine/Permission.lean`. There's one for each type, and each has its own proof of nearly the same thing.
- **What the compiler knows:** `basicTypes`, `basicSteps` and `shortTypes` in `LeanLean/Compiler/Read.lean`, and `nativeTypes` in `Making.lean`.
- **The steps without a sign:** `+`, `-`, `*`, `&&&`, `|||`, `^^^`, `~~~` and `<<<` can run on all 64 bits, and then the extra ones go. `BitVec.setWidth_add` is Lean's own proof for `+`.
- **The steps with a sign:** `LeanLean/Runtime/Core/Signed.lean` divides in a register, but it rounds like `Int`: there -7 / 2 is -4, and for an `Int8` it's -3. Lean's own theorems, like `Int64.toBitVec_div`, say which step on a `BitVec` each one is.

## Done when

- One theorem for each step says that it's right for every width from 1 to 64. The proofs for the single types are gone, or are one line each.
- `+`, `-`, `*`, `/`, `%`, `<`, `≤`, `==`, the shifts and the steps on bits compile for `Int8` to `Int64` and for a `BitVec 12`, on both chips, in registers. So does changing from one width to another, with a sign and without.
- No claim has a condition on how large such a number is.
- The tests have the smallest number of each type divided by -1, a division by 0, and a shift by more than the width. Each comparison with a chip has them too.
- The code for `UInt8` to `UInt64` is no longer than before, and `costs.txt` shows it.
