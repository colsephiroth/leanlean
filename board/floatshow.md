Calculating with a `Float` works. What Lean itself leaves to C doesn't yet: printing one, and `floor`, `round`, `sin`, `exp` and the like. Most of this is written already, on a branch that isn't public yet. So ask before you start.

## Where to start

- **See it fail:** compile `def wave (x : Float) : Float := x.sin`. The list of what's missing is `notYetPoints` in `LeanLean/Compiler/Read.lean`.
- **Why it needs C:** in Lean these are `opaque`, so nobody can prove what comes out. The code can only call the same C as Lean does, and the claim has to name it, like it does for any other C.
- **What's missing:** `c_code` in `LeanLean/Compiler/C.lean` takes C that gets a `double` and gives one back, and C with a table of numbers in it.

## Done when

- `Float.sin`, `Float.floor` and `Float.toString` compile on x86-64, and each claim names the C that it trusts.
- The answers are the same as Lean's own, for as many numbers as the other functions get tried with.
