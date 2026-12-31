`TreeMap` and `TreeSet` are in Lean's library, and a lot of ordinary code uses them.

## Where to start

- **See it fail:** compile `def look (m : Std.TreeMap Nat Nat) (k : Nat) : Option Nat := m.get? k`.
- **Where it stops:** `sizeFor?` in `LeanLean/Compiler/Compile.lean`: "calls itself with a smaller … So far I need a number that gets smaller". For a type of your own, the compiler makes that number from how deep the value is. For `Std.DTreeMap.Internal.Impl α β` with an open `α` and `β` it doesn't.
- **A second one behind it:** "calls itself, and it works for any type or with any function", in `LeanLean/Compiler/Read.lean`. The function has to be compiled once for the types that are really used.

## Done when

- `get?`, `insert`, `contains`, `erase` and a `for` loop on a `Std.TreeMap Nat Nat` compile, for both chips. They stand in `Tests/` with claims about what comes out.
- `Corpus/Count.md` has 4 programs under "`TreeMap` and `TreeSet`". Some of them get further, and none gets lost.
