Lean finds nearly everything about a program in hash maps: names, definitions, caches.

## Where to start

- **See it fail:** compile `place` above (call it something else, because LeanLean has a `place` too). It stops at `2 ^ System.Platform.numBits`. Then compile `def look (m : Std.HashMap Nat Nat) (k : Nat) : Option Nat := m.get? k`.
- **What's there:** a `USize` can already come along in a value. `LeanLean/Machine/Along.lean` says how, and why nobody works with one yet: Lean's logic doesn't say if it has 32 or 64 bits.
- **What to add:** the steps on a `USize` (`&&&`, `>>>`, `-`, `toNat`, `ofNat`, comparing) next to the ones on a `UInt64`. `LeanLean/Compiler/Read.lean` turns Lean's steps into the small language in `LeanLean/Compiler/Middle.lean`.
- **The function that all hash maps need:** `Std.DHashMap.Internal.mkIdx`. The compiler says "I can't look into" it today.

## What to settle first

Where a claim gets it from that a `USize` has 64 bits. `System.Platform.numBits = 64` can be a condition in front of the claim, or the code can be right for both sizes. A condition has to show up in `#trusts`.

## Done when

- `place` compiles with a claim for every hash and every size that it's meant for.
- `insert`, `get?`, `contains` and `erase` on a `Std.HashMap Nat Nat` compile.
- The two programs in `Corpus/Count.md` that stop at hash maps get further.

`HashMap` with `String` or `Name` keys also needs Lean's hash, which is C. That's the piece `hash`, and not part of this one.
