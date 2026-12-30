# What compiles today

`python3 -I scripts/corpus.py page Corpus/count.jsonl` makes this page. [README.md](README.md) says what the numbers mean.

**32 of 181 programs compile whole, and 202 of their 527 functions. 1159 of 1159 calls give the same answer as Lean's own code.**

## What stops the rest

| Programs | Nothing else stops them | Functions | What's missing |
| --- | --- | --- | --- |
| 57 | 38 | 122 | Compiling takes too long, or too much memory |
| 39 | 17 | 78 | Something else |
| 20 | 6 | 35 | The compiler's own proof doesn't check |
| 16 | 8 | 22 | Pieces of strings, and their bytes |
| 14 | 3 | 20 | Types that it can't describe yet |
| 11 | 5 | 16 | Too much to remember at once for the registers |
| 10 | 5 | 14 | Ranges like `1...=n`, and iterators like `xs.iter` |
| 9 | 6 | 12 | Comparing two values with `=` or `==` on the way, or asking `x ∈ xs` |
| 8 | 1 | 19 | A `match` where it can't rule out a case, or a condition that it can't prove |
| 6 | 4 | 16 | Making a `ByteArray` or a `FloatArray` |
| 6 | 3 | 10 | Seeing that a function ends, when it isn't one plain number that gets smaller |
| 5 | 3 | 6 | Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!` |
| 4 | 2 | 8 | `TreeMap` and `TreeSet` |
| 3 | 1 | 4 | A number that may not fit in a register, from another function |
| 3 | 2 | 4 | Fractions, `Rat` |
| 2 | 1 | 3 | Calling a function that works for any type and calls itself, like `List.replicate` |
| 2 | 0 | 3 | Functions that call each other |
| 2 | 2 | 4 | Hash maps and hash sets, which need `USize` and a hash |
| 1 | 0 | 5 | Numbers with a decimal point, `Float` |
| 1 | 0 | 2 | Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library |

## Where they're from

| Folder | Programs that compile whole | Functions that compile |
| --- | --- | --- |
| `HumanEval` | 24 of 93 | 78 of 186 |
| `compile` | 8 of 75 | 75 of 222 |
| `compile_bench` | 0 of 13 | 49 of 119 |

## What compiles whole

- HumanEval/HumanEval100
- HumanEval/HumanEval102
- HumanEval/HumanEval11
- HumanEval/HumanEval114
- HumanEval/HumanEval12
- HumanEval/HumanEval139
- HumanEval/HumanEval150
- HumanEval/HumanEval22
- HumanEval/HumanEval23
- HumanEval/HumanEval28
- HumanEval/HumanEval3
- HumanEval/HumanEval30
- HumanEval/HumanEval31
- HumanEval/HumanEval36
- HumanEval/HumanEval41
- HumanEval/HumanEval42
- HumanEval/HumanEval46
- HumanEval/HumanEval49
- HumanEval/HumanEval52
- HumanEval/HumanEval60
- HumanEval/HumanEval63
- HumanEval/HumanEval66
- HumanEval/HumanEval76
- HumanEval/HumanEval8
- compile/534
- compile/arrayMk
- compile/escape
- compile/link_lake
- compile/module
- compile/t1
- compile/tuple
- compile/unreachable

## What compiles, and no answer got compared

13 functions, `main` counted too. The claims say what they do. But nobody has seen them run.

- HumanEval/HumanEval12, `argmax`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval12, `List.argmax`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval12, `List.argmax?`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `fMap`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `Foo.z`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `Foo.y`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/iterators, `run'`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_checkpoint, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_checkpoint2, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_fbip, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/unionfind, `StateT'.updt`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/unionfind, `updt`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.

## Compiling takes too long, or too much memory

- HumanEval/HumanEval109, `countBreakPoints`: too slow
- HumanEval/HumanEval109, `move_one_ball`: too slow
- HumanEval/HumanEval110, `VectorPair.exchanges`: too slow
- HumanEval/HumanEval110, `VectorPair.exchange`: too slow
- HumanEval/HumanEval119, `computeBalance`: too slow
- HumanEval/HumanEval119, `matchParens`: too slow
- HumanEval/HumanEval122, `intToString`: too slow
- HumanEval/HumanEval122, `addElements`: too slow
- HumanEval/HumanEval127, `intersection`: too slow
- HumanEval/HumanEval128, `prodSigns`: too slow
- HumanEval/HumanEval133, `sumSquares`: too slow
- HumanEval/HumanEval155, `Nat.digits`: too slow
- HumanEval/HumanEval155, `Tally.count`: too slow
- HumanEval/HumanEval155, `Tally.evenOddCount`: too slow
- HumanEval/HumanEval156, `intToMiniRoman2`: too slow
- HumanEval/HumanEval161, `reverseString`: too slow
- HumanEval/HumanEval44, `changeBase`: too slow
- HumanEval/HumanEval48, `isPalindrome`: too slow
- HumanEval/HumanEval6, `computeMaxDepth`: too slow
- HumanEval/HumanEval6, `parseNestedParens`: too slow
- HumanEval/HumanEval65, `shiftString`: too slow
- HumanEval/HumanEval65, `reverse`: too slow
- HumanEval/HumanEval65, `circularShift`: too slow
- HumanEval/HumanEval84, `solve`: too slow
- compile/arity_bug1, `Countdown.forM`: too slow
- compile/arity_bug1, `main`: too slow
- compile/array, `main`: too slow
- compile/array_mark_linear, `main`: too slow
- compile/array_mark_linear_copy, `main`: too slow
- compile/array_test, `main`: too slow
- compile/array_test2, `main`: too slow
- compile/bigctor, `Foo.yy10`: too slow
- compile/bitvec_zero_counts, `check`: too slow
- compile/bitvec_zero_counts, `main`: too slow
- compile/bytearray_order, `random`: too slow
- compile/bytearray_order, `boundaries`: too slow
- compile/bytearray_order, `instBEqResults.beq`: too slow
- compile/bytearray_order, `report`: too slow
- compile/bytearray_order, `main`: too slow
- compile/bytearray_order, `exhaustive`: too much memory
- compile/closure_bug1, `main`: too slow
- compile/closure_bug1, `f`: too slow
- compile/closure_bug2, `f`: too slow
- compile/closure_bug2, `main`: too slow
- compile/closure_bug3, `f`: too slow
- compile/closure_bug3, `main`: too slow
- compile/closure_bug4, `f`: too slow
- compile/closure_bug4, `main`: too slow
- compile/closure_bug5, `f`: too slow
- compile/closure_bug5, `main`: too slow
- compile/closure_bug6, `f`: too slow
- compile/closure_bug6, `main`: too slow
- compile/closure_bug7, `f`: too slow
- compile/closure_bug7, `main`: too slow
- compile/closure_bug8, `f`: too slow
- compile/closure_bug8, `main`: too slow
- compile/lazylist, `main`: too slow
- compile/nat_extended_gcd, `values`: too slow
- compile/nat_extended_gcd, `main`: too slow
- compile/nat_shiftl, `main`: too much memory
- compile/nat_shiftr, `main`: too much memory
- compile/partial, `main`: too slow
- compile/phashmap, `delLess`: too slow
- compile/phashmap, `delOdd`: too slow
- compile/phashmap, `mkMap`: too slow
- compile/phashmap, `main`: too slow
- compile/slice_order, `embed`: too slow
- compile/slice_order, `boundaries`: too slow
- compile/slice_order, `instBEqResults.beq`: too slow
- compile/slice_order, `slicesOf`: too slow
- compile/slice_order, `report`: too slow
- compile/slice_order, `main`: too slow
- compile/static_scalar_fields, `main`: too slow
- compile/str, `main`: too slow
- compile/strictAndOr, `main`: too slow
- compile/t2, `Expr.pow`: too slow
- compile/t4, `Expr.pow`: too slow
- compile/trailingZeros, `check`: too slow
- compile/trailingZeros, `main`: too slow
- compile/trigraphs, `main`: too slow
- compile/uint_fold, `main`: too slow
- compile/vector_mark_linear, `main`: too slow
- compile/vector_mark_linear, `shareUnmarked`: too much memory
- compile/vector_mark_linear_copy, `main`: too slow
- compile_bench/iterators, `longChainOfCombinators`: too slow
- compile_bench/iterators, `isolatedSteppedRange`: too much memory
- compile_bench/nat_lit, `main`: too slow
- compile_bench/rbmap, `balance2`: too slow
- compile_bench/rbmap, `balance1`: too slow
- compile_bench/rbmap, `ins`: too slow
- compile_bench/rbmap, `insert`: too slow
- compile_bench/rbmap, `mkMapAux`: too slow
- compile_bench/rbmap, `mkMap`: too slow
- compile_bench/rbmap, `main`: too slow
- compile_bench/rbmap_checkpoint, `balance2`: too slow
- compile_bench/rbmap_checkpoint, `balance1`: too slow
- compile_bench/rbmap_checkpoint, `ins`: too slow
- compile_bench/rbmap_checkpoint, `insert`: too slow
- compile_bench/rbmap_checkpoint, `mkMapAux`: too slow
- compile_bench/rbmap_checkpoint, `mkMap`: too slow
- compile_bench/rbmap_checkpoint2, `balance2`: too slow
- compile_bench/rbmap_checkpoint2, `balance1`: too slow
- compile_bench/rbmap_checkpoint2, `ins`: too slow
- compile_bench/rbmap_checkpoint2, `insert`: too slow
- compile_bench/rbmap_checkpoint2, `mkMapAux`: too slow
- compile_bench/rbmap_checkpoint2, `mkMap`: too slow
- compile_bench/rbmap_fbip, `balance`: too slow
- compile_bench/rbmap_fbip, `ins`: too slow
- compile_bench/rbmap_fbip, `insert`: too slow
- compile_bench/rbmap_fbip, `mkMapAux`: too slow
- compile_bench/rbmap_fbip, `mkMap`: too slow
- compile_bench/rbmap_fbip, `main`: too slow
- compile_bench/unionfind, `mk`: too slow
- compile_bench/unionfind, `mkNodes`: too slow
- compile_bench/unionfind, `test`: too slow
- compile_bench/unionfind, `main`: too slow
- compile_bench/workspaceSymbolsNewRanges, `iterateLookaround`: too slow
- compile_bench/workspaceSymbolsNewRanges, `stringInfo`: too slow
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore.matchResult`: too slow
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore`: too slow
- compile_bench/workspaceSymbolsNewRanges, `bench`: too slow
- compile_bench/workspaceSymbolsNewRanges, `main`: too slow

## Something else

- HumanEval/HumanEval1, `isBalanced`: 's' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (s : @& String)
- HumanEval/HumanEval126, `isSorted`: 'xs' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (xs : @& Array Nat)
- HumanEval/HumanEval54, `sameChars`: 's₁' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (s₁ : @& String)
- HumanEval/HumanEval55, `fib`: [function] I can't look into 'Nat.rec'.
- HumanEval/HumanEval56, `isBalanced`: 's' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (s : @& String)
- HumanEval/HumanEval61, `isBalanced`: 's' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (s : @& String)
- HumanEval/HumanEval7, `filterBySubstring`: [function] I can't look into 'ForInStep.rec'.
- HumanEval/HumanEval72, `decideBallLTImpl`: So far a function that answers with a number can't get another function, unless it's clear from the start which one: Nat → Prop
- HumanEval/HumanEval80, `isHappy`: 's' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look: (s : @& String)
- compile/bytearray_order, `checkBoth`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `viaArray`: So far I can't take this apart, only go through it by number: x✝¹
- compile/bytearray_order, `viaReference`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `check`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `checkAll`: So far I can't take this apart, only go through it by number: x✝²
- compile/expr, `main`: 'LeanLean.levelData' is C, and nobody has proved what it does. To use it anyway, say so: compile_def said trusting LeanLean.levelData. Then the claim gets a condition that everyone can see.
- compile/extractClosedMutualBlock, `even`: [function] I can't look into 'Foo.mk'.
- compile/extractClosedMutualBlock, `odd`: [function] I can't look into 'Foo.mk'.
- compile/extractClosedMutualBlock, `main`: [function] I can't look into 'Foo.mk'.
- compile/extract_uaf, `trim`: I expected another question here: head✝.val ≤ UInt32.ofNatLT 127 Char.utf8Size._proof_1 and it's { toBitVec := link✝ >>> { shift := 1, plus := 1, fits := LeanLean.leanLayout._proof_1, short := LeanLean.leanLayout._proof_3 }.shift 
- compile/extract_uaf, `main`: I expected another question here: head✝.val ≤ UInt32.ofNatLT 127 Char.utf8Size._proof_1 and it's { toBitVec := link✝ >>> { shift := 1, plus := 1, fits := LeanLean.leanLayout._proof_1, short := LeanLean.leanLayout._proof_3 }.shift 
- compile/float, `tst4`: I can't turn this into x86-64 code yet: (LeanLean.Along.named { toBitVec := ((({ toBitVec := ({ addr := ({ addr := BitVec.setWidth 64 x_1_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_1_word + 
- compile/float, `tst3`: I can't turn this into x86-64 code yet: LeanLean.Along.named { toBitVec := ((({ toBitVec := ({ addr := ({ addr := BitVec.setWidth 64 x_2_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_2_word + 8
- compile/float_cases_bug, `main`: I counted 24 here before, and now it's 64.
- compile/lazylist, `LazyList.filter`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.iterate`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `iota`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.iterate₂`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.interleave`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.approx`: So far I can't take this apart, only go through it by number: t✝
- compile/lazylist, `LazyList.head`: So far I can't take this apart, only go through it by number: t✝
- compile/lazylist, `LazyList.append`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.join`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.bind`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.map`: [C] I can't look into 'Thunk.mk'.
- compile/lazylist, `LazyList.isEmpty`: So far I can't take this apart, only go through it by number: t✝
- compile/phashmap, `check2`: [function] I can't look into 'EStateM.Result.rec'.
- compile/phashmap, `check`: [function] I can't look into 'EStateM.Result.rec'.
- compile/phashmap2, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/phashmap3, `checkState`: 'Lean.PersistentHashMap.collectStats' calls itself through something else, like through a loop in it, or through another function that calls it back. So far I can't say what that comes to if nobody proved that it ends.
- compile/phashmap3, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/phashmap_alter, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/qsortBadLt, `main`: I didn't expect this question: x✝¹ < 2 ^ 63 The rest needs LeanLean.rowNeed 24 toArray✝.size + 24
- compile/reduceArity_overapp, `main`: [function] I can't look into 'Int'.
- compile/reusebug, `main`: I can't see that it doesn't hold more values at once than its stack is long: max (1 * limit.calls + 3 + 0) (max (2 * LeanLean.deep (Expr.addAux.run (Expr.Val (Int.ofNat 1)) (((Expr.Val (Int.ofNat 2)).Mul (Expr.Var "x")).Add (Expr.
- compile/slice_order, `checkBoth`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `describe`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `viaReference`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `check`: So far I can't take this apart, only go through it by number: x✝²
- compile/static_scalar_fields, `instBEqWithUSize.beq`: So far I can only load numbers of one or eight bytes from a value, and this one has type UInt32
- compile/static_scalar_fields, `instBEqScalars.beq`: So far I can only load numbers of one or eight bytes from a value, and this one has type UInt32
- compile/string_fromUTF8Lossy, `findMismatch`: So far I can't take this apart, only go through it by number: x✝¹
- compile/string_fromUTF8Lossy, `report`: So far I can't take this apart, only go through it by number: x✝¹
- compile/string_mark_linear, `setUnicode`: I expected another question here: head✝.val ≤ UInt32.ofNatLT 127 Char.utf8Size._proof_1 and it's { toBitVec := link✝ >>> { shift := 1, plus := 1, fits := LeanLean.leanLayout._proof_1, short := LeanLean.leanLayout._proof_3 }.shift 
- compile/string_mark_linear, `setAscii`: I expected another question here: head✝.val ≤ UInt32.ofNatLT 127 Char.utf8Size._proof_1 and it's { toBitVec := link✝ >>> { shift := 1, plus := 1, fits := LeanLean.leanLayout._proof_1, short := LeanLean.leanLayout._proof_3 }.shift 
- compile/string_mark_linear, `main`: I expected another question here: head✝.val ≤ UInt32.ofNatLT 127 Char.utf8Size._proof_1 and it's { toBitVec := link✝ >>> { shift := 1, plus := 1, fits := LeanLean.leanLayout._proof_1, short := LeanLean.leanLayout._proof_3 }.shift 
- compile/t2, `Expr.d`: [function] I can't look into 'Expr.rec'.
- compile/t2, `Expr.deriv`: [function] I can't look into 'Expr.rec'.
- compile/t2, `main`: [function] I can't look into 'Expr.rec'.
- compile/t4, `Expr.d`: [function] I can't look into 'Expr.rec'.
- compile/t4, `Expr.deriv`: [function] I can't look into 'Expr.rec'.
- compile/t4, `main`: [function] I can't look into 'Expr.rec'.
- compile/thunk, `compute`: So far I can't make this in one go: { fn := fun x => have xs := List.replicate 100000 v; List.foldl Nat.add 0 xs }
- compile/thunk, `test`: So far I can't take this apart, only go through it by number: x✝²
- compile/trie, `T.check`: '_private.Lean.Data.Trie.0.Lean.Data.Trie.values.go' calls itself through something else, like through a loop in it, or through another function that calls it back. So far I can't say what that comes to if nobody proved that it en
- compile/trie, `main`: '_private.Lean.Data.Trie.0.Lean.Data.Trie.values.go' calls itself through something else, like through a loop in it, or through another function that calls it back. So far I can't say what that comes to if nobody proved that it en
- compile/uset, `Point.y`: So far I can only load numbers of one or eight bytes from a value, and this one has type UInt32
- compile/uset, `Point.right`: So far I can only load numbers of one or eight bytes from a value, and this one has type UInt32
- compile_bench/binarytrees.st, `sumT`: 'sumT.make'.run' gives back a value in memory, of type Tree So far I can only make values in an ordinary function, and not in one that asks for memory with New.
- compile_bench/iterators, `primes`: [function] I can't look into 'PSigma.mk'.
- compile_bench/iterators, `main`: [function] I can't look into 'PSigma.mk'.
- compile_bench/qsort, `partition`: unknown free variable `_fvar.5026`
- compile_bench/qsort, `qsortAux`: unknown free variable `_fvar.68521`
- compile_bench/qsort, `qsort`: unknown free variable `_fvar.70045`
- compile_bench/qsort, `main`: [function] I can't look into 'EStateM.Result.rec'.
- compile_bench/rbmap_checkpoint, `main`: [function] I can't look into 'EStateM.Result.rec'.
- compile_bench/rbmap_checkpoint2, `main`: [function] I can't look into 'EStateM.Result.rec'.
- compile_bench/unionfind, `ExceptT'.lift`: I don't know yet how a function gets or gives back something of type Id UInt64
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore.allowMatch`: I don't know yet how a function gets or gives back something of type Id Bool

## The compiler's own proof doesn't check

- HumanEval/HumanEval1, `separateParenGroups`: (kernel) application type mismatch dite (snd - 1 = 0) argument has type Decidable (x.2.2.2.snd.snd - 1 = 0) but function has type [h : Decidable (snd - 1 = 0)] → (snd - 1 = 0 → Nat) → (¬snd - 1 = 0 → Nat) → Nat
- HumanEval/HumanEval20, `findClosestElements`: (kernel) let-declaration type mismatch 'this'
- HumanEval/HumanEval47, `median`: (kernel) let-declaration type mismatch 'this'
- HumanEval/HumanEval70, `strangeSortArray`: (kernel) application type mismatch strangeSortArray._proof_3 xs i argument has type Fin sorted.size but function has type ∀ (i : Fin (xs.mergeSort fun x1 x2 => decide (x1 ≤ x2)).size), ↑i / 2 < (xs.mergeSort fun x1 x2 => decide (x
- HumanEval/HumanEval72, `willItFly`: (kernel) application type mismatch decide (LeanLean.itemIn ⋯ x.1 (x.2.1 - 1) = LeanLean.itemIn ⋯ x.1 (x.1.size - 1 - (x.2.1 - 1))) argument has type Decidable (x.1[x.2.1 - 1] = x.1[x.1.size - 1 - (x.2.1 - 1)]) but function has typ
- compile/append, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/arity_bug1, `MyStateT.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile/arity_bug1, `MyStateT.run`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile/bytearray_order, `viaInstances`: I counted this another way before: LeanLean.Lib.room x✝ { get := if x_2 ≤ x_3 then x_3 else x_2 }.get (LeanLean.spend spare.out h✝²¹) and LeanLean.Lib.room x✝ x_3 (spare.out - 256)
- compile/float, `tst5`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/large_closure_bug, `ExtractNonDet.pure'`: Application type mismatch: The argument ExtractNonDet (pure x) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (pure x))
- compile/large_closure_bug, `ExtractNonDet.liftM`: Application type mismatch: The argument ExtractNonDet (liftM x) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (liftM x))
- compile/large_closure_bug, `ExtractNonDet.bind`: Application type mismatch: The argument ExtractNonDet (x >>= f) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (x >>= f))
- compile/large_closure_bug, `State.m_marked_client_request`: (kernel) declaration type mismatch, 'corpusAt.State.m_marked_client_request.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (State fun a => UInt64)) (se
- compile/large_closure_bug, `State.m_client_request`: (kernel) declaration type mismatch, 'corpusAt.State.m_client_request.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (State fun a => UInt64)) (self_word
- compile/large_closure_bug, `NonDetT.bind`: Application type mismatch: The argument NonDetT Id UInt64 has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (NonDetT Id UInt64)
- compile/large_closure_bug, `State.Label.toDomain`: Application type mismatch: The argument List Type has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (List Type)
- compile/map_big, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/overflow3, `main`: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
- compile/slice_order, `viaPackage`: The proof for 'corpusAt.viaPackage.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaPackage.m
- compile/slice_order, `viaInstances`: The proof for 'corpusAt.viaInstances.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaInstanc
- compile/string_fromUTF8Lossy, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/string_push, `mkChars`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/string_push, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/thunk, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/vector_mark_linear_copy, `bad`: I counted this another way before: 24 and then if h : 0 < x✝ then if h : 0 < x✝ then 24 + 24 else 24 + 24 else if h : 0 < x✝ then 24 + 24 else 24 + 24
- compile/vector_modify, `modifyRows`: (kernel) application type mismatch Vector.mk (LeanLean.pushTimes (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1) x.1 #[]) ⋯ argument has type (Array.replicate x.1 (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1)).size = x.1 but function has type (LeanLean.pus
- compile_bench/unionfind, `ExceptT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value f_word (LeanLean.made f.out) :: LeanLean.Holder.value link✝ (LeanLean.mad
- compile_bench/unionfind, `StateT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile_bench/unionfind, `run`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value s_word (LeanLean.ma
- compile_bench/workspaceSymbolsNewRanges, `containsInOrderLower.go`: I counted this another way before: containsInOrderLower.go.run.room x✝⁴ x✝³ x✝² { byteIdx := LeanLean.afterAt x✝³ byteIdx✝ } { calls := x✝.calls - 1 } ⋯ ⋯ and containsInOrderLower.go.run.room x✝⁴ x✝³ { byteIdx := byteIdx✝¹ } { byt
- compile_bench/workspaceSymbolsNewRanges, `containsInOrderLower`: I counted this another way before: containsInOrderLower.run.making_go.room x✝⁴ x✝³ x✝² { byteIdx := LeanLean.afterAt x✝³ byteIdx✝ } { calls := x✝.calls - 1 } ⋯ ⋯ and containsInOrderLower.run.making_go.room x✝⁴ x✝³ { byteIdx := byt
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScore?`: I counted this another way before: _root_.fuzzyMatchScore?.run.making_go.room x✝⁴ x✝³ x✝² { byteIdx := LeanLean.afterAt x✝³ byteIdx✝ } { calls := x✝.calls - 1 } ⋯ ⋯ and _root_.fuzzyMatchScore?.run.making_go.room x✝⁴ x✝³ { byteIdx 
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScoreWithThreshold?`: I counted this another way before: _root_.fuzzyMatchScoreWithThreshold?.run.making_go.room x✝⁴ x✝³ x✝² { byteIdx := LeanLean.afterAt x✝³ byteIdx✝ } { calls := x✝.calls - 1 } ⋯ ⋯ and _root_.fuzzyMatchScoreWithThreshold?.run.making_
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatch`: I counted this another way before: _root_.fuzzyMatch.run.making_go.room x✝⁴ x✝³ x✝² { byteIdx := LeanLean.afterAt x✝³ byteIdx✝ } { calls := x✝.calls - 1 } ⋯ ⋯ and _root_.fuzzyMatch.run.making_go.room x✝⁴ x✝³ { byteIdx := byteIdx✝¹

## Pieces of strings, and their bytes

- HumanEval/HumanEval101, `wordsString`: I counted this another way before: 40 and then String.Pos.casesOn (motive := fun z => { offset := { byteIdx := x✝¹ + (LeanLean.nextFit (fun x => decide (x = ',' ∨ x = ' ')) x✝³ x✝² x✝¹ - x✝¹) }, isValid := ⋯ } = z → Nat) { offset 
- HumanEval/HumanEval15, `stringSequence`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachNumber (fun x c => ForInStep.yield (match c, toString ((String.toSlice ∘ Nat.repr) x) with | none, sl => some sl | some str, sl =>
- HumanEval/HumanEval161, `solve`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval18, `howManyTimes`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.overWalk (fun x c => match if (string.sliceFrom (String.Internal.ofToSliceWithProof x).val).startsWith substring = true then some (Str
- HumanEval/HumanEval27, `flipCase`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval29, `filterByPrefix`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval50, `encodeShift`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval50, `decodeShift`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval89, `encrypt`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/bytearray_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/char_escape, `main`: So far I can't look at the bytes of a string one by one, only at its letters: v✝.1
- compile/nat_shiftl, `testBig`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/nat_shiftl, `test`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/nat_shiftr, `test`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/slice_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/slice_order, `viaCopy`: So far I can't look at the bytes of a string one by one, only at its letters: s.str.1
- compile/string_push, `check`: So far I can't look at the bytes of a string one by one, only at its letters: s.1
- compile/trie, `T.insert`: So far I can't look at the bytes of a string one by one, only at its letters: x_2.1
- compile/trie, `Array.matchPrefix`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.loopOver (fun x a => (if (x == LeanLean.eachLetter (fun c t => pure (ForInStep.yield (t.push c))) x_1 (v✝⁷ + (x_1.toSlice.startPos.nex
- compile/trie, `Array.findPrefix`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/trie, `Array.sorted`: So far I can't look at the bytes of a string one by one, only at its letters: v✝¹.1
- compile/typeFormerPolymorphism, `main`: [C with no meaning] I can't look into 'String.Internal.append'.

## Types that it can't describe yet

- HumanEval/HumanEval1, `parens`: How much of the stack this needs depends on something that the function only finds out on the way: 1 * v✝.length + 3
- HumanEval/HumanEval14, `allPrefixes`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.overWalk (fun x c => pure (ForInStep.yield (c.push (string.sliceTo x.val)))) v✝ v✝²
- HumanEval/HumanEval17, `parseMusic`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachIn (fun x a => let r := a; match x with | (a_1, b) => have r := ⟨r.val.insert a_1 b, ⋯⟩; pure (ForInStep.yield r)) v✝⁹ v✝
- HumanEval/HumanEval4, `Std.Iter.sum`: no one type
- HumanEval/HumanEval40, `triplesSumToZero`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.countOver (fun x => x_2 + 1) (fun x => x_1.size) (fun i h a => (if -(x_1[x_2] + x_1[i]) ∈ x_3.insert (LeanLean.itemIn ⋯ x_1 (x_2 - 1))
- HumanEval/HumanEval72, `decidableBallLTImpl`: no one type
- HumanEval/HumanEval74, `Std.Iter.sum`: no one type
- compile/apply_m_overapp, `mk`: So far I can't look at something when the type of the rest depends on it: n
- compile/large_closure_bug, `canonicalFieldRepresentation`: So far I can't do this with a value of this type: List Type
- compile/large_closure_bug, `FieldRepresentation.set`: no one type
- compile/large_closure_bug, `NonDetT.extract`: So far I can't do this with a value of this type: VeilM UInt64 UInt64
- compile/large_closure_bug, `initExec`: no one type
- compile/reduceArity_overapp, `curry`: So far I can't do this with a value of this type: List Type
- compile/typeFormerPolymorphism, `foo`: no one type
- compile/vector_mark_linear, `double`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.Compile.turns n (fun i a => (have ys := a; have ys := ys.set! i (2 * (Vector.mk toArray size_toArray)[i]!); pure (ForInStep.yield ys))
- compile/vector_mark_linear, `grow`: So far I can't look at something when the type of the rest depends on it: n
- compile_bench/qsort, `checkSortedAux`: So far I can't count how much room this needs, because that depends on how long something can be: a.size < 2 ^ 61
- compile_bench/sigmaIterator, `Std.Iter.sigma`: no one type
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.Monadic.modifyStep`: no one type
- compile_bench/sigmaIterator, `f`: no one type

## Too much to remember at once for the registers

- HumanEval/HumanEval106, `f''`: 'f''.making_turns' has too much to remember on the way: there are only 5 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, and 
- HumanEval/HumanEval115, `maxFill`: 'maxFill.making_overWalk' has too much to remember on the way: there are only 4 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its ow
- HumanEval/HumanEval130, `tri'`: 'tri'.making_turns' has too much to remember on the way: there are only 5 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, and
- HumanEval/HumanEval35, `maxElement`: 'maxElement.making_loop' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own
- compile/overflow1, `OverflowIte`: 'corpusAt.OverflowIte.making_loop' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.
- compile/overflow1, `main`: 'said.making_loop' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.
- compile/overflow2, `OverflowFold`: 'corpusAt.OverflowFold.making_loop' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.
- compile/overflow2, `main`: 'said.making_loop' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.
- compile/str, `showChars`: 'showChars.making' has too much to remember on the way: there are only 4 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, and 
- compile/t2, `Expr.nestAux`: 'Expr.nestAux.making' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, a
- compile/t2, `Expr.nest`: 'Expr.nest.making_nestAux' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its o
- compile/t4, `Expr.nestAux`: 'Expr.nestAux.making' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, a
- compile/t4, `Expr.nest`: 'Expr.nest.making_nestAux' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its o
- compile_bench/iterators, `printEveryNthSliceBased`: 'printEveryNthSliceBased.making_eachPart' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.
- compile_bench/iterators, `printEveryNth`: 'printEveryNth.making_eachIn' has too much to remember on the way: there are only 4 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of it
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore.set`: 'fuzzyMatchCore.set.making' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is.

## Ranges like `1...=n`, and iterators like `xs.iter`

- HumanEval/HumanEval0, `hasCloseElements`: (kernel) application type mismatch hasCloseElements._proof_3 xs i ⟨h.left, h.right⟩.right argument has type i < (0...sorted.size - 1).upper but function has type i ∈ *...(xs.mergeSort fun x1 x2 => decide (x1 ≤ x2)).size - 1 → ∀ (_
- HumanEval/HumanEval121, `solution`: [function] I can't look into 'Std.IterStep.rec'.
- HumanEval/HumanEval130, `tri`: [function] I can't look into 'Std.IterStep.rec'.
- HumanEval/HumanEval38, `encodeArray`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval39, `primeFib.go`: I can't turn this into x86-64 code yet: LeanLean.eachNumber (fun x c => if ((ULift.up ∘ fun i => decide (i * i ≤ j)) x).down = true then match if decide (x ∣ j) = true then some x else none with | none => pure (ForInStep.yield c) 
- HumanEval/HumanEval39, `primeFib`: I can't turn this into x86-64 code yet: LeanLean.eachNumber (fun x c => if ((ULift.up ∘ fun i => decide (i * i ≤ j)) x).down = true then match if decide (x ∣ j) = true then some x else none with | none => pure (ForInStep.yield c) 
- HumanEval/HumanEval59, `largestPrimeFactor`: I can't turn this into x86-64 code yet: 2...=n So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval69, `search`: [function] I can't look into 'Std.IterStep.rec'.
- HumanEval/HumanEval73, `smallestChange`: [function] I can't look into 'Std.IterStep.rec'.
- compile/ctorIdx, `program.check`: So far I can't follow this: fun a b hab hna => Std.Rxo.Iterator.instIteratorLoop._proof_3 val a b hab hna
- compile/ctorIdx, `main`: So far I can't follow this: fun a b hab hna => Std.Rxo.Iterator.instIteratorLoop._proof_3 val a b hab hna
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.inner`: (kernel) declaration type mismatch, 'corpusAt.Std.Iterators.Types.SigmaIterator.inner.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (Std.Iterators.Typ
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.parameter`: (kernel) declaration type mismatch, 'corpusAt.Std.Iterators.Types.SigmaIterator.parameter.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (Std.Iterators
- compile_bench/sigmaIterator, `g`: I can't put something else in the place of this: internalState✝ in (match (motive := (x : Std.IterStep (Std.Iter Nat) Nat) → (match x with | Std.IterStep.yield it' out => g.f.within { calls := x✝.calls - 1 }.calls it' (x✝¹ + out) 

## Comparing two values with `=` or `==` on the way, or asking `x ∈ xs`

- HumanEval/HumanEval21, `rescaleToUnit`: So far I can only compare numbers, and this compares values: x_6 ≤ x_1[x_5]
- HumanEval/HumanEval40, `triplesSumToZero'.loop₂`: So far I can only compare numbers, and this compares values: -(xs[j] + xs[k]) ∈ index
- HumanEval/HumanEval40, `triplesSumToZero'.loop₁`: So far I can only compare numbers, and this compares values: -(x_1[x_2] + x_1[x_3]) ∈ x_4
- HumanEval/HumanEval40, `triplesSumToZero'`: So far I can only compare numbers, and this compares values: -(x_1[x_2] + x_1[x_3]) ∈ x_4
- HumanEval/HumanEval43, `pairsSumToZero.go`: So far I can only compare numbers, and this compares values: -head ∈ seen
- HumanEval/HumanEval43, `pairsSumToZero`: So far I can only compare numbers, and this compares values: -head ∈ x_2
- HumanEval/HumanEval57, `monotonic`: 'List.instDecidablePairwise' decides something with a function that calls itself. I have to call that, and it has no machine code yet. Compile it first, with compile_def.
- HumanEval/HumanEval64, `vowelsCount`: So far I can only compare numbers, and this compares values: LeanLean.letterAt x_1 x_3 ∈ vowels
- HumanEval/HumanEval68, `pluck`: So far I can only compare numbers, and this compares values: (x_1 % 2 == 1, x_1) ≤ (head % 2 == 1, head)
- HumanEval/HumanEval78, `hexKey`: So far I can only compare numbers, and this compares values: LeanLean.letterAt x_1 x_3 ∈ primes
- compile/bytearray_order, `viaRuntime`: So far I can only compare numbers, and this compares values: a = b
- compile/slice_order, `viaRuntime`: So far I can only compare numbers, and this compares values: s < t

## A `match` where it can't rule out a case, or a condition that it can't prove

- compile/apply_m_overapp, `apply20`: I can't see that this holds: 2 * v✝.1 + 1 < 2 ^ 64
- compile/t2, `Expr.mul`: I can't see that this holds: a✝² = 0
- compile/t2, `Expr.add`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.mulAux`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.mul`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.addAux`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.add`: I can't see that this holds: a✝² = 0
- compile/vector_modify, `main`: I can't see that this holds: b.out ≤ (P✝.bytes 64).out.left desk + n.out
- compile_bench/nat_repr, `main`: I can't see that this holds: (LeanLean.eachLetter (fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (ForInStep.done (some false, lastWasDigit)) else have lastWasDigit := false; pure (F
- compile_bench/qsort, `partitionAux`: I can't see that this holds: x_1 x_4[UInt32.toNat x_6]! x_3 = true
- compile_bench/sigmaIterator, `main`: I can't see that this holds: (LeanLean.eachLetter (fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (ForInStep.done (some false, lastWasDigit)) else have lastWasDigit := false; pure (F
- compile_bench/unionfind, `find`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqsAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqs`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntryAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntry`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `union`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePackAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePack`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63

## Making a `ByteArray` or a `FloatArray`

- compile/bytearray_bug, `main`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `randomBytes`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `capacities`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `pattern`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `fillFloats`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `growFloats`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `fillBytes`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `growBytes`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `main`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear_copy, `bad`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear_copy, `main`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `randomInputs`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `words`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `reference`: So far I can't make this in one go: { data := #[] }
- compile/string_mark_linear_copy, `bad`: So far I can't make this in one go: { toByteArray := v✝.utf8Encode, isValidUTF8 := ⋯ }
- compile/string_mark_linear_copy, `main`: So far I can't make this in one go: { toByteArray := v✝.utf8Encode, isValidUTF8 := ⋯ }

## Seeing that a function ends, when it isn't one plain number that gets smaller

- HumanEval/HumanEval25, `factorizeAssumingFactorsGE`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorizeAssumingFactorsGE.maki
- HumanEval/HumanEval25, `factorize`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorize.making_factorizeAssum
- HumanEval/HumanEval38, `encodeVector`: I can't see that this gets smaller: x_2 - v✝¹ lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 x_3 : Nat x_4 : Vector UInt64 x_1 corpusAt.encodeVector.making_countOver_2.room : (x_1_1 x_2_1 x_3_1 : Nat) → (x_4_1 :
- HumanEval/HumanEval59, `dividePower`: I can't turn this into x86-64 code yet: dividePower ⟨n.val / d, ⋯⟩ d hd I can't see that this gets smaller here: n.val
- HumanEval/HumanEval77, `isCubeOfRange`: I can't see that this gets smaller: (v✝ - lower).toNat lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x lower upper : Int isCubeOfRange.room : (x_1 lower_1 upper_1 : Int) → _root_.isCubeOfRange.room.size x_1 lower_1 upp
- HumanEval/HumanEval77, `isCube`: I can't see that this gets smaller: (v✝ - x_2).toNat lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 x_3 : Int isCube.making_isCubeOfRange.room : (x_1_1 x_2_1 x_3_1 : Int) → _root_.isCube.making_isCubeOfRange.roo
- compile_bench/iterators, `isolatedZip`: I can't see that this gets smaller: match v✝ with | (s, fst, t) => (match s with | (xs, i) => xs.size - i) + match t with | (xs, i) => xs.size - i lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : (Array Nat × Nat) ×
- compile_bench/rbmap_library, `mkMapAux`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.
- compile_bench/rbmap_library, `mkMap`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.
- compile_bench/rbmap_library, `main`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.

## Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!`

- HumanEval/HumanEval19, `sortNumbers`: [function] I can't look into 'Std.IterM.mk'.
- HumanEval/HumanEval38, `decodeCyclic`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval38, `encodeCyclic`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval67, `fruitDistribution`: [function] I can't look into 'Std.Iter.mk'.
- HumanEval/HumanEval86, `antiShuffle`: [function] I can't look into 'Std.Iter.mk'.
- compile_bench/binarytrees.st, `main`: So far I can't follow this: (Classical.choice ⋯).1 s

## `TreeMap` and `TreeSet`

- HumanEval/HumanEval123, `oddCollatz₁.collectOddCollatz`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts n✝ : { n // Acc CollatzRel n } acc : Std.TreeSet Nat compare oddCollatz₁.collectOddCollatz.room : (n : { n // Acc Coll
- HumanEval/HumanEval123, `oddCollatz₁`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : { n // Acc CollatzRel n } x_2 : Std.TreeSet Nat compare oddCollatz₁.making_collectOddCollatz.room : (x_1_1 : { n
- HumanEval/HumanEval123, `oddCollatz₀.collectOddCollatz`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval123, `oddCollatz₀`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval26, `counter`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval26, `removeDuplicates`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval58, `common`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval69, `frequencies`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.

## A number that may not fit in a register, from another function

- HumanEval/HumanEval24, `largestDivisor.go`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- HumanEval/HumanEval24, `largestDivisor`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- compile/apply_m_overapp, `main`: I can't see that this fits in a register: mk 20 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20
- compile/uset, `main`: I can't see that this fits in a register: n✝.toNat

## Fractions, `Rat`

- HumanEval/HumanEval2, `truncateNumber`: [function] I can't look into 'Rat.sub'.
- HumanEval/HumanEval4, `mean`: [function] I can't look into 'Rat.add'.
- HumanEval/HumanEval4, `meanAbsoluteDeviation`: [function] I can't look into 'Rat.add'.
- HumanEval/HumanEval45, `triangleArea`: [function] I can't look into 'Rat.mul'.

## Calling a function that works for any type and calls itself, like `List.replicate`

- HumanEval/HumanEval123, `tryDecideTermination`: So far I can only compile functions for one fixed type, and 'P' can be any type.
- HumanEval/HumanEval123, `extractProof`: So far I can only compile functions for one fixed type, and 'P' can be any type.
- HumanEval/HumanEval51, `removeVowels`: I can't turn this into x86-64 code yet: List.elem { val := { toBitVec := ({ addr := BitVec.setWidth 64 x_1_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_1_word + 8) }) { } ⋯).toBitVec >>> { shi

## Functions that call each other

- compile/bytearray_order, `allUpTo`: These functions call each other, and so far I can only do that for one that calls itself: 'allUpTo' and '@List.mapTR.loop'
- compile/slice_order, `allUpTo`: These functions call each other, and so far I can only do that for one that calls itself: 'allUpTo' and '@List.mapTR.loop'
- compile/slice_order, `exhaustive`: These functions call each other, and so far I can only do that for one that calls itself: 'exhaustive.run', 'allUpTo', and '@List.mapTR.loop'

## Hash maps and hash sets, which need `USize` and a hash

- HumanEval/HumanEval16, `countDistinctCharacters`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
- compile/hashmap_mark_linear, `shrink`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
- compile/hashmap_mark_linear, `build`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
- compile/hashmap_mark_linear, `main`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.

## Numbers with a decimal point, `Float`

- compile/float, `checkModel`: I can't turn this into x86-64 code yet: f.toModel.toBits So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and
- compile/float, `mkFoo`: I can't turn this into x86-64 code yet: { toList := [Float.ofBits 4607182418800017408, Float.ofBits 4621819117588971520, Float.ofBits 4636737291354636288, Float.ofBits 4652007308841189376, Float.ofBits 4666723172467343360, Float.o
- compile/float, `tst2`: I can't turn this into x86-64 code yet: { toList := [Float.ofBits 4607182418800017408, Float.ofBits 4621819117588971520, Float.ofBits 4636737291354636288, Float.ofBits 4652007308841189376, Float.ofBits 4666723172467343360, Float.o
- compile/float, `tst1`: [C with no meaning] I can't look into 'Float.toString'.
- compile/float, `main`: [C with no meaning] I can't look into 'Float.toString'.

## Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library

- HumanEval/HumanEval123, `oddCollatz₂.collectOddCollatz`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval123, `oddCollatz₂`: [axiom] I can't look into 'Classical.choice'.
