# What compiles today

`python3 -I scripts/corpus.py page Corpus/count.jsonl` makes this page. [README.md](README.md) says what the numbers mean.

**17 of 181 programs compile whole, and 142 of their 509 functions. 750 of 750 calls give the same answer as Lean's own code.**

## What stops the rest

| Programs | Nothing else stops them | Functions | What's missing |
| --- | --- | --- | --- |
| 48 | 26 | 86 | Compiling takes too long, or too much memory |
| 30 | 25 | 40 | Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!` |
| 23 | 13 | 43 | Ranges like `1...=n`, and iterators like `xs.iter` |
| 21 | 7 | 27 | Comparing two values with `=` or `==` on the way, or asking `x ∈ xs` |
| 18 | 2 | 56 | Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library |
| 17 | 3 | 28 | The compiler's own proof doesn't check |
| 14 | 3 | 20 | Types that it can't describe yet |
| 10 | 6 | 15 | Seeing that a function ends, when it isn't one plain number that gets smaller |
| 10 | 2 | 13 | Something else |
| 9 | 3 | 11 | Answers that Lean makes up when there's none: `xs[i]!`, `toNat!`, `head!` |
| 6 | 3 | 13 | `USize` |
| 6 | 3 | 19 | Making a `ByteArray` or a `FloatArray` |
| 6 | 0 | 13 | A `match` where it can't rule out a case, or a condition that it can't prove |
| 6 | 2 | 8 | Pieces of strings, and their bytes |
| 5 | 4 | 6 | Fractions, `Rat` |
| 5 | 3 | 9 | `TreeMap` and `TreeSet` |
| 3 | 2 | 5 | A number that may not fit in a register, from another function |
| 3 | 0 | 8 | Functions that call each other |
| 3 | 2 | 17 | Numbers with a decimal point, `Float` |
| 2 | 0 | 4 | Too much to remember at once for the registers |
| 1 | 0 | 2 | Calling a function that works for any type and calls itself, like `List.replicate` |
| 1 | 1 | 3 | Hash maps and hash sets, which need `USize` and a hash |

## Where they're from

| Folder | Programs that compile whole | Functions that compile |
| --- | --- | --- |
| `HumanEval` | 10 of 93 | 48 of 185 |
| `compile` | 7 of 75 | 63 of 220 |
| `compile_bench` | 0 of 13 | 31 of 104 |

## What compiles whole

- HumanEval/HumanEval102
- HumanEval/HumanEval114
- HumanEval/HumanEval139
- HumanEval/HumanEval28
- HumanEval/HumanEval3
- HumanEval/HumanEval30
- HumanEval/HumanEval41
- HumanEval/HumanEval42
- HumanEval/HumanEval52
- HumanEval/HumanEval8
- compile/534
- compile/arrayMk
- compile/escape
- compile/link_lake
- compile/t1
- compile/tuple
- compile/unreachable

## Compiling takes too long, or too much memory

- HumanEval/HumanEval109, `countBreakPoints`: too slow
- HumanEval/HumanEval109, `move_one_ball`: too slow
- HumanEval/HumanEval110, `VectorPair.exchange`: too slow
- HumanEval/HumanEval12, `List.argmax`: too slow
- HumanEval/HumanEval12, `List.argmax?`: too slow
- HumanEval/HumanEval121, `solution`: too much memory
- HumanEval/HumanEval122, `intToString`: too slow
- HumanEval/HumanEval128, `prodSigns`: too slow
- HumanEval/HumanEval133, `sumSquares`: too slow
- HumanEval/HumanEval155, `Nat.digits`: too slow
- HumanEval/HumanEval155, `Tally.count`: too slow
- HumanEval/HumanEval155, `Tally.evenOddCount`: too slow
- HumanEval/HumanEval156, `intToMiniRoman2`: too slow
- HumanEval/HumanEval35, `maxElement`: too slow
- HumanEval/HumanEval44, `changeBase`: too slow
- HumanEval/HumanEval49, `modp`: too slow
- HumanEval/HumanEval50, `encodeShift`: too slow
- HumanEval/HumanEval50, `decodeShift`: too slow
- HumanEval/HumanEval77, `isCubeOfRange`: too slow
- HumanEval/HumanEval77, `isCube`: too slow
- HumanEval/HumanEval89, `encrypt`: too slow
- compile/array, `main`: too slow
- compile/array_mark_linear, `main`: too slow
- compile/array_mark_linear_copy, `main`: too slow
- compile/array_test, `main`: too slow
- compile/bigctor, `mkFoo`: too slow
- compile/bigctor, `Foo.yy10`: too slow
- compile/bitvec_zero_counts, `main`: too slow
- compile/bytearray_order, `instBEqResults.beq`: too slow
- compile/bytearray_order, `viaArray`: too slow
- compile/bytearray_order, `report`: too slow
- compile/bytearray_order, `boundaries`: too much memory
- compile/closure_bug1, `f`: too slow
- compile/closure_bug2, `f`: too slow
- compile/closure_bug3, `f`: too slow
- compile/closure_bug4, `f`: too slow
- compile/closure_bug5, `f`: too slow
- compile/closure_bug6, `f`: too slow
- compile/closure_bug7, `f`: too slow
- compile/closure_bug8, `f`: too slow
- compile/float_cases_bug, `main`: too slow
- compile/lazylist, `main`: too slow
- compile/module, `main`: too slow
- compile/nat_shiftl, `main`: too much memory
- compile/nat_shiftr, `main`: too much memory
- compile/partial, `main`: too slow
- compile/qsortBadLt, `main`: too much memory
- compile/slice_order, `instBEqResults.beq`: too slow
- compile/slice_order, `report`: too slow
- compile/slice_order, `boundaries`: too much memory
- compile/str, `showChars`: too slow
- compile/str, `main`: too slow
- compile/strictAndOr, `main`: too slow
- compile/thunk, `test`: too slow
- compile/trigraphs, `main`: too slow
- compile_bench/iterators, `longChainOfCombinators`: too slow
- compile_bench/iterators, `isolatedSteppedRange`: too much memory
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

## Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!`

- HumanEval/HumanEval1, `parens`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval1, `separateParenGroups`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval1, `isBalanced`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval101, `wordsString`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval119, `computeBalance`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval119, `matchParens`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval14, `allPrefixes`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval15, `stringSequence`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval16, `countDistinctCharacters`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval161, `reverseString`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval161, `solve`: So far I can only compare numbers, and this compares values: Std.Iter.anyM (fun x => pure ((fun x => match x with | String.Slice.Pattern.SearchStep.matched startPos endPos => true | x => false) x)) { internalState := { currPos := 
- HumanEval/HumanEval18, `howManyTimes`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval19, `sortNumbers`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval23, `strlen`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval36, `fizzBuzz`: I can't turn this into x86-64 code yet: { internalState := { internalState := { inner := { internalState := { inner := (0...n).iter.toIterM } } } }.internalState } So far I only know loops like `for i in [a:b]`, `for i in a...b` a
- HumanEval/HumanEval38, `decodeCyclic`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval38, `encodeCyclic`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval48, `isPalindrome`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval51, `removeVowels`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval54, `sameChars`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval56, `isBalanced`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval56, `correctBracketing`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval6, `computeMaxDepth`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval6, `parseNestedParens`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval61, `isBalanced`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval61, `correctBracketing`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval64, `vowelsCount`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval65, `reverse`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval66, `digitSum`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval67, `fruitDistribution`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval7, `filterBySubstring`: So far I can only compare numbers, and this compares values: Std.Iter.anyM (fun x => pure ((fun x => match x with | String.Slice.Pattern.SearchStep.matched startPos endPos => true | x => false) x)) { internalState := String.Slice.
- HumanEval/HumanEval78, `hexKey`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval80, `isHappy`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval84, `solve`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval86, `antiShuffle`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile/extract_uaf, `trim`: [axiom] I can't look into 'Classical.choice'.
- compile/slice_order, `slicesOf`: [proof] I can't look into 'Std.Rxc.Iterator.instIteratorLoop._proof_8'.
- compile/string_mark_linear, `setUnicode`: [axiom] I can't look into 'Classical.choice'.
- compile/string_mark_linear, `setAscii`: [axiom] I can't look into 'Classical.choice'.
- compile/string_mark_linear, `main`: [axiom] I can't look into 'Classical.choice'.

## Ranges like `1...=n`, and iterators like `xs.iter`

- HumanEval/HumanEval100, `makeAPile₂`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval100, `makeAPile₁`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval106, `f''`: [proof] I can't look into 'Std.Rxc.Iterator.instIteratorLoop._proof_8'.
- HumanEval/HumanEval106, `f'`: [proof] I can't look into 'Std.Rxc.Iterator.instIteratorLoop._proof_8'.
- HumanEval/HumanEval106, `f`: [proof] I can't look into 'Std.Rxc.Iterator.instIteratorLoop._proof_8'.
- HumanEval/HumanEval110, `isExchangePossible`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval115, `maxFill`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval122, `addElements`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval126, `isSorted`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval127, `isPrime`: I can't turn this into x86-64 code yet: { internalState := { inner := { internalState := { inner := (2...n).iter.toIterM } } } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For
- HumanEval/HumanEval127, `intersection`: So far I can only compare numbers, and this compares values: 2 ≤ v✝⁴ ∧ (forIn { internalState := { inner := { internalState := { inner := { internalState := { next := v✝¹, upperBound := upper } } } } } } v✝ fun x acc => ForInStep.
- HumanEval/HumanEval130, `tri'`: [proof] I can't look into 'Std.Rxc.Iterator.instIteratorLoop._proof_8'.
- HumanEval/HumanEval150, `isPrime`: I can't turn this into x86-64 code yet: { internalState := { inner := { internalState := { inner := (2...n).iter.toIterM } } } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For
- HumanEval/HumanEval150, `x_or_y`: So far I can only compare numbers, and this compares values: 2 ≤ v✝⁴ ∧ (forIn { internalState := { inner := { internalState := { inner := { internalState := { next := v✝¹, upperBound := upper } } } } } } v✝ fun x acc => ForInStep.
- HumanEval/HumanEval31, `isPrime`: I can't turn this into x86-64 code yet: { internalState := { inner := { internalState := { inner := (2...n).iter.toIterM } } } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For
- HumanEval/HumanEval38, `encodeArray`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval38, `encodeVector`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval39, `isPrime`: I can't turn this into x86-64 code yet: { internalState := { inner := { internalState := { inner := (2...n).iter.toIterM } } } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For
- HumanEval/HumanEval46, `fib4`: I can't turn this into x86-64 code yet: *...n - 3 So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval55, `fib`: I can't turn this into x86-64 code yet: Classical.choice ⋯ I can't look into this function.
- HumanEval/HumanEval59, `largestPrimeFactor`: I can't turn this into x86-64 code yet: 2...=n So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval60, `sumToN'`: I can't turn this into x86-64 code yet: (1...=n).iter So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval63, `fibfib`: I can't turn this into x86-64 code yet: *...n - 2 So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval65, `circularShift`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval73, `smallestChange`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval74, `totalMatch`: So far I can only compare numbers, and this compares values: (forIn { internalState := { inner := { internalState := { array := xs, pos := v✝¹ } } } } v✝ fun x acc => ForInStep.yield ((fun x1 x2 => x1 + x2) acc x)) ≤ (fun zs => (S
- compile/ctorIdx, `program.check`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- compile/ctorIdx, `main`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- compile_bench/iterators, `printEveryNthSliceBased`: [axiom] I can't look into 'Classical.choice'.
- compile_bench/iterators, `printEveryNth`: (kernel) application type mismatch LeanLean.Fine.bare_free h✝ (id (congrArg (fun x => (LeanLean.made x).bare) (id (Eq.refl { internalState := { next := Classical.choose h✝¹ } })))) argument has type (LeanLean.made { internalState 
- compile_bench/iterators, `numDivisors`: I can't turn this into x86-64 code yet: { internalState := { inner := (1...=n).iter.toIterM } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function 
- compile_bench/iterators, `isPrime`: I can't turn this into x86-64 code yet: { internalState := { inner := (1...=n).iter.toIterM } } So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function 
- compile_bench/iterators, `isolatedZip`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedDropWhile`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedTakeWhile`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedDrop`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedTake`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedFilterMap`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `isolatedMap`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/iterators, `sum₁`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.inner`: (kernel) declaration type mismatch, 'corpusAt.Std.Iterators.Types.SigmaIterator.inner.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (Std.Iterators.Typ
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.parameter`: (kernel) declaration type mismatch, 'corpusAt.Std.Iterators.Types.SigmaIterator.parameter.making._proof_9' has type ∀ (lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts) (desk : LeanLean.Word) (self : Erased (Std.Iterators
- compile_bench/sigmaIterator, `g`: I can't turn this into x86-64 code yet: f (Std.Iter.filter (fun x => decide True) (*...n).iter).sigma 0 So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make 

## Comparing two values with `=` or `==` on the way, or asking `x ∈ xs`

- HumanEval/HumanEval21, `rescaleToUnit`: So far I can only compare numbers, and this compares values: x_6 ≤ x_1[x_5]
- HumanEval/HumanEval40, `triplesSumToZero'.loop₂`: So far I can only compare numbers, and this compares values: -(xs[j] + xs[k]) ∈ index
- HumanEval/HumanEval40, `triplesSumToZero'.loop₁`: So far I can only compare numbers, and this compares values: -(x_1[x_2] + x_1[x_3]) ∈ x_4
- HumanEval/HumanEval43, `pairsSumToZero.go`: So far I can only compare numbers, and this compares values: -head ∈ seen
- HumanEval/HumanEval43, `pairsSumToZero`: So far I can only compare numbers, and this compares values: -head ∈ x_2
- HumanEval/HumanEval57, `monotonic`: 'List.instDecidablePairwise' decides something with a function that calls itself. I have to call that, and it has no machine code yet. Compile it first, with compile_def.
- HumanEval/HumanEval68, `pluck`: So far I can only compare numbers, and this compares values: (x_1 % 2 == 1, x_1) ≤ (head % 2 == 1, head)
- compile/array_test2, `main`: So far I can only compare numbers, and this compares values: pure ((fun a => decide (a > 4)) x_1[x_4]) = true
- compile/bytearray_order, `checkBoth`: So far I can only compare numbers, and this compares values: x_1 = x_2
- compile/bytearray_order, `viaRuntime`: So far I can only compare numbers, and this compares values: a = b
- compile/bytearray_order, `check`: So far I can only compare numbers, and this compares values: x_1 = x_2
- compile/closure_bug1, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug2, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug3, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug4, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug5, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug6, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug7, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/closure_bug8, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile/slice_order, `checkBoth`: So far I can only compare numbers, and this compares values: x_1 < x_2
- compile/slice_order, `viaRuntime`: So far I can only compare numbers, and this compares values: s < t
- compile/slice_order, `check`: So far I can only compare numbers, and this compares values: x_1 < x_2
- compile_bench/binarytrees.st, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile_bench/nat_lit, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile_bench/nat_repr, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile_bench/rbmap_checkpoint, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F
- compile_bench/rbmap_checkpoint2, `main`: So far I can only compare numbers, and this compares values: (have lastWasDigit := false; do let __s ← forIn v✝ (none, lastWasDigit) fun c __s => have lastWasDigit := __s.snd; if c = '_' then if (!lastWasDigit) = true then pure (F

## Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library

- HumanEval/HumanEval123, `oddCollatz₂.collectOddCollatz`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval123, `oddCollatz₂`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval39, `primeFib.go`: I can't turn this into x86-64 code yet: Classical.choice ⋯ I can't look into this function.
- compile/arity_bug1, `Countdown.forM`: [partial] I can't look into 'Countdown.forM'.
- compile/arity_bug1, `main`: [partial] I can't look into 'Countdown.forM'.
- compile/extractClosedMutualBlock, `even`: [partial] I can't look into 'even'.
- compile/extractClosedMutualBlock, `odd`: [partial] I can't look into 'odd'.
- compile/lazylist, `LazyList.filter`: [partial] I can't look into 'LazyList.filter'.
- compile/lazylist, `LazyList.iterate`: [partial] I can't look into 'LazyList.iterate'.
- compile/lazylist, `iota`: [partial] I can't look into 'LazyList.iterate'.
- compile/lazylist, `LazyList.iterate₂`: [partial] I can't look into 'LazyList.iterate₂'.
- compile/lazylist, `LazyList.interleave`: [partial] I can't look into 'LazyList.interleave'.
- compile/lazylist, `LazyList.approx`: [partial] I can't look into 'LazyList.approx'.
- compile/lazylist, `LazyList.head`: [partial] I can't look into 'LazyList.head'.
- compile/lazylist, `LazyList.append`: [partial] I can't look into 'LazyList.append'.
- compile/lazylist, `LazyList.join`: [partial] I can't look into 'LazyList.join'.
- compile/lazylist, `LazyList.bind`: [partial] I can't look into 'LazyList.map'.
- compile/lazylist, `LazyList.map`: [partial] I can't look into 'LazyList.map'.
- compile/lazylist, `LazyList.isEmpty`: [partial] I can't look into 'LazyList.isEmpty'.
- compile/nat_shiftl, `testBig`: [partial] I can't look into '_private.Init.Data.Format.Basic.0.Std.Format.be'.
- compile/nat_shiftl, `test`: [partial] I can't look into '_private.Init.Data.Format.Basic.0.Std.Format.be'.
- compile/nat_shiftr, `test`: [partial] I can't look into '_private.Init.Data.Format.Basic.0.Std.Format.be'.
- compile/partial, `contains`: [partial] I can't look into 'contains'. If it's marked partial, nobody has proved that it ends, and the claim says that the code always comes back.
- compile/phashmap3, `checkState`: [partial] I can't look into 'Lean.PersistentHashMap.collectStats'.
- compile/reusebug, `Expr.addAux`: [partial] I can't look into 'Expr.addAux'.
- compile/reusebug, `Expr.add`: [partial] I can't look into 'Expr.addAux'.
- compile/reusebug, `main`: [partial] I can't look into 'Expr.addAux'.
- compile/string_fromUTF8Lossy, `reference`: [partial] I can't look into '_private.Init.While.0.repeatM.impl'.
- compile/t2, `Expr.mul`: [partial] I can't look into 'Expr.mul'.
- compile/t2, `Expr.add`: [partial] I can't look into 'Expr.add'.
- compile/t2, `Expr.d`: [partial] I can't look into 'Expr.add'.
- compile/t2, `Expr.deriv`: [partial] I can't look into 'Expr.add'.
- compile/t2, `Expr.pown`: [partial] I can't look into 'Expr.pown'.
- compile/t2, `Expr.pow`: [partial] I can't look into 'Expr.pown'.
- compile/t2, `main`: [partial] I can't look into 'Expr.pown'.
- compile/t4, `Expr.pown`: [partial] I can't look into 'Expr.pown'.
- compile/t4, `Expr.pow`: [partial] I can't look into 'Expr.pown'.
- compile/t4, `Expr.d`: [partial] I can't look into 'Expr.addAux'.
- compile/t4, `Expr.deriv`: [partial] I can't look into 'Expr.addAux'.
- compile/t4, `Expr.mulAux`: [partial] I can't look into 'Expr.mulAux'.
- compile/t4, `Expr.mul`: [partial] I can't look into 'Expr.mulAux'.
- compile/t4, `Expr.addAux`: [partial] I can't look into 'Expr.addAux'.
- compile/t4, `Expr.add`: [partial] I can't look into 'Expr.addAux'.
- compile/t4, `main`: [partial] I can't look into 'Expr.addAux'.
- compile/trie, `T.insert`: [partial] I can't look into '_private.Lean.Data.Trie.0.Lean.Data.Trie.upsert.loop'.
- compile/trie, `T.check`: [partial] I can't look into '_private.Lean.Data.Trie.0.Lean.Data.Trie.find?.loop'.
- compile/trie, `main`: [partial] I can't look into '_private.Lean.Data.Trie.0.Lean.Data.Trie.find?.loop'.
- compile/typeFormerPolymorphism, `main`: [partial] I can't look into '_private.Init.Data.Format.Basic.0.Std.Format.be'.
- compile/uint_fold, `g`: [partial] I can't look into 'g'. If it's marked partial, nobody has proved that it ends, and the claim says that the code always comes back.
- compile/uint_fold, `main`: [partial] I can't look into 'g'.
- compile_bench/binarytrees.st, `sumT`: [partial] I can't look into 'sumT'. If it's marked partial, nobody has proved that it ends, and the claim says that the code always comes back.
- compile_bench/binarytrees.st, `make'`: [partial] I can't look into 'make''.
- compile_bench/binarytrees.st, `make`: [partial] I can't look into 'make''.
- compile_bench/qsort, `checkSortedAux`: [partial] I can't look into 'checkSortedAux'.
- compile_bench/qsort, `qsortAux`: [partial] I can't look into 'qsortAux'.
- compile_bench/qsort, `qsort`: [partial] I can't look into 'qsortAux'.

## The compiler's own proof doesn't check

- HumanEval/HumanEval110, `VectorPair.exchanges`: (kernel) application type mismatch ⟨val✝¹, ⋯⟩ argument has type ↑head.snd < x.2.1 but function has type val✝¹ < x.2.1 → Fin x.2.1
- HumanEval/HumanEval155, `Tally.log`: (kernel) application type mismatch LeanLean.Fine.number_free (id (LeanLean.Fine.perm List.perm_middle (id h✝¹))) argument has type LeanLean.Fine LeanLean.leanCounts desk (P.bytes 64).out (LeanLean.Holder.value d_word (LeanLean.mad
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
- compile/phashmap, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/slice_order, `viaPackage`: The proof for 'corpusAt.viaPackage.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaPackage.m
- compile/slice_order, `viaInstances`: The proof for 'corpusAt.viaInstances.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaInstanc
- compile/string_fromUTF8Lossy, `main`: I counted this another way before: _root_.said.making_mapOver.room x✝² (x✝¹ + 1) (x✝.push (UInt8.ofNat (LeanLean.itemIn ⋯ x✝² x✝¹))) and _root_.said.making_mapOver.room x✝² (x✝¹ + 1) (x✝.push (LeanLean.lowOf (LeanLean.itemIn ⋯ x✝²
- compile/thunk, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/vector_mark_linear, `fill`: (kernel) application type mismatch @Eq.rec Nat x.2.2.1 (fun n is => (LeanLean.putAt toArray n x.2.2.1).size = x.1) (Eq.refl toArray.size ▸ (LeanLean.askFor_eq (x.2.2.1 < toArray.size) (x.2.2.1.decLt toArray.size) (fun h => toArray
- compile/vector_mark_linear, `main`: (kernel) application type mismatch @Eq.rec Nat x.2.2.1 (fun n is => (LeanLean.putAt toArray n x.2.2.1).size = x.1) (Eq.refl toArray.size ▸ (LeanLean.askFor_eq (x.2.2.1 < toArray.size) (x.2.2.1.decLt toArray.size) (fun h => toArray
- compile/vector_modify, `modifyRows`: (kernel) application type mismatch Vector.mk (LeanLean.pushTimes (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1) x.1 #[]) ⋯ argument has type (Array.replicate x.1 (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1)).size = x.1 but function has type (LeanLean.pus
- compile_bench/unionfind, `ExceptT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value f_word (LeanLean.made f.out) :: LeanLean.Holder.value link✝ (LeanLean.mad
- compile_bench/unionfind, `StateT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile_bench/unionfind, `run`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value s_word (LeanLean.ma

## Types that it can't describe yet

- HumanEval/HumanEval17, `parseMusic`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachIn (fun x a => let r := a; match x with | (a_1, b) => have r := ⟨r.val.insert a_1 b, ⋯⟩; pure (ForInStep.yield r)) v✝⁹ v✝
- HumanEval/HumanEval4, `Std.Iter.sum`: no one type
- HumanEval/HumanEval72, `decidableBallLTImpl`: no one type
- HumanEval/HumanEval74, `Std.Iter.sum`: no one type
- compile/apply_m_overapp, `mk`: So far I can't look at something when the type of the rest depends on it: n
- compile/bytearray_order, `checkAll`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachItem (fun x a => do check x_2[x_3] x pure (ForInStep.yield PUnit.unit)) x_1 v✝ v✝¹ x_5
- compile/expr, `main`: So far I can't look into a value of type 'Lean.Name', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
- compile/large_closure_bug, `canonicalFieldRepresentation`: So far I can't do this with a value of this type: List Type
- compile/large_closure_bug, `FieldRepresentation.set`: no one type
- compile/large_closure_bug, `NonDetT.extract`: So far I can't do this with a value of this type: VeilM UInt64 UInt64
- compile/large_closure_bug, `initExec`: no one type
- compile/nat_extended_gcd, `main`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachItem (fun x a => do forIn (values x_1.length) PUnit.unit fun y __s => have a := x * x_2[x_3]; have b := y * x_2[x_3]; have r := a.
- compile/reduceArity_overapp, `curry`: So far I can't do this with a value of this type: List Type
- compile/static_scalar_fields, `main`: So far I can't look into a value of type 'Lean.Name', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
- compile/typeFormerPolymorphism, `foo`: no one type
- compile/vector_mark_linear, `double`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.Compile.turns n (fun i a => (have ys := a; have ys := ys.set! i (2 * xs[i]!); pure (ForInStep.yield ys)).run) v✝¹ v✝
- compile/vector_mark_linear, `grow`: So far I can't look at something when the type of the rest depends on it: n
- compile_bench/sigmaIterator, `Std.Iter.sigma`: no one type
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.Monadic.modifyStep`: no one type
- compile_bench/sigmaIterator, `f`: no one type

## Seeing that a function ends, when it isn't one plain number that gets smaller

- HumanEval/HumanEval1, `maxBalance`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- HumanEval/HumanEval1, `minBalance`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- HumanEval/HumanEval11, `stringXor`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- HumanEval/HumanEval130, `tri`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- HumanEval/HumanEval25, `factorizeAssumingFactorsGE`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorizeAssumingFactorsGE.maki
- HumanEval/HumanEval25, `factorize`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorize.making_factorizeAssum
- HumanEval/HumanEval47, `median`: I can't see that this gets smaller: v✝.size lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : Std.Slice (Std.Slice.Internal.SubarrayData Int) median.making_mergeSort.room : (x_1_1 : Std.Slice (Std.Slice.Internal.Suba
- HumanEval/HumanEval59, `dividePower`: I can't turn this into x86-64 code yet: dividePower ⟨n.val / d, ⋯⟩ d hd I can't see that this gets smaller here: n.val
- HumanEval/HumanEval70, `strangeSortArray`: I can't see that this gets smaller: v✝.size lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : Std.Slice (Std.Slice.Internal.SubarrayData Int) strangeSortArray.making_mergeSort.room : (x_1_1 : Std.Slice (Std.Slice.Int
- HumanEval/HumanEval76, `isSimplePower`: I can't turn this into x86-64 code yet: isSimplePowerHelper (x / n) n ⋯ hn I can't see that this gets smaller here: x
- compile_bench/iterators, `primes`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- compile_bench/iterators, `main`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- compile_bench/rbmap_library, `mkMapAux`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.
- compile_bench/rbmap_library, `mkMap`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.
- compile_bench/rbmap_library, `main`: 'Lean.RBNode.ins' calls itself with a smaller Lean.RBNode α β So far I need a number that gets smaller. You can say which one with termination_by.

## Something else

- HumanEval/HumanEval123, `oddCollatz₀.collectOddCollatz`: [function] I can't look into 'oddCollatz₀.collectOddCollatz'.
- HumanEval/HumanEval123, `oddCollatz₀`: [function] I can't look into 'oddCollatz₀.collectOddCollatz'.
- HumanEval/HumanEval39, `primeFib`: I can't turn this into x86-64 code yet: primeFib.go 0 1 (n - 1) So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ 
- HumanEval/HumanEval72, `decideBallLTImpl`: So far a function that answers with a number can't get another function, unless it's clear from the start which one: Nat → Prop
- compile/extractClosedMutualBlock, `main`: I can't turn this into x86-64 code yet: Foo.casesOn (odd ()) (fun a => (fun a => true) a) ((fun _ => false) ()) So far I can't choose between two ways to go on here.
- compile/overflow1, `OverflowIte`: I can't turn this into x86-64 code yet: Nat.zero So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>.
- compile/overflow1, `main`: I can't turn this into x86-64 code yet: Nat.zero So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>.
- compile/overflow2, `OverflowFold`: I can't turn this into x86-64 code yet: Nat.zero So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>.
- compile/overflow2, `main`: I can't turn this into x86-64 code yet: Nat.zero So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>.
- compile/reduceArity_overapp, `main`: [function] I can't look into 'Int'.
- compile/static_scalar_fields, `instBEqScalars.beq`: So far I can only load numbers of one or eight bytes from a value, and this one has type UInt32
- compile/thunk, `compute`: So far I can't make this in one go: { fn := fun x => have xs := List.replicate 100000 v; List.foldl Nat.add 0 xs }
- compile_bench/unionfind, `ExceptT'.lift`: I lost this value: x

## Answers that Lean makes up when there's none: `xs[i]!`, `toNat!`, `head!`

- compile/bytearray_bug, `main`: This makes up an answer if there's nothing at that place: (have e := ByteArray.empty; e.push (UInt8.ofNat 10)).data[0]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or
- compile/bytearray_order, `viaReference`: This makes up an answer if there's nothing at that place: x_1.data[x_2]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/char_escape, `main`: This makes up an answer if there's nothing at that place: badString.toUTF8[x_2]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/extract_uaf, `main`: This makes up an answer if there's nothing at that place: (fill 64 #[])[63]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/string_push, `mkChars`: This makes up an answer if there's nothing at that place: samples[v✝ / 65536 % samples.size]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/string_push, `main`: This makes up an answer if there's nothing at that place: samples[v✝ / 65536 % samples.size]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/vector_mark_linear, `shareUnmarked`: This makes up an answer if there's nothing at that place: (Vector.mk v✝² ⋯)[0]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile/vector_mark_linear_copy, `bad`: This makes up an answer if there's nothing at that place: (Vector.mk (LeanLean.askFor ⋯ (n < v✝².size) (n.decLt v✝².size) (fun h => v✝².set v✝¹ v✝ h) fun x => v✝²) h)[0]! Show Lean that there is something, and write xs[i]. Or say 
- compile/vector_mark_linear_copy, `main`: This makes up an answer if there's nothing at that place: (Vector.mk (LeanLean.putAt v✝² n v✝) h)[0]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile_bench/qsort, `partition`: This makes up an answer if there's nothing at that place: as[n.toNat]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
- compile_bench/sigmaIterator, `main`: This makes up an answer if there's nothing at that place: args[0]! Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.

## `USize`

- compile/phashmap, `delLess`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap, `check2`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap, `delOdd`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap, `check`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap, `mkMap`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap2, `main`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap3, `main`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/phashmap_alter, `main`: So far I can't make this in one go: { toBitVec := BitVec.ofNat System.Platform.numBits v✝ }
- compile/static_scalar_fields, `instBEqWithUSize.beq`: So far I can't describe a cell with something of this type in it: USize
- compile/uset, `Point.y`: So far I can't describe a cell with something of this type in it: USize
- compile/uset, `Point.right`: So far I can't describe a cell with something of this type in it: USize
- compile/uset, `Point.x`: So far I can't do this with a value of this type: USize
- compile/uset, `main`: So far I can't describe a cell with something of this type in it: USize

## Making a `ByteArray` or a `FloatArray`

- compile/bytearray_order, `randomBytes`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `random`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `capacities`: So far I can't make this in one go: { data := #[] }
- compile/bytearray_order, `pattern`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `fillFloats`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `growFloats`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `fillBytes`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `growBytes`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear, `main`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear_copy, `bad`: So far I can't make this in one go: { data := #[] }
- compile/sarray_mark_linear_copy, `main`: So far I can't make this in one go: { data := #[] }
- compile/slice_order, `describe`: So far I can't make this in one go: { toByteArray := str.toByteArray.extract startInclusive.offset.byteIdx endExclusive.offset.byteIdx, isValidUTF8 := ⋯ }
- compile/slice_order, `viaReference`: So far I can't make this in one go: { toByteArray := str.toByteArray.extract startInclusive.offset.byteIdx endExclusive.offset.byteIdx, isValidUTF8 := ⋯ }
- compile/string_fromUTF8Lossy, `randomInputs`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `words`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `findMismatch`: I can't see that this gets smaller: x_1.size - v✝ lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : ByteArray x_2 : Nat findMismatch.making_skipContinuationBytes.room : (x_1_1 : ByteArray) → (x_2_1 : Nat) → _root_.fi
- compile/string_fromUTF8Lossy, `report`: I can't see that this gets smaller: x_1.size - v✝ lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : ByteArray x_2 : Nat report.making_skipContinuationBytes.room : (x_1_1 : ByteArray) → (x_2_1 : Nat) → _root_.report.m
- compile/string_mark_linear_copy, `bad`: So far I can't make this in one go: { toByteArray := v✝.utf8Encode, isValidUTF8 := ⋯ }
- compile/string_mark_linear_copy, `main`: So far I can't make this in one go: { toByteArray := v✝.utf8Encode, isValidUTF8 := ⋯ }

## A `match` where it can't rule out a case, or a condition that it can't prove

- HumanEval/HumanEval65, `shiftString`: I can't see that this holds: ¬byteIdx✝¹ = { byteIdx := byteIdx✝ }.1 - { byteIdx := byteIdx }.1
- compile/apply_m_overapp, `apply20`: I can't see that this holds: 2 * v✝.1 + 1 < 2 ^ 64
- compile/slice_order, `embed`: I can't see that this holds: ¬byteIdx✝¹ = { byteIdx := byteIdx✝ }.1 - { byteIdx := byteIdx }.1
- compile/trie, `Array.matchPrefix`: I can't see that this holds: ¬byteIdx✝¹ = { byteIdx := byteIdx✝ }.1 - { byteIdx := byteIdx }.1
- compile/vector_modify, `main`: I can't see that this holds: b.out ≤ (P✝.bytes 64).out.left desk + n.out
- compile_bench/unionfind, `find`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqsAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqs`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntryAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntry`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `union`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePackAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePack`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63

## Pieces of strings, and their bytes

- HumanEval/HumanEval27, `flipCase`: So far I can't look at the bytes of a string one by one, only at its letters: str.1
- HumanEval/HumanEval29, `filterByPrefix`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/bytearray_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/slice_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/slice_order, `viaCopy`: So far I can't look at the bytes of a string one by one, only at its letters: s.copy.1
- compile/string_push, `check`: So far I can't look at the bytes of a string one by one, only at its letters: s.1
- compile/trie, `Array.findPrefix`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/trie, `Array.sorted`: So far I can't look at the bytes of a string one by one, only at its letters: v✝¹.1

## Fractions, `Rat`

- HumanEval/HumanEval0, `hasCloseElements`: I can't see that this gets smaller: v✝.size lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : Std.Slice (Std.Slice.Internal.SubarrayData Rat) hasCloseElements.making_mergeSort.room : (x_1_1 : Std.Slice (Std.Slice.Int
- HumanEval/HumanEval2, `truncateNumber`: [function] I can't look into 'Rat.sub'.
- HumanEval/HumanEval20, `findClosestElements`: I can't see that this gets smaller: v✝.size lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : Std.Slice (Std.Slice.Internal.SubarrayData Rat) findClosestElements.making_mergeSort.room : (x_1_1 : Std.Slice (Std.Slice.
- HumanEval/HumanEval4, `mean`: [function] I can't look into 'Rat.add'.
- HumanEval/HumanEval4, `meanAbsoluteDeviation`: [function] I can't look into 'Rat.add'.
- HumanEval/HumanEval45, `triangleArea`: [function] I can't look into 'Rat.mul'.

## `TreeMap` and `TreeSet`

- HumanEval/HumanEval123, `oddCollatz₁.collectOddCollatz`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts n✝ : { n // Acc CollatzRel n } acc : Std.TreeSet Nat compare oddCollatz₁.collectOddCollatz.room : (n : { n // Acc Coll
- HumanEval/HumanEval123, `oddCollatz₁`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : { n // Acc CollatzRel n } x_2 : Std.TreeSet Nat compare oddCollatz₁.making_collectOddCollatz.room : (x_1_1 : { n
- HumanEval/HumanEval26, `counter`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval26, `removeDuplicates`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval40, `triplesSumToZero'`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval40, `triplesSumToZero`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval58, `common`: 'Std.DTreeMap.Internal.Impl.contains' calls itself with a smaller Std.DTreeMap.Internal.Impl α β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval69, `frequencies`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.
- HumanEval/HumanEval69, `search`: 'Std.DTreeMap.Internal.Impl.Const.alter' calls itself with a smaller Std.DTreeMap.Internal.Impl α fun x => β So far I need a number that gets smaller. You can say which one with termination_by.

## A number that may not fit in a register, from another function

- HumanEval/HumanEval24, `largestDivisor.go`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- HumanEval/HumanEval24, `largestDivisor`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- compile/apply_m_overapp, `main`: I can't see that this fits in a register: mk 20 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20
- compile/trailingZeros, `check`: I can't see that this fits in a register: (BitVec.toNat u✝).trailingZeros
- compile/trailingZeros, `main`: I can't see that this fits in a register: (BitVec.toNat u✝).trailingZeros

## Functions that call each other

- compile/bytearray_order, `allUpTo`: These functions call each other, and so far I can only do that for one that calls itself: 'allUpTo' and '@List.mapTR.loop'
- compile/bytearray_order, `exhaustive`: These functions call each other, and so far I can only do that for one that calls itself: 'exhaustive', 'allUpTo', and '@List.mapTR.loop'
- compile/bytearray_order, `main`: These functions call each other, and so far I can only do that for one that calls itself: 'said', 'allUpTo', and '@List.mapTR.loop'
- compile/slice_order, `allUpTo`: These functions call each other, and so far I can only do that for one that calls itself: 'allUpTo' and '@List.mapTR.loop'
- compile/slice_order, `exhaustive`: These functions call each other, and so far I can only do that for one that calls itself: 'exhaustive', 'allUpTo', and '@List.mapTR.loop'
- compile/slice_order, `main`: These functions call each other, and so far I can only do that for one that calls itself: 'said', 'allUpTo', and '@List.mapTR.loop'
- compile_bench/qsort, `mkRandomArray`: These functions call each other, and so far I can only do that for one that calls itself: 'mkRandomArray' and 'mkRandomArray'
- compile_bench/qsort, `main`: These functions call each other, and so far I can only do that for one that calls itself: 'said', '@Nat.forM.loop✝', '@Nat.forM.loop✝', 'mkRandomArray', and 'mkRandomArray'

## Numbers with a decimal point, `Float`

- HumanEval/HumanEval22, `Any.int?`: So far I can't describe a cell with something of this type in it: Float
- HumanEval/HumanEval22, `filterIntegers`: So far I can't describe a cell with something of this type in it: Float
- compile/float, `checkModel`: So far I can't do this with a value of this type: Float
- compile/float, `tst4`: So far I can't make this in one go: { toModel := head.toModel.abs }
- compile/float, `fMap`: So far I can't do this with a value of this type: LeanLean.Held Float
- compile/float, `tst3`: So far I can't do this with a value of this type: Float
- compile/float, `Foo.z`: So far I can't do this with a value of this type: Float
- compile/float, `Foo.y`: So far I can't do this with a value of this type: Float
- compile/float, `mkFoo`: So far I can't describe a cell with something of this type in it: Float
- compile/float, `tst2`: So far I can't describe a cell with something of this type in it: Float
- compile/float, `tst1`: So far I can't make this in one go: { toModel := Float.Model.ofBits 4607182418800017408 }
- compile/float, `main`: So far I can't make this in one go: { toModel := Float.Model.ofBits 4607182418800017408 }
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScore?`: So far I can't make this in one go: { toModel := Float.Model.ofBits 4607182418800017408 }
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScoreWithThreshold?`: So far I can't do this with a value of this type: Float
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatch`: So far I can't do this with a value of this type: Float
- compile_bench/workspaceSymbolsNewRanges, `bench`: So far I can't make this in one go: { toModel := Float.Model.ofBits 4607182418800017408 }
- compile_bench/workspaceSymbolsNewRanges, `main`: So far I can't make this in one go: { toModel := Float.Model.ofBits 4607182418800017408 }

## Too much to remember at once for the registers

- compile/t2, `Expr.nestAux`: 'Expr.nestAux.making' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, a
- compile/t2, `Expr.nest`: 'Expr.nest.making_nestAux' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its o
- compile/t4, `Expr.nestAux`: 'Expr.nestAux.making' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its own, a
- compile/t4, `Expr.nest`: 'Expr.nest.making_nestAux' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too. Put a part of it in a function of its o

## Calling a function that works for any type and calls itself, like `List.replicate`

- HumanEval/HumanEval123, `tryDecideTermination`: So far I can only compile functions for one fixed type, and 'P' can be any type.
- HumanEval/HumanEval123, `extractProof`: So far I can only compile functions for one fixed type, and 'P' can be any type.

## Hash maps and hash sets, which need `USize` and a hash

- compile/hashmap_mark_linear, `shrink`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
- compile/hashmap_mark_linear, `build`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
- compile/hashmap_mark_linear, `main`: [function] I can't look into 'Std.DHashMap.Internal.mkIdx'.
