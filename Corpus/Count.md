# What compiles today

`python3 -I scripts/corpus/corpus.py page Corpus/count.jsonl` makes this page. [README.md](README.md) says what the numbers mean.

**70 of 181 programs compile whole, and 293 of their 527 functions. 1784 of 1784 calls give the same answer as Lean's own code.**

## What stops the rest

| Programs | Nothing else stops them | Functions | What's missing |
| --- | --- | --- | --- |
| 31 | 14 | 60 | Something else |
| 23 | 6 | 38 | The compiler's own proof doesn't check |
| 23 | 11 | 44 | Compiling takes too long, or too much memory |
| 16 | 5 | 23 | Types that it can't describe yet |
| 14 | 8 | 23 | Pieces of strings, and their bytes |
| 11 | 8 | 14 | Comparing two values with `=` or `==` on the way, or asking `x ∈ xs` |
| 10 | 5 | 30 | A `match` where it can't rule out a case, or a condition that it can't prove |
| 8 | 4 | 9 | Ranges like `1...=n`, and iterators like `xs.iter` |
| 6 | 3 | 9 | Seeing that a function ends, when it isn't one plain number that gets smaller |
| 5 | 2 | 7 | A number that may not fit in a register, from another function |
| 5 | 3 | 15 | Making a `ByteArray` or a `FloatArray` |
| 4 | 1 | 5 | Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!` |
| 4 | 3 | 9 | `TreeMap` and `TreeSet` |
| 2 | 1 | 3 | Calling a function that works for any type and calls itself, like `List.replicate` |
| 2 | 0 | 3 | Functions that call each other, in a way that the compiler can't do yet |
| 1 | 0 | 5 | Numbers with a decimal point, `Float` |
| 1 | 1 | 1 | Fractions, `Rat` |
| 1 | 1 | 1 | Hash maps and hash sets, which need `USize` and a hash |
| 1 | 0 | 2 | Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library |

## Where they're from

| Folder | Programs that compile whole | Functions that compile |
| --- | --- | --- |
| `HumanEval` | 50 of 93 | 117 of 186 |
| `compile` | 18 of 75 | 100 of 222 |
| `compile_bench` | 2 of 13 | 76 of 119 |

## What compiles whole

- HumanEval/HumanEval100
- HumanEval/HumanEval101
- HumanEval/HumanEval102
- HumanEval/HumanEval106
- HumanEval/HumanEval109
- HumanEval/HumanEval11
- HumanEval/HumanEval110
- HumanEval/HumanEval114
- HumanEval/HumanEval119
- HumanEval/HumanEval12
- HumanEval/HumanEval122
- HumanEval/HumanEval126
- HumanEval/HumanEval127
- HumanEval/HumanEval128
- HumanEval/HumanEval133
- HumanEval/HumanEval139
- HumanEval/HumanEval15
- HumanEval/HumanEval150
- HumanEval/HumanEval155
- HumanEval/HumanEval156
- HumanEval/HumanEval16
- HumanEval/HumanEval161
- HumanEval/HumanEval22
- HumanEval/HumanEval23
- HumanEval/HumanEval27
- HumanEval/HumanEval28
- HumanEval/HumanEval29
- HumanEval/HumanEval3
- HumanEval/HumanEval30
- HumanEval/HumanEval31
- HumanEval/HumanEval35
- HumanEval/HumanEval36
- HumanEval/HumanEval39
- HumanEval/HumanEval41
- HumanEval/HumanEval42
- HumanEval/HumanEval44
- HumanEval/HumanEval46
- HumanEval/HumanEval49
- HumanEval/HumanEval50
- HumanEval/HumanEval52
- HumanEval/HumanEval56
- HumanEval/HumanEval6
- HumanEval/HumanEval60
- HumanEval/HumanEval61
- HumanEval/HumanEval63
- HumanEval/HumanEval66
- HumanEval/HumanEval76
- HumanEval/HumanEval8
- HumanEval/HumanEval84
- HumanEval/HumanEval89
- compile/534
- compile/array
- compile/arrayMk
- compile/array_mark_linear
- compile/array_mark_linear_copy
- compile/array_test2
- compile/bigctor
- compile/escape
- compile/extract_uaf
- compile/link_lake
- compile/module
- compile/partial
- compile/strictAndOr
- compile/string_mark_linear_copy
- compile/t1
- compile/tuple
- compile/uint_fold
- compile/unreachable
- compile_bench/nat_lit
- compile_bench/nat_repr

## What compiles, and no answer got compared

20 functions, `main` counted too. The claims say what they do. But nobody has seen them run.

- HumanEval/HumanEval110, `VectorPair.exchanges`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval110, `VectorPair.exchange`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval12, `argmax`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval12, `List.argmax`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- HumanEval/HumanEval12, `List.argmax?`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/apply_m_overapp, `apply20`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `fMap`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `Foo.z`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/float, `Foo.y`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/t2, `Expr.nestAux`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/t2, `Expr.nest`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/t4, `Expr.nestAux`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile/t4, `Expr.nest`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/iterators, `run'`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_checkpoint, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_checkpoint2, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/rbmap_fbip, `fold`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/unionfind, `StateT'.updt`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.
- compile_bench/unionfind, `updt`: The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types.

## Something else

- HumanEval/HumanEval115, `maxFill`: I lost this value: x✝³
- HumanEval/HumanEval72, `decideBallLTImpl`: So far a function that answers with a number can't get another function, unless it's clear from the start which one: Nat → Prop
- compile/arity_bug1, `Countdown.forM`: So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler: (Countdown.zero.forM.run () x✝⁹⁶ >>= fun __x => match __x with | (a, s) => ((fun {α} => MyStateT.pure) ∘ fun x => x.fst) a s) x✝⁹⁵ x
- compile/arity_bug1, `main`: So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler: (Countdown.zero.forM.run () x✝⁹⁶ x✝⁹⁵ x✝⁹⁴ x✝⁹³ x✝⁹² x✝⁹¹ x✝⁹⁰ x✝⁸⁹ x✝⁸⁸ x✝⁸⁷ x✝⁸⁶ x✝⁸⁵ x✝⁸⁴ x✝⁸³ x✝⁸² x✝⁸¹ x✝⁸⁰ x✝⁷⁹ x✝⁷⁸ x✝⁷⁷ x✝⁷⁶
- compile/bytearray_order, `checkBoth`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `viaArray`: So far I can't take this apart, only go through it by number: x✝¹
- compile/bytearray_order, `viaReference`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `check`: So far I can't take this apart, only go through it by number: x✝²
- compile/bytearray_order, `checkAll`: So far I can't take this apart, only go through it by number: x✝²
- compile/closure_bug6, `f`: So far a new function has to get by with 1024 boxes of the stack for itself, no matter what it gets, and this one needs more: fun x => toString [c.snd.fst, c.snd.snd.fst, c.snd.snd.snd.fst, c.snd.snd.snd.snd.fst, c.snd.snd.snd.snd
- compile/closure_bug7, `f`: So far a new function has to get by with 1024 boxes of the stack for itself, no matter what it gets, and this one needs more: fun x => toString [c.snd.fst, c.snd.snd.fst, c.snd.snd.snd.fst, c.snd.snd.snd.snd.fst, c.snd.snd.snd.snd
- compile/closure_bug8, `f`: So far a new function has to get by with 1024 boxes of the stack for itself, no matter what it gets, and this one needs more: fun x => toString [c.snd.fst, c.snd.snd.fst, c.snd.snd.snd.fst, c.snd.snd.snd.snd.fst, c.snd.snd.snd.snd
- compile/expr, `main`: 'LeanLean.levelData' is C, and nobody has proved what it does. To use it anyway, say so: compile_def said trusting LeanLean.levelData. Then the claim gets a condition that everyone can see.
- compile/extractClosedMutualBlock, `even`: [function] I can't look into 'Foo.mk'.
- compile/extractClosedMutualBlock, `odd`: [function] I can't look into 'Foo.mk'.
- compile/extractClosedMutualBlock, `main`: [function] I can't look into 'Foo.mk'.
- compile/float, `tst4`: I can't turn this into x86-64 code yet: (LeanLean.Along.named { toBitVec := ((({ toBitVec := ({ addr := ({ addr := BitVec.setWidth 64 x_1_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_1_word + 
- compile/float, `tst3`: I can't turn this into x86-64 code yet: LeanLean.Along.named { toBitVec := ((({ toBitVec := ({ addr := ({ addr := BitVec.setWidth 64 x_2_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_2_word + 8
- compile/float_cases_bug, `main`: I counted LeanLean.bigText.room a✝¹ here before, and now it's 64.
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
- compile/lazylist, `main`: [C] I can't look into 'Thunk.mk'.
- compile/phashmap, `delLess`: So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler: (fun h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (f
- compile/phashmap, `check2`: [function] I can't look into 'EStateM.Result.rec'.
- compile/phashmap, `delOdd`: So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler: let i := n; (fun h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (f
- compile/phashmap, `check`: [function] I can't look into 'EStateM.Result.rec'.
- compile/phashmap, `mkMap`: So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler: (fun h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (fun i h => (f
- compile/phashmap2, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/phashmap3, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/phashmap_alter, `main`: [function] I can't look into 'Lean.PersistentHashMap.Node.rec'.
- compile/qsortBadLt, `main`: I didn't expect this question: x✝¹ < 2 ^ 63 The rest needs LeanLean.rowNeed 24 toArray✝.size + 24
- compile/reduceArity_overapp, `main`: [function] I can't look into 'Int'.
- compile/reusebug, `main`: I can't see that it doesn't hold more values at once than its stack is long: max (1 * limit.calls + 3 + 0) (max (2 * LeanLean.deep (Expr.addAux.run (Expr.Val (Int.ofNat 1)) (((Expr.Val (Int.ofNat 2)).Mul (Expr.Var "x")).Add (Expr.
- compile/slice_order, `checkBoth`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `describe`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `viaReference`: So far I can't take this apart, only go through it by number: x✝²
- compile/slice_order, `check`: So far I can't take this apart, only go through it by number: x✝²
- compile/string_fromUTF8Lossy, `findMismatch`: So far I can't take this apart, only go through it by number: x✝¹
- compile/string_fromUTF8Lossy, `report`: So far I can't take this apart, only go through it by number: x✝¹
- compile/thunk, `compute`: So far I can't make this in one go: { fn := fun x => have xs := List.replicate 100000 v; List.foldl Nat.add 0 xs }
- compile/thunk, `test`: So far I can't take this apart, only go through it by number: x✝²
- compile/trigraphs, `main`: This has too many questions on one way.
- compile_bench/binarytrees.st, `sumT`: 'sumT.make'.run' gives back a value in memory, of type Tree So far I can only make values in an ordinary function, and not in one that asks for memory with New.
- compile_bench/qsort, `main`: [function] I can't look into 'EStateM.Result.rec'.
- compile_bench/rbmap, `main`: I can't tell yet which one this is: x_1 in match x_1, x_2 with | 0, m => m | n.succ, m => mkMapAux n (_root_.insert n (decide (n % 10 = 0)) m)
- compile_bench/rbmap_checkpoint, `main`: I can't tell yet which one this is: x_2 in match x_2, x_3, x_4 with | 0, m, r => m :: r | n.succ, m, r => have m := _root_.insert n (decide (n % 10 = 0)) m; have r := if (n % x_1 == 0) = true then m :: r else r; mkMapAux x_1 n m r
- compile_bench/rbmap_checkpoint2, `main`: I can't tell yet which one this is: x_2 in match x_2, x_3, x_4 with | 0, m, r => m :: r | n.succ, m, r => have m := _root_.insert n (decide (n % 10 = 0)) m; have r := if (n % x_1 == 0) = true then m :: r else r; mkMapAux x_1 n m r
- compile_bench/rbmap_fbip, `main`: I can't tell yet which one this is: x_1 in match x_1, x_2 with | 0, m => m | n.succ, m => mkMapAux n (_root_.insert n (decide (n % 10 = 0)) m)
- compile_bench/unionfind, `ExceptT'.lift`: I don't know yet how a function gets or gives back something of type Id UInt64
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore.allowMatch`: I don't know yet how a function gets or gives back something of type Id Bool

## The compiler's own proof doesn't check

- HumanEval/HumanEval1, `separateParenGroups`: (kernel) application type mismatch dite (snd - 1 = 0) argument has type Decidable (x.2.2.2.snd.snd - 1 = 0) but function has type [h : Decidable (snd - 1 = 0)] → (snd - 1 = 0 → Nat) → (¬snd - 1 = 0 → Nat) → Nat
- HumanEval/HumanEval4, `mean`: Application type mismatch: The argument v✝¹.den.instDecidableCoprime x_3.den has type Decidable (v✝¹.den.Coprime x_3.den) but is expected to have type Decidable (v✝ = 1) in the application LeanLean.askFor_eq (v✝ = 1) (v✝¹.den.inst
- HumanEval/HumanEval4, `meanAbsoluteDeviation`: Application type mismatch: The argument v✝¹.den.instDecidableCoprime x_3.den has type Decidable (v✝¹.den.Coprime x_3.den) but is expected to have type Decidable (v✝ = 1) in the application LeanLean.askFor_eq (v✝ = 1) (v✝¹.den.inst
- HumanEval/HumanEval72, `willItFly`: (kernel) application type mismatch decide (LeanLean.itemIn ⋯ x.1 (x.2.1 - 1) = LeanLean.itemIn ⋯ x.1 (x.1.size - 1 - (x.2.1 - 1))) argument has type Decidable (x.1[x.2.1 - 1] = x.1[x.1.size - 1 - (x.2.1 - 1)]) but function has typ
- compile/append, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/arity_bug1, `MyStateT.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile/arity_bug1, `MyStateT.run`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile/bytearray_order, `viaInstances`: I counted this another way before: LeanLean.Lib.room x✝ { get := if x_2 ≤ x_3 then x_3 else x_2 }.get (LeanLean.spend spare.out h✝²¹) and LeanLean.Lib.room x✝ x_3 (spare.out - 256)
- compile/float, `tst5`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/large_closure_bug, `ExtractNonDet.pure'`: Application type mismatch: The argument ExtractNonDet (pure x) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (pure x))
- compile/large_closure_bug, `ExtractNonDet.liftM`: Application type mismatch: The argument ExtractNonDet (liftM x) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (liftM x))
- compile/large_closure_bug, `ExtractNonDet.bind`: Application type mismatch: The argument ExtractNonDet (x >>= f) has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (ExtractNonDet (x >>= f))
- compile/large_closure_bug, `NonDetT.bind`: Application type mismatch: The argument NonDetT Id UInt64 has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (NonDetT Id UInt64)
- compile/large_closure_bug, `State.Label.toDomain`: Application type mismatch: The argument List Type has type Type 1 of sort `Type 2` but is expected to have type Type of sort `Type 1` in the application @LeanLean.Passed (List Type)
- compile/map_big, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/overflow1, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/overflow2, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/overflow3, `main`: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
- compile/phashmap, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/slice_order, `viaPackage`: The proof for 'corpusAt.viaPackage.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaPackage.m
- compile/slice_order, `viaInstances`: The proof for 'corpusAt.viaInstances.making_viaInstances' doesn't check, so there's no code for it. That's a mistake in the compiler. (kernel) application type mismatch LeanLean.leanCounts.cell.«0111111» desk ⟨(corpusAt.viaInstanc
- compile/string_fromUTF8Lossy, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/string_push, `mkChars`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/string_push, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/thunk, `main`: maximum recursion depth has been reached use `set_option maxRecDepth <num>` to increase limit use `set_option diagnostics true` to get diagnostic information
- compile/uset, `main`: failed to synthesize LeanLean.Passed Point Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
- compile/vector_modify, `modifyRows`: (kernel) application type mismatch Vector.mk (LeanLean.pushTimes (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1) x.1 #[]) ⋯ argument has type (Array.replicate x.1 (x.2.2.1 - (x.2.2.2.2.1 - 1) - 1)).size = x.1 but function has type (LeanLean.pus
- compile_bench/iterators, `main`: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
- compile_bench/rbmap_library, `mkMapAux`: (kernel) application type mismatch ⟨Lean.RBNode.ins compare val✝ (x.1 - 1) true, ⋯⟩ argument has type (fun z is => Lean.RBNode.WellFormed compare z) (match Lean.RBNode.leaf with | Lean.RBNode.node color l k v r => Lean.RBNode.node
- compile_bench/rbmap_library, `mkMap`: (kernel) application type mismatch ⟨Lean.RBNode.ins compare val✝ (x.1 - 1) true, ⋯⟩ argument has type (fun z is => Lean.RBNode.WellFormed compare z) (match Lean.RBNode.leaf with | Lean.RBNode.node color l k v r => Lean.RBNode.node
- compile_bench/unionfind, `ExceptT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value f_word (LeanLean.made f.out) :: LeanLean.Holder.value link✝ (LeanLean.mad
- compile_bench/unionfind, `StateT'.bind`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value a✝ (LeanLean.made {
- compile_bench/unionfind, `run`: (kernel) application type mismatch LeanLean.Erased.into h✝ argument has type LeanLean.Fine LeanLean.leanCounts desk (P✝.bytes 64).out (LeanLean.Holder.value x_word (LeanLean.made x.out) :: LeanLean.Holder.value s_word (LeanLean.ma
- compile_bench/workspaceSymbolsNewRanges, `containsInOrderLower.go`: (kernel) application type mismatch r✝⁵.property argument has type { x // x = LeanLean.letterCode (Erased.mk a.out).out (BitVec.toNat u✝³) } but function has type ∀ (self : { x // x = LeanLean.letterCode z (BitVec.toNat u✝³) }), (f
- compile_bench/workspaceSymbolsNewRanges, `containsInOrderLower`: (kernel) application type mismatch r✝⁵.property argument has type { x // x = LeanLean.letterCode (Erased.mk x_1.out).out (BitVec.toNat u✝³) } but function has type ∀ (self : { x // x = LeanLean.letterCode z (BitVec.toNat u✝³) }), 
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScore?`: (kernel) application type mismatch r✝⁵.property argument has type { x // x = LeanLean.letterCode (Erased.mk x_1.out).out (BitVec.toNat u✝³) } but function has type ∀ (self : { x // x = LeanLean.letterCode z (BitVec.toNat u✝³) }), 
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchScoreWithThreshold?`: (kernel) application type mismatch r✝⁵.property argument has type { x // x = LeanLean.letterCode (Erased.mk x_1.out).out (BitVec.toNat u✝³) } but function has type ∀ (self : { x // x = LeanLean.letterCode z (BitVec.toNat u✝³) }), 
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatch`: (kernel) application type mismatch r✝⁵.property argument has type { x // x = LeanLean.letterCode (Erased.mk x_1.out).out (BitVec.toNat u✝³) } but function has type ∀ (self : { x // x = LeanLean.letterCode z (BitVec.toNat u✝³) }), 

## Compiling takes too long, or too much memory

- compile/array_test, `main`: too slow
- compile/bitvec_zero_counts, `check`: too slow
- compile/bitvec_zero_counts, `main`: too slow
- compile/bytearray_order, `boundaries`: too slow
- compile/bytearray_order, `instBEqResults.beq`: too slow
- compile/bytearray_order, `report`: too slow
- compile/bytearray_order, `main`: too slow
- compile/bytearray_order, `exhaustive`: too much memory
- compile/closure_bug1, `f`: too slow
- compile/closure_bug1, `main`: too slow
- compile/closure_bug2, `f`: too slow
- compile/closure_bug2, `main`: too slow
- compile/closure_bug3, `f`: too slow
- compile/closure_bug3, `main`: too slow
- compile/closure_bug4, `f`: too slow
- compile/closure_bug4, `main`: too slow
- compile/closure_bug5, `f`: too slow
- compile/closure_bug5, `main`: too slow
- compile/closure_bug6, `main`: too slow
- compile/closure_bug7, `main`: too slow
- compile/closure_bug8, `main`: too slow
- compile/nat_extended_gcd, `main`: too slow
- compile/nat_shiftl, `main`: too much memory
- compile/nat_shiftr, `main`: too much memory
- compile/slice_order, `boundaries`: too slow
- compile/slice_order, `report`: too slow
- compile/slice_order, `main`: too slow
- compile/static_scalar_fields, `main`: too slow
- compile/str, `main`: too slow
- compile/string_mark_linear, `setUnicode`: too slow
- compile/string_mark_linear, `main`: too slow
- compile/vector_mark_linear_copy, `main`: too slow
- compile_bench/iterators, `longChainOfCombinators`: too slow
- compile_bench/iterators, `isolatedSteppedRange`: too much memory
- compile_bench/rbmap_library, `main`: too slow
- compile_bench/unionfind, `mk`: too slow
- compile_bench/unionfind, `mkNodes`: too slow
- compile_bench/unionfind, `test`: too slow
- compile_bench/unionfind, `main`: too slow
- compile_bench/workspaceSymbolsNewRanges, `iterateLookaround`: too slow
- compile_bench/workspaceSymbolsNewRanges, `stringInfo`: too slow
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore`: too slow
- compile_bench/workspaceSymbolsNewRanges, `bench`: too slow
- compile_bench/workspaceSymbolsNewRanges, `main`: too slow

## Types that it can't describe yet

- HumanEval/HumanEval1, `parens`: How much of the stack this needs depends on something that the function only finds out on the way: 1 * v✝.length + 3
- HumanEval/HumanEval14, `allPrefixes`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.overWalk (fun x c => pure (ForInStep.yield (c.push (string.sliceTo x.val)))) v✝ v✝⁴
- HumanEval/HumanEval17, `parseMusic`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachIn (fun x a => let r := a; match x with | (a_1, b) => have r := ⟨r.val.insert a_1 b, ⋯⟩; pure (ForInStep.yield r)) v✝¹¹ v✝
- HumanEval/HumanEval4, `Std.Iter.sum`: no one type
- HumanEval/HumanEval40, `triplesSumToZero`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.countOver (fun x => x_2 + 1) (fun x => x_1.size) (fun i h a => (have __r := a; if -(x_1[x_2] + x_1[i]) ∈ { inner := { inner := { inner
- HumanEval/HumanEval48, `isPalindrome`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.overWalk (fun x x_1 => do let __do_lift ← pure (x.fst == x.snd) if __do_lift = true then pure (ForInStep.yield true) else pure (ForInS
- HumanEval/HumanEval72, `decidableBallLTImpl`: no one type
- HumanEval/HumanEval74, `Std.Iter.sum`: no one type
- HumanEval/HumanEval80, `isHappy`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.countOver (fun x => 0) (fun x => v✝³⁴.size - 2) (fun i h a => (if (LeanLean.pushAll x_1.toList #[])[i] = (LeanLean.pushAll x_1.toList 
- compile/apply_m_overapp, `mk`: So far I can't look at something when the type of the rest depends on it: n
- compile/large_closure_bug, `canonicalFieldRepresentation`: So far I can't do this with a value of this type: List Type
- compile/large_closure_bug, `FieldRepresentation.set`: no one type
- compile/large_closure_bug, `NonDetT.extract`: So far I can't do this with a value of this type: VeilM UInt64 UInt64
- compile/large_closure_bug, `initExec`: no one type
- compile/reduceArity_overapp, `curry`: So far I can't do this with a value of this type: List Type
- compile/typeFormerPolymorphism, `foo`: no one type
- compile/vector_mark_linear, `double`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.Compile.turns n (fun i a => (have ys := a; have ys := ys.set! i (2 * (Vector.mk toArray size_toArray)[i]!); pure (ForInStep.yield ys))
- compile/vector_mark_linear, `grow`: So far I can't look at something when the type of the rest depends on it: n
- compile/vector_mark_linear, `main`: So far I can't look at something when the type of the rest depends on it: x_1
- compile_bench/qsort, `checkSortedAux`: So far I can't count how much room this needs, because that depends on how long something can be: a.size < 2 ^ 61
- compile_bench/sigmaIterator, `Std.Iter.sigma`: no one type
- compile_bench/sigmaIterator, `Std.Iterators.Types.SigmaIterator.Monadic.modifyStep`: no one type
- compile_bench/sigmaIterator, `f`: no one type

## Pieces of strings, and their bytes

- HumanEval/HumanEval18, `howManyTimes`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.overWalk (fun x c => match if (string.sliceFrom (String.Internal.ofToSliceWithProof x).val).startsWith substring = true then some (Str
- HumanEval/HumanEval19, `sortNumbers`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- HumanEval/HumanEval65, `shiftString`: So far I can't look at the bytes of a string one by one, only at its letters: str.1
- HumanEval/HumanEval65, `circularShift`: So far I can't look at the bytes of a string one by one, only at its letters: str.1
- HumanEval/HumanEval67, `fruitDistribution`: I counted this another way before: LeanLean.numberNeed 9223372036854775808 24 536870912 (x✝¹ + 0) (max (LeanLean.wordsFor x✝¹) (LeanLean.wordsFor 0) + 1) and String.Pos.casesOn (motive := fun z => { offset := { byteIdx := x✝¹ + (L
- HumanEval/HumanEval86, `antiShuffle`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.eachPiece (fun x => x == ' ') (fun x c => ForInStep.yield (match c, toString (String.ofList (x.chars.toArray.mergeSort fun x1 x2 => de
- compile/bytearray_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/char_escape, `main`: So far I can't look at the bytes of a string one by one, only at its letters: v✝.1
- compile/hashmap_mark_linear, `main`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/nat_shiftl, `testBig`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/nat_shiftl, `test`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/nat_shiftr, `test`: [C with no meaning] I can't look into 'String.Internal.append'.
- compile/slice_order, `embed`: So far I can't look at the bytes of a string one by one, only at its letters: str.1
- compile/slice_order, `instReprResults.repr`: [C with no meaning] I can't look into 'String.Internal.length'.
- compile/slice_order, `viaCopy`: So far I can't look at the bytes of a string one by one, only at its letters: s.str.1
- compile/slice_order, `slicesOf`: So far I can't look at the bytes of a string one by one, only at its letters: str.1
- compile/string_push, `check`: So far I can't look at the bytes of a string one by one, only at its letters: s.1
- compile/trie, `T.insert`: So far I can't look at the bytes of a string one by one, only at its letters: x_2.1
- compile/trie, `Array.matchPrefix`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.loopOver (fun x a => (if (x == LeanLean.eachLetter (fun c t => pure (ForInStep.yield (t.push c))) x_1 (v✝⁷ + (x_1.toSlice.startPos.nex
- compile/trie, `Array.sorted`: So far I can't look at the bytes of a string one by one, only at its letters: v✝¹.1
- compile/trie, `T.check`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/trie, `main`: So far I can't look at the bytes of a string one by one, only at its letters: x_1.1
- compile/typeFormerPolymorphism, `main`: [C with no meaning] I can't look into 'String.Internal.append'.

## Comparing two values with `=` or `==` on the way, or asking `x ∈ xs`

- HumanEval/HumanEval0, `hasCloseElements`: So far I can only compare numbers, and this compares values: v✝³ ≤ v✝
- HumanEval/HumanEval20, `findClosestElements`: So far I can only compare numbers, and this compares values: v✝³ ≤ v✝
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

- HumanEval/HumanEval45, `triangleArea`: I can't see that this holds: v✝¹.num < 0
- HumanEval/HumanEval47, `median`: I can't see that this holds: BitVec.toNat u✝ < array✝.size
- HumanEval/HumanEval70, `strangeSortArray`: I can't see that this holds: BitVec.toNat u✝ < array✝.size
- compile/t2, `Expr.mul`: I can't see that this holds: a✝² = 0
- compile/t2, `Expr.add`: I can't see that this holds: a✝² = 0
- compile/t2, `Expr.d`: I can't see that this holds: a✝² = 0
- compile/t2, `Expr.deriv`: I can't see that this holds: a✝² = 0
- compile/t2, `main`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.d`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.deriv`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.mulAux`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.mul`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.addAux`: I can't see that this holds: a✝² = 0
- compile/t4, `Expr.add`: I can't see that this holds: a✝² = 0
- compile/t4, `main`: I can't see that this holds: a✝² = 0
- compile/vector_mark_linear, `shareUnmarked`: I can't see that this holds: BitVec.toNat u✝ < v✝⁴.size
- compile/vector_mark_linear_copy, `bad`: I can't see that this holds: BitVec.toNat u✝ < v✝¹.size
- compile/vector_modify, `main`: I can't see that this holds: b.out ≤ (P✝.bytes 64).out.left desk + n.out
- compile_bench/qsort, `partitionAux`: I can't see that this holds: x_1 x_4[UInt32.toNat x_6]! x_3 = true
- compile_bench/qsort, `partition`: I can't see that this holds: lt as[n✝¹.toNat]! as[UInt32.toNat lo]! = true
- compile_bench/qsort, `qsortAux`: I can't see that this holds: x_1 x_2[n✝¹.toNat]! x_2[UInt32.toNat x_3]! = true
- compile_bench/qsort, `qsort`: I can't see that this holds: x_1 x_2[n✝¹.toNat]! x_2[UInt32.toNat x_3]! = true
- compile_bench/unionfind, `find`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqsAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `numEqs`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntryAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `findEntry`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `union`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePackAux`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63
- compile_bench/unionfind, `mergePack`: I can't see that this holds: BitVec.toNat u✝ < 2 ^ 63

## Ranges like `1...=n`, and iterators like `xs.iter`

- HumanEval/HumanEval121, `solution`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- HumanEval/HumanEval38, `encodeArray`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval55, `fib`: I can't turn this into x86-64 code yet: Classical.choice ⋯ I can't look into this function.
- HumanEval/HumanEval59, `largestPrimeFactor`: I can't turn this into x86-64 code yet: 2...=n So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
- HumanEval/HumanEval73, `smallestChange`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile/ctorIdx, `program.check`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- compile/ctorIdx, `main`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- compile_bench/iterators, `printEveryNthSliceBased`: (kernel) application type mismatch LeanLean.Fine.bare_free h✝ (id (congrArg (fun x => (LeanLean.made x).bare) (id (Eq.refl { internalState := { next := x_5.out.1.1 } })))) argument has type (LeanLean.made { internalState := { next
- compile_bench/sigmaIterator, `g`: I can't put something else in the place of this: internalState✝ in (match (motive := (x : Std.IterStep (Std.Iter Nat) Nat) → (match x with | Std.IterStep.yield it' out => g.f.within { calls := x✝.calls - 1 }.calls it' (x✝¹ + out) 

## Seeing that a function ends, when it isn't one plain number that gets smaller

- HumanEval/HumanEval130, `tri`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- HumanEval/HumanEval25, `factorizeAssumingFactorsGE`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorizeAssumingFactorsGE.maki
- HumanEval/HumanEval25, `factorize`: I can't see that this gets smaller: v✝¹ + 1 - x_2 lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 : Nat x_3 : Array Nat x_4 : autoParam (2 ≤ x_2) factorizeAssumingFactorsGE._auto_1 factorize.making_factorizeAssum
- HumanEval/HumanEval38, `encodeVector`: I can't see that this gets smaller: x_2 - v✝¹ lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 x_3 : Nat x_4 : Vector UInt64 x_1 corpusAt.encodeVector.making_countOver_2.room : (x_1_1 x_2_1 x_3_1 : Nat) → (x_4_1 :
- HumanEval/HumanEval59, `dividePower`: I can't turn this into x86-64 code yet: dividePower ⟨n.val / d, ⋯⟩ d hd I can't see that this gets smaller here: n.val
- HumanEval/HumanEval77, `isCubeOfRange`: I can't see that this gets smaller: (v✝ - lower).toNat lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x lower upper : Int isCubeOfRange.room : (x_1 lower_1 upper_1 : Int) → _root_.isCubeOfRange.room.size x_1 lower_1 upp
- HumanEval/HumanEval77, `isCube`: I can't see that this gets smaller: (v✝ - x_2).toNat lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 x_2 x_3 : Int isCube.making_isCubeOfRange.room : (x_1_1 x_2_1 x_3_1 : Int) → _root_.isCube.making_isCubeOfRange.roo
- compile_bench/iterators, `primes`: 'WellFounded.fixC' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i.
- compile_bench/iterators, `isolatedZip`: I can't see that this gets smaller: match v✝ with | (s, fst, t) => (match s with | (xs, i) => xs.size - i) + match t with | (xs, i) => xs.size - i lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : (Array Nat × Nat) ×

## A number that may not fit in a register, from another function

- HumanEval/HumanEval24, `largestDivisor.go`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- HumanEval/HumanEval24, `largestDivisor`: I can't turn this into x86-64 code yet: i * i I can't see that this number is below 2⁶⁴, and a register can't hold more.
- compile/apply_m_overapp, `main`: I can't see that this fits in a register: mk 20 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20
- compile/phashmap3, `checkState`: I can't see that this fits in a register: (BitVec.toNat u✝¹).max (BitVec.toNat u✝)
- compile/trailingZeros, `check`: I can't see that this fits in a register: (BitVec.toNat u✝).trailingZeros
- compile/trailingZeros, `main`: I can't see that this fits in a register: (BitVec.toNat u✝).trailingZeros
- compile_bench/workspaceSymbolsNewRanges, `fuzzyMatchCore.matchResult`: I can't see that this fits in a register: fuzzyMatchCore.matchResult.part_2 (BitVec.toNat n✝)

## Making a `ByteArray` or a `FloatArray`

- compile/bytearray_bug, `main`: So far I can't make this in one go: { data := #[] }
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
- compile/string_fromUTF8Lossy, `randomInputs`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `words`: So far I can't make this in one go: { data := #[] }
- compile/string_fromUTF8Lossy, `reference`: So far I can't make this in one go: { data := #[] }

## Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!`

- HumanEval/HumanEval38, `decodeCyclic`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval38, `encodeCyclic`: [proof] I can't look into 'Std.Rxo.Iterator.instIteratorLoop._proof_4'.
- HumanEval/HumanEval7, `filterBySubstring`: [proof] I can't look into 'Std.IteratorLoop.defaultImplementation._proof_1'.
- compile_bench/binarytrees.st, `main`: So far I can't follow this: (Classical.choice ⋯).1 s
- compile_bench/sigmaIterator, `main`: I can't put something else in the place of this: internalState✝ in (match (motive := (x : Std.IterStep (Std.Iter Nat) Nat) → (match x with | Std.IterStep.yield it' out => said.f.within { calls := x✝.calls - 1 }.calls it' (x✝¹ + ou

## `TreeMap` and `TreeSet`

- HumanEval/HumanEval123, `oddCollatz₁.collectOddCollatz`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts n✝ : { n // Acc CollatzRel n } acc : Std.TreeSet Nat compare oddCollatz₁.collectOddCollatz.room : (n : { n // Acc Coll
- HumanEval/HumanEval123, `oddCollatz₁`: I can't see that this gets smaller: LeanLean.deep v✝² lib : LeanLean.Lib LeanLean.X86.linux LeanLean.leanCounts x_1 : { n // Acc CollatzRel n } x_2 : Std.TreeSet Nat compare oddCollatz₁.making_collectOddCollatz.room : (x_1_1 : { n
- HumanEval/HumanEval123, `oddCollatz₀.collectOddCollatz`: I can't put something else in the place of this: x✝² in match compare x✝² k✝ with | Ordering.lt => match Std.DTreeMap.Internal.Impl.insert x✝² x✝¹ l✝ ⋯ with | { impl := d, balanced_impl := hd, lb_le_size_impl := hd₁, size_impl_le_
- HumanEval/HumanEval123, `oddCollatz₀`: I can't put something else in the place of this: x✝² in match compare x✝² k✝ with | Ordering.lt => match Std.DTreeMap.Internal.Impl.insert x✝² x✝¹ l✝ ⋯ with | { impl := d, balanced_impl := hd, lb_le_size_impl := hd₁, size_impl_le_
- HumanEval/HumanEval26, `counter`: I can't put something else in the place of this: if x✝¹ < k✝ then Ordering.lt else if x✝¹ = k✝ then Ordering.eq else Ordering.gt in match if x✝¹ < k✝ then Ordering.lt else if x✝¹ = k✝ then Ordering.eq else Ordering.gt with | Order
- HumanEval/HumanEval26, `removeDuplicates`: I can't put something else in the place of this: if x✝¹ < k✝ then Ordering.lt else if x✝¹ = k✝ then Ordering.eq else Ordering.gt in match if x✝¹ < k✝ then Ordering.lt else if x✝¹ = k✝ then Ordering.eq else Ordering.gt with | Order
- HumanEval/HumanEval58, `common`: I can't put something else in the place of this: x✝² in match compare x✝² k✝ with | Ordering.lt => match Std.DTreeMap.Internal.Impl.insert x✝² x✝¹ l✝ ⋯ with | { impl := d, balanced_impl := hd, lb_le_size_impl := hd₁, size_impl_le_
- HumanEval/HumanEval69, `frequencies`: I can't put something else in the place of this: x✝¹ in match compare x✝¹ k✝ with | Ordering.lt => match Std.DTreeMap.Internal.Impl.Const.alter x✝¹ (fun v? => some (v?.getD 0 + 1)) l✝ ⋯ with | { impl := d, balanced_impl := hd, lb_
- HumanEval/HumanEval69, `search`: I can't put something else in the place of this: x✝¹ in match compare x✝¹ k✝ with | Ordering.lt => match Std.DTreeMap.Internal.Impl.Const.alter x✝¹ (fun v? => some (v?.getD 0 + 1)) l✝ ⋯ with | { impl := d, balanced_impl := hd, lb_

## Calling a function that works for any type and calls itself, like `List.replicate`

- HumanEval/HumanEval123, `tryDecideTermination`: So far I can only compile functions for one fixed type, and 'P' can be any type.
- HumanEval/HumanEval123, `extractProof`: So far I can only compile functions for one fixed type, and 'P' can be any type.
- HumanEval/HumanEval51, `removeVowels`: I can't turn this into x86-64 code yet: List.elem { val := { toBitVec := ({ addr := BitVec.setWidth 64 x_1_word + 8#64 }.readIn (Erased.mk { toBitVec := (P.bytes 64).out.num (BitVec.toNat x_1_word + 8) }) { } ⋯).toBitVec >>> { shi

## Functions that call each other, in a way that the compiler can't do yet

- compile/bytearray_order, `allUpTo`: These functions call each other through something else, like through a function that one of them hands over, and so far I can't do that: 'allUpTo' and '@List.mapTR.loop'
- compile/slice_order, `allUpTo`: These functions call each other through something else, like through a function that one of them hands over, and so far I can't do that: 'allUpTo' and '@List.mapTR.loop'
- compile/slice_order, `exhaustive`: These functions call each other through something else, like through a function that one of them hands over, and so far I can't do that: 'exhaustive.run', 'allUpTo', and '@List.mapTR.loop'

## Numbers with a decimal point, `Float`

- compile/float, `checkModel`: I can't turn this into x86-64 code yet: f.toModel.toBits So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and
- compile/float, `mkFoo`: I can't turn this into x86-64 code yet: { toList := [Float.ofBits 4607182418800017408, Float.ofBits 4621819117588971520, Float.ofBits 4636737291354636288, Float.ofBits 4652007308841189376, Float.ofBits 4666723172467343360, Float.o
- compile/float, `tst2`: I can't turn this into x86-64 code yet: { toList := [Float.ofBits 4607182418800017408, Float.ofBits 4621819117588971520, Float.ofBits 4636737291354636288, Float.ofBits 4652007308841189376, Float.ofBits 4666723172467343360, Float.o
- compile/float, `tst1`: [C with no meaning] I can't look into 'Float.toString'.
- compile/float, `main`: [C with no meaning] I can't look into 'Float.toString'.

## Fractions, `Rat`

- HumanEval/HumanEval2, `truncateNumber`: Application type mismatch: The argument x.den.instDecidableCoprime { num := num, den_nz := instInhabitedRat._proof_1, reduced := ⋯ }.den has type Decidable (x.den.Coprime { num := num, den_nz := instInhabitedRat._proof_1, reduced 

## Hash maps and hash sets, which need `USize` and a hash

- HumanEval/HumanEval54, `sameChars`: So far I can't call a function when the type of what it gets depends on another value: LeanLean.loopOver (fun x a => (x.forInStep a fun a b acc => if ¬(Std.DHashMap.Internal.Raw₀.Const.get? ⟨inner, ⋯⟩ ⟨a, b⟩.fst == some ⟨a, b⟩.snd

## Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library

- HumanEval/HumanEval123, `oddCollatz₂.collectOddCollatz`: [axiom] I can't look into 'Classical.choice'.
- HumanEval/HumanEval123, `oddCollatz₂`: [axiom] I can't look into 'Classical.choice'.
