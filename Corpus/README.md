# Ordinary Lean programs

LeanLean should be able to compile any pure Lean program. These are 181 programs that other people wrote, without thinking of LeanLean. They tell us two things:

- **How far it is.** [Count.md](Count.md) says how many of them compile today, and what stops the others, with what stops the most programs first.
- **That nothing breaks.** Every function in here that compiles has to compile tomorrow too, and every call that got compared has to give the same answer as with Lean's own compiler. We try that before a change to the compiler goes in, and GitHub tries all of the programs once a day.

Nobody has to trust anything in here. It makes no claim, and no proof rests on it. The claim about a function says what its code does, and Lean checks that proof whether the function is in here or not. Running the code next to Lean's is one more look at what the claims do rest on: our description of the chip, and of how Lean puts its values in memory.

## Where the programs are from

| Folder | From | License |
| --- | --- | --- |
| `programs/compile`, `programs/compile_bench` | Lean's own tests, `tests/compile` and `tests/compile_bench` in [leanprover/lean4](https://github.com/leanprover/lean4), at v4.37.0. The files are as they were, only their names have `.txt` behind them. `.out.expected` is what the program has to print, and `.init.sh` says what it gets when it starts. | [Apache 2.0](../LICENSE), and some files name who wrote them |
| `programs/HumanEval` | The solutions in [leanprover/human-eval-lean](https://github.com/leanprover/human-eval-lean), at ebb161b8692f: small tasks, many of them with a proof. Where a solution imports other files of that repository, those stand in front of it in the same file. Nothing else has changed. | [MIT](programs/HumanEval/LICENSE), © Markus Himmel, © OpenAI |

The names end in `.lean.txt` because they aren't part of our build. `Checks.lean` wants every `.lean` file to be.

These two were chosen because Lean's tests use a lot of what Lean can do, and because the tasks look like what people write on a normal day. It isn't a fair picture of all Lean programs, so the number in Count.md is good for one thing: to see if it gets better.

## How it's tried

`scripts/corpus/corpus.py` goes through the programs, and `scripts/corpus/Corpus.lean` tries one of them:

1. **It reads the program**, one command after the other, like Lean does.
2. **It finds its functions**: all that `main` uses, or all that the program's own examples call. Only functions that the program wrote itself count, also the `private` ones. When one of them calls something in Lean's library that has no code yet, that gets compiled first.
3. **It gives each one to `compile_def`**, for x86-64 Linux, and each one gets 30 seconds. A function that works for any type is tried at one: `UInt64` for a type, and `Id` for a monad.
4. **It runs what comes out**, on this computer's own chip. Lean's own compiler works out the same call. Here that's its code from the step before C, which Lean itself runs. Both get the same values in memory, and every part of the two answers has to be the same. The calls are the ones in the program's own examples, and up to eight more for each function, with small values that fit its types. If the claim about a function asks for something first, like that a number fits in 64 bits, only calls where that's so count. For a few functions there's no call that this can try, and Count.md names them.

**`main` prints, and that isn't pure.** So `IO` gets another meaning: `Said` in `scripts/corpus/Said.lean`, where a program only collects its text. `main` is then a normal function whose answer is all of the text, and it's compiled and compared like the others. Lean itself says where this doesn't work. If a program reads a file or asks for the time, its types don't fit any more, and it's left out. To see that this changes nothing else, `corpus.py said` compares the text with what Lean's tests expect.

## What the numbers don't say

- **Each function shows only the first thing that stops it.** Behind it can be another one.
- **"Too long" depends on the computer.** `count.jsonl` is from one with 4 cores, with four programs at the same time. What only just missed the 30 seconds that way got another try alone. Later that was a slower one. There, the programs that had stopped at the number of arguments got 60 seconds for each function, and so did those where something that compiled before didn't make it in 30. The four programs that hash maps and `USize` got further, HumanEval16, `hashmap_mark_linear`, `uset` and `static_scalar_fields`, got 200 seconds: one function alone puts a hash map together from several others, and that took up to two and a half minutes. The same went for the programs with text that came in after that: eight of them got 60 seconds, and HumanEval27, HumanEval54, HumanEval80 and `t4` got 200. When long functions came in parts, the 62 programs that had been too slow were counted again, with 60 seconds and three programs at the same time. Sixteen of those got 200 seconds, with two at the same time: HumanEval110, HumanEval122, HumanEval161, `array_test`, `iterators`, `nat_extended_gcd`, `static_scalar_fields`, `str`, `strictAndOr`, `string_mark_linear`, `trailingZeros`, `trigraphs` and the four called `rbmap`, `rbmap_checkpoint`, `rbmap_checkpoint2` and `rbmap_library`.
- **A function can compile here and still take you more work.** Outside of here, `compile_def` asks you to compile what a function calls first.
- **`main` isn't in the count of functions**, but a program only compiles whole if its `main` does too.
- **The same answer for a few calls is no proof.** The claim is the proof, and it's about all of them.

## Try it

It needs Linux on an Intel or AMD chip.

```sh
python3 -I scripts/corpus/corpus.py build
python3 -I scripts/corpus/corpus.py check                                                      # what compiled before
python3 -I scripts/corpus/corpus.py count new.jsonl                                            # everything, about half an hour
python3 -I scripts/corpus/corpus.py count new.jsonl --only HumanEval/HumanEval51 compile/t2    # just these two
```

When a change to the compiler makes more of them compile, put that in with the change. From then on, nobody can lose it unnoticed:

```sh
python3 -I scripts/corpus/corpus.py count Corpus/count.jsonl --only HumanEval/HumanEval51      # or without --only
python3 -I scripts/corpus/corpus.py page Corpus/count.jsonl
```

If another pull request changed the count in the meantime, take the lines of both in `count.jsonl`. When both changed the same line, count that program again. Then make the page again.

When something in here doesn't compile any more, the compiler has to change and not `count.jsonl`. If there's a good reason to lose it, the pull request says so.

## What's left out

125 more programs were in those two places. Where one is left out, there's a rule for it, and `corpus.py` finds that out by itself:

- **67 tasks that nobody has solved yet**, and three whose solution is a function that Lean has already. There's no function of their own in them.
- **33 do more than print.** They read files, look at the clock, roll dice, keep something in an `IO.Ref`, start other programs or ask Lean about its own environment: `budgetedCache`, `compact_closure`, `compact_closure_cross`, `compactor_chain`, `ctor_many_fields`, `dedicated_tasks_concurrent`, `dep_regions`, `dep_regions_miss`, `exprBudgetedEq`, `file_read_overflow`, `incr_cli_snapshot`, `incr_header_mismatch`, `init`, `process_child_pid`, `rbmap_library`, `runtime_deep_copy`, `runtime_deep_copy_closure`, `utf8Path` and `wait_dedicated` in `compile`, and `bitvec_zero_counts`, `hashmap`, `identifier_completion`, `ilean_roundtrip`, `incr_header_load`, `incr_header_save`, `io_compute`, `liasolver`, `parser`, `phashmap`, `server_startup`, `trailingZeros`, `treemap` and `watchdogRss` in `compile_bench`.
- **11 are meant to fail**, to see how Lean stops: `StackOverflow`, `StackOverflowTask`, `print_error`, `print_error_eof` and seven whose names end in `_panic`.
- **Three are `unsafe`:** `15677`, `const_fold` and `deriv`.
- **Three look at how Lean runs them**, for example if a value is shared: `arrayMapIdxInPlace`, `issue15235` and `withPtrEq`.
- **Three more:** `binarytrees` uses threads, `nat_extended_gcd_fallback` brings C of its own, and `initUnboxed` runs something before `main`.
- **Two aren't for this Lean:** `string_memcmp` and HumanEval129 need something that 4.37.0 doesn't have.

For a new version of Lean, get the two folders again and count with `--programs FOLDER`. That says for each program why it's left out, if it is.
