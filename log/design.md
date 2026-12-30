# Design log

What was decided about LeanLean, when, why, and what it replaced. It covers the chat from December 23, 2026 on. Every date links to the message it comes from, in the [chat log](README.md). Times are US Eastern.

Something counts as decided only if Cole said it or agreed to it. “I” is Claude. What I suggested and Cole never answered is under [Not settled](#not-settled).

**Where to look:** [how it got here](#how-it-got-here) · [in force now](#in-force-now) · [for later](#for-later) · [dropped](#dropped) · [earlier directions](#earlier-directions) · [not settled](#not-settled) · [where the README says something different](#where-the-readme-says-something-different)

## How it got here

The project changed its name and its direction several times. Decisions from before the turn on December 25 belong to a different project, and only the ones under [In force now](#in-force-now) still count.

| From | Name | What it was meant to be |
| --- | --- | --- |
| [Dec 23, 11:08 PM](https://leanlean.fillinger.xyz/#log-UW4xaXDtUvSYuvTMdhYcAJ) | Lean+ | A small systems language inside Lean, proved down to a bare Arm chip, and soon RISC-V too |
| [Dec 24, 12:03 AM](https://leanlean.fillinger.xyz/#log-6AEpw2v6ha8yZr3Sc4iSiL) | leanception | The same, ending with Lean rebuilt on top of it |
| [Dec 24, 7:33 AM](https://leanlean.fillinger.xyz/#log-CDPgQybgfoaaPx6x7Aaein) | Troth | The same, with programs that look like Lean |
| [Dec 25, 12:07 AM](https://leanlean.fillinger.xyz/#log-5foDJcA6SVaJG6kfD3yM35) | Troth | Only what it takes to replace the C and C++ under Lean |
| [Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-GuJnAoC1UV1kUtCF9CU7YV) | no new name yet | The turn: real Lean functions, compiled with a proof. All tasks and code start over |
| [Dec 25, 2:59 AM](https://leanlean.fillinger.xyz/#log-58EF5yQWmBfPgu96mDMe4h) | leanlean | Lean with new abilities, on Arm without an operating system |
| [Dec 25, 5:16 AM](https://leanlean.fillinger.xyz/#log-3pwXkSNKp4esiauZZaVEyy) | leanlean | Not a language at all: a proved way from Lean to machine code |
| [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr) | leanlean | The same, for ordinary x86-64 Linux |
| [Dec 25, 9:48 PM](https://leanlean.fillinger.xyz/#log-219gPmZ8oqd4ufRtwwUYbH) | LeanLean | The same, with its name written this way |

## In force now

“README” says where the README has it. Since December 27, layers 2 to 6 stand in chapters of their own, in the folder [Snippets](../Snippets). “From” is where Cole said it.

### What LeanLean is

#### A proved way from Lean to machine code, not a new language

LeanLean compiles ordinary Lean functions to machine code and proves that the two do the same. Everything in it is there to state that proof, to do the compiling, or to control memory yourself.

- **Why:** Lean turns a function into C today, and nobody has proved that whole path.
- **Before:** Two earlier goals: Troth as its own language, and then “a sublanguage within lean” ([Dec 25, 2:24 AM](https://leanlean.fillinger.xyz/#log-8GzbQbdLwxDJi2mqAea3Cy)).
- **README:** the top of the README
- **From:** “we’re not actually making a new language at all since anything we can prove in lean we can prove. it’s all just lean” [Dec 25, 5:16 AM](https://leanlean.fillinger.xyz/#log-3pwXkSNKp4esiauZZaVEyy) · [Dec 25, 5:17 AM](https://leanlean.fillinger.xyz/#log-C1LA8udMEL2Bif1gjb947q)

#### A LeanLean function is a real Lean function

You write a normal Lean function and prove things about it the normal way. That same function becomes machine code.

- **Why:** Lean’s own proof tools, libraries and editor then work from day one.
- **Before:** Troth, a separate small language described inside Lean that only looked like it.
- **README:** rule 2
- **From:** “Yes, real Lean functions” [Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-GuJnAoC1UV1kUtCF9CU7YV) · “that is what i thought we were doing this whole time” [Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-5QikkpSysE2ZZciFnyYMCQ) · “and it will make the proofs part so much easier” [Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-LUfUFpRRFrAopxMfCYgWap)

#### Use Lean’s way, and only add what Lean can’t do

If Lean already has a way to do something, LeanLean uses it.

- **README:** rule 1
- **From:** “create lean+ which is just lean4 with new abilities” [Dec 25, 2:49 AM](https://leanlean.fillinger.xyz/#log-PxpLaRNjTjpUrua5kZ97BZ) · “Yes, make it a rule” [Dec 25, 2:51 AM](https://leanlean.fillinger.xyz/#log-PWHGS3w4Ro8yTSFny2D7zK)

#### Every Lean program is a LeanLean program

Nothing that works in Lean stops working. That’s why `xs[i]!` stays allowed in Lean code, and why normal values keep Lean’s automatic memory. The compiler takes it too, and [the lint](#a-lint-for-quiet-defaults) warns about it.

- **Before:** My plan from a few minutes before to leave out `xs[i]!` ([Dec 25, 2:49 AM](https://leanlean.fillinger.xyz/#log-HH389G89Bm4eDqxpyteoXP)). It came up again a day later ([Dec 26, 1:47 AM](https://leanlean.fillinger.xyz/#log-1vfi1d73RaonfiY7sJVoD5)) and stayed as it was. Then, until December 28, `compile_def` said no to `xs[i]!` on an array, because it makes up an answer without saying so.
- **README:** rule 1
- **From:** “kinda like how all c programs are valid c++ programs” [Dec 25, 2:57 AM](https://leanlean.fillinger.xyz/#log-22kG3KGV1rqjqLAEABkWiX) · “Merge both” [Dec 26, 7:29 PM](https://leanlean.fillinger.xyz/#log-M23qtCXmP8kHZiVowCtKQz) · “i thought we just made it a lint” [Dec 28, 2:47 PM](https://leanlean.fillinger.xyz/#log-2Mu6kjSsyYgUuyB35BVv88)

#### LeanLean never changes how Lean itself works

It can add commands, proofs, types and warnings, but Lean code always means what it means in plain Lean. If something is fundamental to correctness and would need a change to Lean, it becomes a lint where that’s possible. Anything more waits for a stricter subset of Lean, or a language of its own.

- **Why:** Otherwise code that works here wouldn’t work in plain Lean, and a new version of Lean could break it.
- **Before:** The refinement types changed how Lean reads an `if` and a call, for about an hour ([Dec 26, 5:43 PM](https://leanlean.fillinger.xyz/#log-VTZ3UN7gNy3kahc5qEWBc3)). A test now watches that nothing like it comes back. Changing Lean’s own compiler was still open until then ([Dec 26, 1:49 AM](https://leanlean.fillinger.xyz/#log-JbxKVw2JZYJyRc5uB53Tpb)).
- **README:** rule 3
- **From:** “Take them out” [Dec 26, 5:45 PM](https://leanlean.fillinger.xyz/#log-B4TgTZkjpMsmDB9e7uwMgb) · “anything like that is a hard pass for now, better suited to a more correct subset language/new language” [Dec 26, 5:46 PM](https://leanlean.fillinger.xyz/#log-9u6SB6MxRmSM4f5sQ7XXBs) · “we can always build more correct pieces that are hard to hold wrong” [Dec 26, 5:47 PM](https://leanlean.fillinger.xyz/#log-MDWNmxHntssw4zofRZS5pp) · “could just be a lint if it's possible for that thing” [Dec 26, 5:55 PM](https://leanlean.fillinger.xyz/#log-KbDbHJeBVodUPkJYH8zt3Y)

#### The first big test is compiling Lean itself

Lean is mostly written in Lean, so LeanLean should one day compile the Lean that checks LeanLean. Lean’s own Lean code stays, and only what’s underneath it gets replaced: the C and C++.

- **Why:** The rest is over 230,000 lines and would add little trust.
- **README:** the top of the README and layer 6
- **From:** “goal is to essentially lean-ception it where we rewrite the lean compiler in lean+” [Dec 23, 11:45 PM](https://leanlean.fillinger.xyz/#log-8XXBqxGP2tTssww6kkVZUi) · “Only what's underneath” [Dec 24, 12:02 AM](https://leanlean.fillinger.xyz/#log-7C74anU3QjDoDFCLd7JXX3) · “for now yeah” [Dec 24, 12:12 AM](https://leanlean.fillinger.xyz/#log-B3FqjkGgtwnAK114BtdqBP) · “we're essentially bootstrapping a lean+ compiler in lean” [Dec 25, 2:56 AM](https://leanlean.fillinger.xyz/#log-DFivSkxTyUjBED1Uxh29bN)

#### Any pure Lean program comes first

Before we replace what’s written in C under Lean, LeanLean should compile any pure Lean program. A pure one only works something out. A collection of programs that other people wrote shows how far that is, and that nothing breaks that works in Lean today.

- **Why:** People already trust Lean’s proof checker well enough, so ordinary programs are worth more now.
- **Before:** I had suggested to go on with the C++ in Lean that compares and searches expressions ([Dec 28, 1:47 PM](https://leanlean.fillinger.xyz/#log-YEXNqvvjT4PHp7cYQD5vfF)).
- **State:** the collection is in main, with 181 programs from Lean’s own tests and from a set of small tasks. 15 of them compile whole, and all 703 answers that we compared are the same as Lean’s. A pull request that breaks one of the 15 gets a failed check. What stops the most programs gets built next: loops, slow compiling, and a `match` that the compiler can’t follow.
- **README:** the top of the README, and `Corpus/README.md`
- **From:** “any pure lean program to compile, that’s a much more important first step” [Dec 28, 1:55 PM](https://leanlean.fillinger.xyz/#log-1sXgwJumFNF1iMXUhs3b25) · “we can create a test corpus to make sure we don’t break anything horribly” [Dec 28, 1:55 PM](https://leanlean.fillinger.xyz/#log-1sXgwJumFNF1iMXUhs3b25) · “Merge both” [Dec 28, 4:33 PM](https://leanlean.fillinger.xyz/#log-2rxr9K3NpjWoskD6yWDgTF)

#### The first whole part of Lean is the algebra behind `grind`

`grind` is one of Lean’s automatic provers. Its algebra turns something like (x + y)² into a sorted sum, and all 36 of its functions have to compile. The checker behind `bv_decide` comes after it.

- **Why:** The work then aims at something that runs, and not only at a count of functions. Lean has a theorem that this algebra is right, so the machine code would be proved to give right answers too. The checker behind `bv_decide` is worth more, because `bv_decide` trusts Lean’s own compiler today, but hardly any of it compiled yet.
- **State:** built. All 36 functions compile, and what they give is the same as from Lean’s own code.
- **README:** [A whole part of Lean](../Snippets/Compiler.md#a-whole-part-of-lean)
- **From:** “Start it” [Dec 27, 3:42 PM](https://leanlean.fillinger.xyz/#log-5fGFXJyfc6T9gYoihwVEdm) · “Start the algebra” [Dec 27, 4:06 PM](https://leanlean.fillinger.xyz/#log-AE9npbqo6zSmv8NFJkRADz)

#### Programs are math

A program and its proof are about the same object, so “this code is right” is a statement you can prove.

- **Why:** It’s more a belief behind the project than a design choice, and the reason why every example comes with its math.
- **From:** “ai has gotten really fucking good at math so why not just turn all our code into math lol” [Dec 24, 8:01 AM](https://leanlean.fillinger.xyz/#log-PXdaCvjCJxRirENUvAgh9b) · “the mathematical representation of the program is exactly that, it is the same program!” [Dec 25, 11:14 PM](https://leanlean.fillinger.xyz/#log-Sq7K98zJQKHJrRL9yuSMLp)

#### The name

The project and the repo are `leanlean`. The library, the namespace and the formal name are LeanLean.

- **Before:** lean-metal (my first idea), leanception, Troth, Leanlean.
- **From:** “just make a new repo called leanlean lol that's also the new name of this project” [Dec 25, 2:59 AM](https://leanlean.fillinger.xyz/#log-58EF5yQWmBfPgu96mDMe4h) · “can we make the formal and library name LeanLean rather than Leanlean” [Dec 25, 9:48 PM](https://leanlean.fillinger.xyz/#log-219gPmZ8oqd4ufRtwwUYbH)

### Rules for building it

#### Build up from the smallest parts

Prove the smallest things, build the next layer only from those, and repeat.

- **Why:** Each piece then rests only on what’s already proved. Decided for Troth and kept.
- **README:** rule 7
- **From:** “break things into the most fundamental parts, prove those, use those fundamental parts to build new abstractions, repeat” [Dec 25, 1:39 AM](https://leanlean.fillinger.xyz/#log-9nWpHAmEFD94xPxeCJsBRz)

#### Add things only when a real program needs them

No collecting of properties.

- **Why:** Decided for Troth, where the work had spread to secrets, hot patching and chip profiles.
- **README:** rule 8
- **From:** “we don't need to add every fact / property. i want to build what we need to successfully acheive our goal” [Dec 25, 12:05 AM](https://leanlean.fillinger.xyz/#log-GDmc1wFj1fVth9SLVJ3oBf)

#### Claims are written in Lean itself

What counts is the finished Lean statement and every definition under it, never how it’s printed.

- **Why:** A cheat had shown that a file can change what a sign like `<` means.
- **From:** “all of our claims should be defined in lean itself. that will probably mean we will have to build all the way up from the bottom” [Dec 25, 1:37 AM](https://leanlean.fillinger.xyz/#log-5kisvU3XP12v5JP4Y18zxU)

#### What a function needs and promises is in its first line

One line tells a person or an agent what a function needs and what it promises.

- **README:** rule 6
- **From:** “other goals include can't hold wrong, and clarity for humans and agents” [Dec 25, 2:34 AM](https://leanlean.fillinger.xyz/#log-GZe1EQnxi1211jgXWJu2Ze) · “yes exactly what i was thinking” [Dec 25, 2:36 AM](https://leanlean.fillinger.xyz/#log-7ZAqLDEJySdW6g2HrjaAxK)

#### Show Lean, math and plain English

Code is always shown as Lean and as math, and the design adds plain English. In the chat, on the map and on the site, the two stand side by side in color, and the same name has the same color in both.

- **Why:** So that a person can check that a claim says what was meant.
- **Before:** Plain blocks of code without color, and before the syntax changed, Lisp and math.
- **From:** [Dec 24, 8:00 AM](https://leanlean.fillinger.xyz/#log-X5T8ghrzEEXL6VVJtFRq8n) · “Lean-like and math” [Dec 24, 8:08 AM](https://leanlean.fillinger.xyz/#log-DgVpUhv9AZs5gFSp4JTDAe) · “i want to see each as lean, math, and non-jargon english” [Dec 25, 1:45 AM](https://leanlean.fillinger.xyz/#log-9yrTFidV3JiecyBjiETTwJ) · “we should also add syntax highlighting for the lean and the math too” [Dec 27, 5:38 AM](https://leanlean.fillinger.xyz/#log-Xopa4d5HrFe3ZamQdvdGiZ) · “Yes, like this” [Dec 27, 5:56 AM](https://leanlean.fillinger.xyz/#log-YMkxW8ChS2P5a5ffv3dJJR)

#### Performance work is on hold

Being right comes first, and speed comes back later. Pull request 30, with constants in the instructions, still went in, because it was finished and we want all of those instructions anyway. What waits is the rest, first of all a faster way to share what’s in a cell.

- **Why:** It’s too early for it. Nothing that’s being built needs the speed.
- **Before:** I’d have built the faster sharing next ([Dec 26, 6:00 PM](https://leanlean.fillinger.xyz/#log-EYukiLTfSYYDgL94giuUfz)).
- **README:** not there. Layer 5 only says what’s slow.
- **From:** “i'm thinking we just put performance work on hold till later, you know whole premature optimization dealio” [Dec 26, 6:03 PM](https://leanlean.fillinger.xyz/#log-JTiJi2yBQzc98wsYadzCfi) · “we're planning on adding all the instructions eventually” [Dec 26, 6:03 PM](https://leanlean.fillinger.xyz/#log-7nzH15ePVkffXFyfvSCKkA) · “Merge 30” [Dec 26, 6:04 PM](https://leanlean.fillinger.xyz/#log-AN4swgisrNmH8DMyxmNFZg)

#### The compiler comes before the site and the demo

The focus is the compiler on its way to compiling Lean itself. I take that to mean that the site, the map and the example program finish what’s nearly done and get no extras.

- **README:** the order of work
- **From:** “can you make sure we're prioritizing the focus work rather than the side stuff like the site and demo” [Dec 26, 11:42 PM](https://leanlean.fillinger.xyz/#log-PSUym8Vqk5nxsUFaq7hhag) · “what are we actually working on right now that's inline with our focus?” [Dec 27, 12:16 PM](https://leanlean.fillinger.xyz/#log-T78we5BNUjbYtBHeb1Yxp2) · “looks like we might not be working on too much that's in our focus area right now” [Dec 27, 3:41 PM](https://leanlean.fillinger.xyz/#log-VHjuuWraxF3A29AL6bWa2P)

#### The next piece starts while the last one is checked

When a piece is done and only waits for its checks or its merge, I start the next one.

- **README:** not there. It’s about how we work.
- **From:** “if anything is at the point where it’s actually done but just waiting on the final merge/checks just go ahead and start the next task” [Dec 27, 2:03 AM](https://leanlean.fillinger.xyz/#log-LrgFsXdsHgrJELo6vB64ez) · “that should probably be a rule too maybe?” [Dec 27, 2:04 AM](https://leanlean.fillinger.xyz/#log-KAHpQ7qpbCT9tmfomD9TMS)

#### A pull request is written with its number and its name

In the chat, a pull request looks like “#66 (numbers of any size)”. The names of the tasks end with the numbers of their pull requests, the finished ones too.

- **Before:** Only the number, like “66”.
- **README:** not there. It’s about how we work.
- **From:** “can you show the associated pr in the task names?” [Dec 27, 6:23 AM](https://leanlean.fillinger.xyz/#log-VgevXDsnJd5i93gVKCTpoG) · “backfill all the previous tasks” [Dec 27, 6:24 AM](https://leanlean.fillinger.xyz/#log-KZuXVAEZcLLb95bjyN4KM9) · “Yes, rename them” [Dec 27, 6:27 AM](https://leanlean.fillinger.xyz/#log-HB4wgCqoWPbbi5cynK3y8D) · “annotate all pull request numbers in messages with the #N pattern” [Dec 28, 9:33 AM](https://leanlean.fillinger.xyz/#log-Wo6P5eZSraL3SEFDFJfk9t) · “show the simple name of the pr too” [Dec 28, 9:33 AM](https://leanlean.fillinger.xyz/#log-2zAEr1Pd7N3nWWZCT7ibDB)

#### Every compiled function says what it costs

`compile_def` writes down how many bytes the code has, how much stack it needs and how much new memory, with a proof. You see it when you hover over the function. The numbers stay side by side and never become one score, because what matters depends on what the code is for. If one gets worse, the build stops and says so.

- **Why:** A comment can go out of date, and the compiler knows these numbers anyway. Because they’re facts that Lean can use, a step that makes code faster could later go by them.
- **Before:** Cole’s first idea was a comment next to each proved function.
- **README:** layer 5, What a function costs
- **From:** “aren't we able to keep track of things related to performance?” [Dec 26, 8:20 PM](https://leanlean.fillinger.xyz/#log-TekkbmASUTU4d9sdni9KTK) · “yeah i like that idea” [Dec 26, 8:23 PM](https://leanlean.fillinger.xyz/#log-QvxFwV7QFdSJGzorwsLeFo) · “it'd be cool to have proved facts of objects that could be taken into consideration when doing optimization” [Dec 26, 8:28 PM](https://leanlean.fillinger.xyz/#log-B4SZta8uiwrGejxbTq9qfE) · “there are different aspects of performance that should be considered depending on intent and context” [Dec 26, 8:33 PM](https://leanlean.fillinger.xyz/#log-CmCRdtGmgs8dpJnabXhk2n) · “Merge 38” [Dec 26, 9:17 PM](https://leanlean.fillinger.xyz/#log-W4D8ZTR4h9TLPH37eQBUA1)

#### Speed is counted in a model that everyone can check

After arrays and strings come proved counts of instructions, and of how often a function reads and writes memory. Then comes a model of the chip’s caches, and one that counts cycles from the number of instructions, the longest chain of them that wait for each other, and how many the chip can start at once. The first test is a plain sum of an array next to one with SIMD, which needs new instructions first.

- **Why:** Seconds depend on too much to prove them. A model isn’t the real chip, but it can tell two functions apart. It sits beside the description of the chip, so no proof about being right depends on it.
- **State:** not built yet
- **README:** the order of work, number 11
- **From:** “are we taking into account the l1-N caches” [Dec 26, 8:23 PM](https://leanlean.fillinger.xyz/#log-QvxFwV7QFdSJGzorwsLeFo) · “would there be an more objective way to keep track of / prove speed? like with a normal add loop vs simd add” [Dec 26, 8:35 PM](https://leanlean.fillinger.xyz/#log-4mYCkF7c5BcGHwe6kouCVL) · “Put it on the map” [Dec 26, 8:36 PM](https://leanlean.fillinger.xyz/#log-UcXTjLp1V4AmuqMhmcSaEG) · “that will be a helpful model in the future too when we want to start considering gpu/accelorater type devices” [Dec 26, 8:37 PM](https://leanlean.fillinger.xyz/#log-UeVgdfdK1hhCPMwTJVWosN)

### Memory and permissions

#### Memory is separate from what runs in it

Memory and its rules come first, and each kind of hardware is built on top of them.

- **Why:** Several machines can share one memory. Linux keeps the two apart too.
- **Before:** One definition, `Machine`, with memory built in.
- **README:** layers 2 and 3
- **From:** “adding a new cpu architecture would just be proving that Machine holds for the new architecture” [Dec 25, 2:19 AM](https://leanlean.fillinger.xyz/#log-MKRRJS2pW9L9REE1mHbSDM) · “we should probably talk about ownership since multicore/thread/gpu etc is all in the picture” [Dec 25, 2:38 AM](https://leanlean.fillinger.xyz/#log-2xsQnk3brDa6hRE469xNQV) · “yeah i think that makes sense” [Dec 25, 2:47 AM](https://leanlean.fillinger.xyz/#log-8ZmauHZYiZMMUGPfJT3tFj)

#### One writer or many readers, and four things you can do

You can own memory, lend it, cut and join it, or hand it over. Threads and GPUs will use the same four.

- **README:** layer 2
- **From:** “Yes, those four” [Dec 25, 2:40 AM](https://leanlean.fillinger.xyz/#log-3VX91YrfgQogTFWyBNX9YF)

#### Permissions underneath, `Buf` on top

A pointer splits into an address, which anyone may copy, and a permission, which can be used only once and exists only for the proof. `Buf` is the friendly block built on it. Changing an owned block uses up the old one.

- **Why:** It costs nothing when the program runs, and lists that point both ways become possible.
- **README:** layer 2
- **From:** “What about pointers?” [Dec 25, 3:03 AM](https://leanlean.fillinger.xyz/#log-U5zL2Su8x6T4qwcHDKdAxC) · “Yes, permissions” [Dec 25, 3:04 AM](https://leanlean.fillinger.xyz/#log-2QGxrsLYjP21iNZ48Y3ahG)

#### Lending is Lean’s own `@&`

A function can read a block without owning it. There’s no new kind of permission for that.

- **Why:** It follows from using Lean’s way.
- **README:** layer 2
- **From:** “Yes, do both” [Dec 25, 5:34 AM](https://leanlean.fillinger.xyz/#log-QWvMnL83AzDFUR2U6Czd2m)

#### Every kind of “how often may this be used”

Each type has two switches: may it be copied, and may it be forgotten? Normal, affine, linear, relevant, unique, zero-use and ordered all come out of those two.

- **Why:** If each type carries its own switches, the language doesn’t have to pick one kind for everything.
- **Before:** First each type had to say `MayCopy` and `MayDrop`. Now anything may be copied and forgotten unless its type says `NoCopy` or `NoDrop`, because Lean can’t say “everything except `Buf`”.
- **README:** layer 4
- **From:** “these properties (including the relatives) are all important to build into our base language” [Dec 25, 3:46 AM](https://leanlean.fillinger.xyz/#log-MsASokerBpShjHYkbAeAg6) · “i see no reason why we wouldn't support all of them” [Dec 25, 3:47 AM](https://leanlean.fillinger.xyz/#log-8pGW6QMwziGVbHZgWF1dZe) · “Start step 3” [Dec 25, 4:24 AM](https://leanlean.fillinger.xyz/#log-B9BcgCS4NS4Vnmp6X8PUEx)

#### The use-it-once check needs nothing written on functions

It works out by itself what a general function asks of its items, so Lean’s own list functions work on owned memory.

- **README:** layer 4
- **From:** “Yes, test that too” [Dec 25, 3:49 AM](https://leanlean.fillinger.xyz/#log-JaGeUh7RsPgR8PHzoLX9wB)

#### Forgotten memory goes back by itself

The compiler gives a block back when nobody uses it any more, also after an error.

- **Why:** I proposed it ([Dec 25, 3:45 AM](https://leanlean.fillinger.xyz/#log-GmnhQPL2hEyFREYfamwT13)), and Cole approved it with the work on new memory.
- **README:** layer 5, New memory
- **From:** “let's break that one down too. aren't linear types also a solution in this space?” [Dec 25, 3:44 AM](https://leanlean.fillinger.xyz/#log-9edb41Nsx6E1EtN5Eisn2q) · “Yes, do all three” [Dec 25, 8:16 PM](https://leanlean.fillinger.xyz/#log-Y2ekZLTFcVTSZBnyu9qLDD)

#### Byte order belongs to each chip

Whoever looks at a number’s bytes has to say which one comes first. Shared parts never assume an order.

- **Why:** Otherwise the same function could give different answers on different chips.
- **README:** layer 2
- **From:** “anything included that forces us to consider endiness?” [Dec 25, 7:28 PM](https://leanlean.fillinger.xyz/#log-6oAwQEKGofWLvSceaASPFe) · “cool makes sense” [Dec 25, 7:30 PM](https://leanlean.fillinger.xyz/#log-2HPsyGSUSzg1cTQm4E1SEG)

#### How values lie in memory is a part that can be swapped

A `Layout` says which bytes a value turns into, and the details matter only where something is loaded, stored or handed to Lean. Lean’s own layout is the first one.

- **Why:** It costs nothing while a program runs, and Lean changes its layout now and then.
- **Before:** Building Lean’s layout straight into the compiler.
- **README:** layer 5, Lists and types of your own
- **From:** “can the memory layout be an abstraction where the specifics only matter where they actually matter?” [Dec 26, 12:20 AM](https://leanlean.fillinger.xyz/#log-AUXrG4kzZzuy1eB8Y28SeA) · “Yes, start that way” [Dec 26, 12:21 AM](https://leanlean.fillinger.xyz/#log-NuFfzeZnPVsJ8Hvvfs8qEZ)

### Hardware

#### Kinds of hardware stay separate and share the memory rules

A core, a GPU and an AI chip each describe themselves in their own way. What they share is who may use which memory.

- **Before:** One tiny `Machine` with a list of abilities that each chip proves.
- **README:** layer 3
- **From:** “there's new types of hardware over time and ideally we'd be flexible enough to support that” [Dec 25, 2:43 AM](https://leanlean.fillinger.xyz/#log-SZ8ng5fB67MbZoqx9dkvwz) · “yeah i think that makes sense” [Dec 25, 2:47 AM](https://leanlean.fillinger.xyz/#log-8ZmauHZYiZMMUGPfJT3tFj)

#### The target is x86-64 Linux

`x86_64-unknown-linux-gnu`: an ordinary Intel or AMD chip running Linux.

- **Why:** Code runs on a real chip from the start, normal Lean can call it, and Lean’s C runtime can be replaced piece by piece. The price is that Linux joins the things to trust.
- **Before:** Bare 64-bit Arm, with a Raspberry Pi 4 as the likely board.
- **README:** layer 3 and the order of work
- **From:** “this is a much better target direction than trying to create a kernel or emulator” [Dec 25, 5:57 AM](https://leanlean.fillinger.xyz/#log-2PDEfwU8Pxxy2g9nPPk2CB) · “Yes, go with that” [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr)

#### After x86-64: Arm, WebAssembly, RISC-V and graphics chips, and the Mac

In that order. The Mac is a new system on a chip that we already have, so it goes by its own order: whole programs on Arm Linux first, then the Mac, so that Game of Life runs there. Anything else is far in the future.

- **Why:** I ordered the chips by how good the official description of each one is. The Mac waits for Arm Linux because its code is Arm code too. What’s different is macOS: it only starts a signed file, and it refuses one that doesn’t start through Apple’s loader. Apple’s loader and its library join the list of what we trust.
- **Before:** The same order without the Mac, and with RISC-V in front of WebAssembly until December 28.
- **State:** the Mac isn’t built yet, and neither are whole programs on Arm Linux. Only programs for x86-64 Linux are whole today. Functions as values, numbers of any size and `Int` were meant to come first, and they’re built.
- **README:** the order of work, number 10 and the end
- **From:** “Yes, put it on the map” [Dec 27, 4:50 AM](https://leanlean.fillinger.xyz/#log-GQWJMqjYXBBjDwMfnmEsCe) · “Merge 98” [Dec 27, 12:14 PM](https://leanlean.fillinger.xyz/#log-JdFtoo9RgVfd6GsCNWrnFr) · “Yes, add it” [Dec 25, 7:26 PM](https://leanlean.fillinger.xyz/#log-9jhibdLPTzVLxU5pTjh2Hj) · “yeah adding anything besides those will be far future work” [Dec 25, 7:26 PM](https://leanlean.fillinger.xyz/#log-55fYB7TB5w3itxbAzeJeoJ) · “it's got an nvidia gpu too for when we get there” [Dec 26, 9:42 PM](https://leanlean.fillinger.xyz/#log-8vpWJxwBR8u8D3EGbb7Kcg)

#### WebAssembly is a target now

LeanLean will compile to WebAssembly too, the code that runs in a browser. Then the Game of Life on the site is the compiled program itself. It’s planned as five pull requests, and x86-64 and Arm keep the code that they have.

- **Why:** It would be cool to have a real compiled program on the site. WebAssembly also keeps its code apart from its data and has smaller addresses, so it shows where our shared layers took something for granted.
- **Before:** WebAssembly came after RISC-V, and the site plays a recording.
- **State:** the first part is in main: a claim no longer assumes that code lies in the same memory as the data. The second one, a description of WebAssembly that’s compared with real browsers, is built and waits for Cole’s yes. For code in a browser you’d trust four more things: that description, the browser’s engine, the JavaScript around it, and that there’s enough room for calls ([Dec 28, 6:29 PM](https://leanlean.fillinger.xyz/#log-7BnLEseb893vx2pdczNJpH)).
- **README:** the end of the order of work, and [Code that isn’t in memory](../Snippets/Compiler.md#code-that-isnt-in-memory)
- **From:** “let’s add the wasm target too, would be cool to have the game of life thing on the site be an actual compiled artifact” [Dec 28, 10:22 AM](https://leanlean.fillinger.xyz/#log-Ni6LDmJ7KVyJHdnzzNkEWA) · “yes” [Dec 28, 1:30 PM](https://leanlean.fillinger.xyz/#log-9vpzYB5QV4QbNJQKcAScjY)

#### One chip at a time, with Arm a step behind

New features are settled on x86-64 first. Arm catches up once they’re merged and stable.

- **Why:** A changed idea then needs its proofs redone only once, and Arm shows early if an x86 habit slipped into the shared parts.
- **README:** the order of work
- **From:** “do you think we should implement two at the same time or stick to one at a time?” [Dec 25, 7:27 PM](https://leanlean.fillinger.xyz/#log-Vr2d8FCRELzefNCibY6Nam) · “you can add that to the plan” [Dec 25, 7:30 PM](https://leanlean.fillinger.xyz/#log-2HPsyGSUSzg1cTQm4E1SEG)

#### The hardware says how big an address is

`Buf` alone means 64 bits, and `Buf bits` means any size.

- **Why:** Changing it later would cost more.
- **Before:** Every address was 64 bits.
- **README:** layer 2
- **From:** “Yes, add it” [Dec 25, 7:26 PM](https://leanlean.fillinger.xyz/#log-9jhibdLPTzVLxU5pTjh2Hj) · “Yes, do all three” [Dec 25, 9:16 PM](https://leanlean.fillinger.xyz/#log-QRFx2bxPoQH8wafgjj6thY)

#### Running with no operating system is in scope

The goal is to compile Lean inside a small operating system that’s built for that purpose. Nothing starts now, and the order of the work on the compiler stays as it is.

- **Why:** It would be cool, and nothing would be left below our own code but the chip and what starts it.
- **Before:** It was moved to “maybe later” when the target became Linux: “a much better target direction than trying to create a kernel or emulator” [Dec 25, 5:57 AM](https://leanlean.fillinger.xyz/#log-2PDEfwU8Pxxy2g9nPPk2CB). A kernel for many programs at once is still for later.
- **State:** not built yet, and when it comes isn’t settled. As a first step I suggested one number, printed on a bare Arm computer in an emulator and proved from the first instruction until it switches off, after whole programs on Arm Linux ([Dec 27, 12:14 PM](https://leanlean.fillinger.xyz/#log-5ZWeSLWXn5c4Jq3rVNHo85)). That waits for Cole’s word.
- **README:** the order of work
- **From:** “running with no operating system should definitely be in scope since compiling lean within a small os built for the purpose of compiling lean would be cool” [Dec 27, 5:33 AM](https://leanlean.fillinger.xyz/#log-2xE1anjUemQPCTt8Q1VVrX) · “Merge 99” [Dec 27, 12:14 PM](https://leanlean.fillinger.xyz/#log-NjeRADfzHp8UK7Nv9WCpUY)

#### Compiled code runs on real chips in every pull request

GitHub runs it on x86-64 and on Arm. The build stops if a compiled test function never runs on a chip, unless a line says why.

- **Before:** Arm had only run in an emulator. Until December 28, 59 functions for x86-64 and 25 for Arm had never run, and nothing said so. All of them turned out right.
- **README:** Build it
- **From:** “once arm is actually runnable we should put that in ci as well” [Dec 25, 11:17 PM](https://leanlean.fillinger.xyz/#log-JGfpp3HcgE2g1zkMtLAMRt) · “Yes, merge both” [Dec 25, 11:46 PM](https://leanlean.fillinger.xyz/#log-Pu6yEDnUAGWRd9o3h7TQxL) · “Yes, after the merges” [Dec 28, 8:36 AM](https://leanlean.fillinger.xyz/#log-L3LbYmxiMUrY4x9NigLUbJ) · “Merge all six” [Dec 28, 3:00 PM](https://leanlean.fillinger.xyz/#log-9qhBs8ktsNp5h1kMwGttTv)

### Safe

#### Safe is the floor

If it builds, it’s safe. Nobody has to declare it.

- **Why:** A label that you have to add is one that someone forgets.
- **Before:** Cole’s first version, where a program declares that it’s memory safe.
- **README:** rule 4
- **From:** “a new program should be able to declare that it is MemorySafe” [Dec 25, 2:30 AM](https://leanlean.fillinger.xyz/#log-BFW5qPAv2nTsui7ArSkVha) · “yes exactly what i was thinking. basically limitless rust” [Dec 25, 2:36 AM](https://leanlean.fillinger.xyz/#log-7ZAqLDEJySdW6g2HrjaAxK)

#### What Safe means

A safe program touches only memory it was given, never uses memory after giving it back, and never does something that has no meaning.

- **Why:** It has to stop programs that do damage.
- **Before:** A looser first definition. Four harmful test programs got past it ([Dec 25, 4:06 AM](https://leanlean.fillinger.xyz/#log-Bw7X2mfCMuhVfyzvYMputj)).
- **README:** layer 4
- **From:** “yes exactly what i was thinking. basically limitless rust” [Dec 25, 2:36 AM](https://leanlean.fillinger.xyz/#log-7ZAqLDEJySdW6g2HrjaAxK)

#### A program that hangs is still safe

Safe means no damage. Lean’s `partial` marks what might not finish.

- **Why:** Servers are meant to run forever.
- **README:** layer 4
- **From:** “give me a pro/con breakdown on that one” [Dec 25, 3:41 AM](https://leanlean.fillinger.xyz/#log-Tuj6c9ofJLnkvqMLdXddhp) · “Yes, that works” [Dec 25, 3:42 AM](https://leanlean.fillinger.xyz/#log-3iMbXyDb1iww2MnmwwHh6n)

### The compiler

#### C only when you name it

Compiled functions can call each other and C. C is refused unless you name it, and then what you trust it to do is a condition of the claim.

- **Why:** C comes with no proof and can write anywhere.
- **README:** layer 5, Calling C
- **From:** “Calling C” [Dec 25, 5:54 AM](https://leanlean.fillinger.xyz/#log-CFX3HWdsTb2HXa6kaA4M34) · “Yes, go with that” [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr) · “Yes, do all three” [Dec 25, 12:16 PM](https://leanlean.fillinger.xyz/#log-MxL1R3QtX7HysFtSyxu4xo)

#### C stays a bridge, and only as much as the goal needs

Our compiler makes no C. A compiled function can call C as long as we haven’t replaced it, and at the goal there’s none left. Nothing more gets built around C until compiling Lean needs it. The hashes in Lean’s expressions and names, and the hash of a string, come from Lean’s own C for now.

- **Why:** Lean’s library calls about 900 functions in C, and they can’t all go at once. Cole doesn’t want to rewrite any of that yet.
- **Before:** I suggested our own formula for the hashes, written in Lean, so that no program needs that C ([Dec 28, 5:45 PM](https://leanlean.fillinger.xyz/#log-1F8dsVcnMkdxzdSijReQNT)).
- **State:** calling C is built. C that needs more stack than there is gets stopped now, where it could change other memory before. The hashes aren’t in main yet, and each claim will name the C function that it trusts.
- **README:** What you have to trust, number 6, and [Calling C](../Snippets/Compiler.md#calling-c)
- **From:** “why are we concerned with C?” [Dec 28, 1:32 PM](https://leanlean.fillinger.xyz/#log-Da6U35pbQfY8TkdddkQHb3) · “Yes” [Dec 28, 1:33 PM](https://leanlean.fillinger.xyz/#log-1UokkMdjstpd1tuPtLYcDK) · “leans c for now, i don’t want to rewrite any of that yet” [Dec 28, 6:09 PM](https://leanlean.fillinger.xyz/#log-BWggfVT2Bo4oK6neDQRVuy)

#### Choices, loops and several arguments

The claim says how much stack a function needs, also when that grows with the input.

- **README:** layer 5
- **From:** “Yes, do all three” [Dec 25, 12:16 PM](https://leanlean.fillinger.xyz/#log-MxL1R3QtX7HysFtSyxu4xo) · “Yes, do all three” [Dec 25, 6:37 PM](https://leanlean.fillinger.xyz/#log-JDtmkb8x24azgbmZ8fTp5s)

#### `while` and `partial` work, and the claim covers every call that ends

A function that nobody proved to end can be compiled too. Its claim is about every call that ends, and says nothing about a call that runs forever.

- **Why:** Lean allows such functions, and 18 of the ordinary programs use one. There’s nothing new to trust.
- **Before:** Loops had to end, and `while` and `partial` were refused. What we could promise about `partial` was open ([Dec 27, 4:00 PM](https://leanlean.fillinger.xyz/#log-FVMwPZzbQaBqKgpqX8zgqR)).
- **State:** being built, `while` loops first
- **README:** it still says that both are refused
- **From:** “Yes, both” [Dec 28, 2:48 PM](https://leanlean.fillinger.xyz/#log-KciEnXELqJt5EMJCegx5xq)

#### Decimal numbers use the chip’s own arithmetic

A `Float` in compiled code gives the same answer as in Lean, down to the last bit. `sin` and printing one stay calls to C that the claim names.

- **Why:** That’s what Lean does itself. You’d newly trust our description of about ten more instructions for each chip.
- **State:** not built yet
- **README:** not there yet
- **From:** “Yes, both” [Dec 28, 2:48 PM](https://leanlean.fillinger.xyz/#log-KciEnXELqJt5EMJCegx5xq)

#### Asking for memory shows in the type

A function that asks for memory says `New` in its type.

- **Why:** In Lean, two equal calls have equal answers, so without it two calls could get the same block.
- **README:** layer 5, New memory
- **From:** “Yes, do all three” [Dec 25, 8:16 PM](https://leanlean.fillinger.xyz/#log-Y2ekZLTFcVTSZBnyu9qLDD)

#### Multiply, divide and bits, with Lean’s answers

Dividing by zero gives 0, as in Lean, though an x86-64 chip would stop the program.

- **README:** layer 5
- **From:** “Number operations” [Dec 25, 10:28 PM](https://leanlean.fillinger.xyz/#log-7zHsandszEJB5jjN5NNqZb) · “Yes, merge it” [Dec 25, 11:21 PM](https://leanlean.fillinger.xyz/#log-P49yo3NdnXfR8mkSZ3spcN) · “Yes, merge both” [Dec 25, 11:46 PM](https://leanlean.fillinger.xyz/#log-Pu6yEDnUAGWRd9o3h7TQxL)

#### Lists, strings and big numbers come in five pieces

First reading lists and your own types, then making new ones, arrays and strings, big numbers, and functions as values.

- **State:** built, but for a few gaps: making a `ByteArray`, and powers, bits and text for `Int`. Going through a string letter by letter works, and so do numbers of any size, above and below zero. Functions can be handed over, kept, and made while the program runs. Next, our code and Lean’s own have to use the same memory, so that they can trade values both ways.
- **README:** the order of work
- **From:** “Yes, start the plan” [Dec 26, 12:02 AM](https://leanlean.fillinger.xyz/#log-EyGLsRSDe9RFgAFVoMsDYS) · “Yes, start that way” [Dec 26, 12:21 AM](https://leanlean.fillinger.xyz/#log-NuFfzeZnPVsJ8Hvvfs8qEZ) · “Yes, merge it” [Dec 26, 1:31 AM](https://leanlean.fillinger.xyz/#log-XL2bEZ53nmUFwoAkMcksjY) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba) · “Arrays and strings” [Dec 26, 5:00 PM](https://leanlean.fillinger.xyz/#log-USFYntKCEkCmdrPmHPrLqw) · “Merge both” [Dec 26, 7:29 PM](https://leanlean.fillinger.xyz/#log-M23qtCXmP8kHZiVowCtKQz) · “Merge 40” [Dec 26, 9:57 PM](https://leanlean.fillinger.xyz/#log-Mb8EjFFqcaTbCNj5StGzjW) · “Merge 47” [Dec 26, 10:59 PM](https://leanlean.fillinger.xyz/#log-Nxm96g5CwpENSpvBhQEGgE) · “Merge 61” [Dec 27, 7:58 AM](https://leanlean.fillinger.xyz/#log-UN7HQMgXauuPFvdYDteq8s) · “do the other merges you asked about too” [Dec 27, 9:52 AM](https://leanlean.fillinger.xyz/#log-ThjS5hpfmVDTqBvtsZvQij) · “Merge 100 and 106” [Dec 27, 1:45 PM](https://leanlean.fillinger.xyz/#log-JuvmCFRtRoAQEKJhU68hra) · “Merge 105” [Dec 27, 2:33 PM](https://leanlean.fillinger.xyz/#log-398USZ5CAAHL77437ySTpp)

#### Small and quick by default, any size when it’s needed or asked for

A function on numbers that compiles in registers stays small and quick, and its claim says that the numbers have to fit in 64 bits. One that can’t be done that way gets the version for any size by itself. With `compile_def twice at any size`, a small one gets that version too.

- **Why:** For `twice`, the small version is 7 bytes and the other one 5,853. Both are proved against the same Lean function, so they can’t disagree.
- **Before:** My suggestion to use the larger code only where a function was refused.
- **README:** layer 5, Which way a function goes
- **From:** “can we have both options or am i misunderstanding” [Dec 27, 5:58 AM](https://leanlean.fillinger.xyz/#log-Cmhi4DBk6EDpyeNv4rqbCJ) · “Yes, both” [Dec 27, 5:59 AM](https://leanlean.fillinger.xyz/#log-P6a5HkEpi4zJ5qDCLgEnzN) · “Merge 72 after 66” [Dec 27, 8:27 AM](https://leanlean.fillinger.xyz/#log-AeDx1FT44vJLxqYZnBECty)

#### `Int` has Lean’s sizes, not a limit of ours

A whole number that can be below zero may be as large as in Lean.

- **Why:** Cole asked if the first version’s limit was really how Lean works. It wasn’t.
- **Before:** Only numbers of up to 32 bits. A larger one stopped the function with an error, for about five hours.
- **README:** layer 5, Numbers below 0
- **From:** “is that limit really how lean functions?” [Dec 27, 7:59 AM](https://leanlean.fillinger.xyz/#log-GuVR6pAnTn9Nh8PpiNKzDb) · “Merge 100 and 106” [Dec 27, 1:45 PM](https://leanlean.fillinger.xyz/#log-JuvmCFRtRoAQEKJhU68hra)

#### Each function is in the machine code once

When functions call each other, each of them is in the code only one time, whoever calls it. A proof about a function holds wherever it stands. Functions that a program hands around as values still bring their own copies.

- **Why:** Every function carried a full copy of everything it calls, and Lean itself is thousands of functions that call each other. Adding two `Int`s went from about 40 KB to 9, and Game of Life from 61 KB to 19.
- **Before:** The copies. A smaller change would have left two of them when two functions are called side by side ([Dec 27, 1:49 PM](https://leanlean.fillinger.xyz/#log-Czi7mJSzJsxD6vaB1EYLRy)).
- **README:** layer 5, One function calls another
- **From:** “Build full sharing” [Dec 27, 1:50 PM](https://leanlean.fillinger.xyz/#log-5E4WwjDY5RWuBVcWT2p2c6) · “Yes” [Dec 27, 5:55 PM](https://leanlean.fillinger.xyz/#log-KmsmpMGfAoBV8aXbXv9LUV)

#### The compiler looks inside Lean’s own small functions

It reads the small functions of Lean’s library, like `compare` and `2 ^ n`, and compiles what’s in them. What gets built next goes by which of Lean’s own functions are refused, and why.

- **State:** built for a large part. Of 544 Lean functions that we try, 328 compile on main. Functions that decide a yes or no work, and ones that answer with a way to do something, like how to compare. So do numbers whose width is an argument, and structures that hold a piece of a string. Next come Lean’s own expressions and names, which most of Lean is built on, and a faster compiler, because many functions take too long.
- **README:** layer 5, What it can compile, and Functions that ask for a proof
- **From:** “Merge 74” [Dec 27, 12:49 PM](https://leanlean.fillinger.xyz/#log-5r5BPsAbqnfu6Q4ETMxrYX) · “Merge 105” [Dec 27, 2:33 PM](https://leanlean.fillinger.xyz/#log-398USZ5CAAHL77437ySTpp) · “Merge all seventeen” [Dec 28, 8:34 AM](https://leanlean.fillinger.xyz/#log-GFMmU6Y46SUXgfyRM3Z2g7) · “yes” [Dec 28, 1:30 PM](https://leanlean.fillinger.xyz/#log-9vpzYB5QV4QbNJQKcAScjY) · “Merge both” [Dec 28, 4:33 PM](https://leanlean.fillinger.xyz/#log-2rxr9K3NpjWoskD6yWDgTF)

#### A claim about `IO` says what the code reads and writes

If you put 5 in a reference and read it back, it’s proved that you get 5. That takes four rules of ours for done, read, write and new, and everybody has to trust them. They only cover a reference that no other thread can reach, and each claim has that as a condition.

- **Why:** Lean says nothing about what a reference does. The point is to prove that the answers are right, and not only that nothing breaks. Without the condition, the rules would be false as soon as there are threads. They’re a definition and not an axiom, so they can’t make anything false provable. The risk is that Lean’s real references do something else ([Dec 27, 5:52 PM](https://leanlean.fillinger.xyz/#log-43L9zzweDRHEft59LkS9Zb)).
- **State:** functions in `IO` that work something out, stop with an error, catch one or loop are built, and those need no rules. References are built too, and Cole said yes to them and the four rules with a 👍 ([Dec 27, 7:11 PM](https://leanlean.fillinger.xyz/#log-LSjcu7517b5gG8xGvaFsEe)). A claim also says how much memory is enough. If a function gets something to do from outside, its claim says what it answers, and not how often or in which order it did that thing.
- **README:** layer 5, Functions that work with references, and What you have to trust, number 8
- **From:** “Start IO” [Dec 27, 12:18 PM](https://leanlean.fillinger.xyz/#log-9RDJx5YWHWbzwaq6J6nm9B) · “Reads and writes” [Dec 27, 2:43 PM](https://leanlean.fillinger.xyz/#log-HW1sx2TNXgfBrYwJNcGbMi) · “won't that have have complications once we get to multicore” [Dec 27, 2:44 PM](https://leanlean.fillinger.xyz/#log-TcNtCjej1QGow7iFKcTU8R) · “Merge 104” [Dec 27, 3:24 PM](https://leanlean.fillinger.xyz/#log-QEUEHutjaYa4rfXMznNufg) · “Start all five” [Dec 27, 8:37 PM](https://leanlean.fillinger.xyz/#log-SPqQ6k4nZodmK6QGCofQQ9)

#### A word `make` for values that may not fit in memory

`make` says “work this out now, and tell me if there’s no room”.

- **Why:** To Lean, a normal function always gives an answer, so there’s nothing to catch when a list doesn’t fit ([Dec 26, 12:17 AM](https://leanlean.fillinger.xyz/#log-68ab77WuqG3msiWutdAT95)).
- **README:** layer 5, Making values and cleaning up
- **From:** “Yes, start that way” [Dec 26, 12:21 AM](https://leanlean.fillinger.xyz/#log-NuFfzeZnPVsJ8Hvvfs8qEZ) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba)

#### Constants go straight into the instructions

The compiler writes a constant into the instruction that uses it, if it fits. Multiplying or dividing by a power of two becomes moving bits.

- **Why:** Before, every constant went in a register first, which is one more instruction each time.
- **Result:** Changing a list that nobody else has is about a third faster, and faster than Lean’s own code. I expected it to fix the slow copying of a shared list too, and I was wrong: another part is what’s slow there ([Dec 26, 6:00 PM](https://leanlean.fillinger.xyz/#log-EYukiLTfSYYDgL94giuUfz)).
- **README:** layer 5
- **From:** “can we work on both concurrently?” [Dec 26, 5:01 PM](https://leanlean.fillinger.xyz/#log-FkVGLeDR9HLFSUxxRHgtkk) · “Merge 30” [Dec 26, 6:04 PM](https://leanlean.fillinger.xyz/#log-AN4swgisrNmH8DMyxmNFZg)

#### A tiny whole program now, not after the lists

A 759-byte Linux file that prints a number, proved from its first instruction to its last.

- **Why:** Its hard parts are separate from the lists, and it’s the first proof that deals with the outside world.
- **README:** layer 6
- **From:** “Yes, start on it” [Dec 26, 1:39 AM](https://leanlean.fillinger.xyz/#log-Qr1WJu11YPtW9dDMCaBzcb) · “is it worth it to start it now or after we've built more pieces” [Dec 26, 1:40 AM](https://leanlean.fillinger.xyz/#log-8uhojFFPnDEthPN1W7fe4r) · “Merge it” [Dec 26, 2:19 AM](https://leanlean.fillinger.xyz/#log-DVw7Y6DECsqcxW43ocVZsz)

#### The example program becomes Conway’s Game of Life

A whole program that draws the game as it moves, with a proof that every picture follows the rules. It took the place of the one that prints a number, which is still there as a test.

- **Why:** Cole wants something cooler. I suggested a Sudoku solver, because its proof would say more.
- **State:** built. On the site it’s a recording until LeanLean can compile it [to WebAssembly](#webassembly-is-a-target-now).
- **README:** the top of the README, and layer 6
- **From:** “we at a good point to update our example program to something a little cooler” [Dec 26, 9:54 PM](https://leanlean.fillinger.xyz/#log-FBXCnowawkz5QRiCoyBGfm) · “Game of Life” [Dec 26, 9:55 PM](https://leanlean.fillinger.xyz/#log-BEHk1Mgfa8Jn87mHZVxbUP) · “Merge 52” [Dec 27, 12:19 AM](https://leanlean.fillinger.xyz/#log-M2ygoHHS5ZFnEFhqbSWY1R)

#### The normal build leaves Game of Life out

It gets built and checked when one of its own files changes, and once a day if anything else has.

- **Why:** It’s only a demo, and it cost every build about 3 minutes. The site says that its proof is checked, so it can’t go unchecked for long.
- **Before:** Every build made it again.
- **README:** Play the demo
- **From:** “make sure we aren’t rebuilding game of life each build, it’s just a demo” [Dec 27, 7:25 AM](https://leanlean.fillinger.xyz/#log-PD2veTfvGiGDNwMPo6ChGE) · “Yes, with daily check” [Dec 27, 10:28 AM](https://leanlean.fillinger.xyz/#log-VZfPc5ivP5ZhihXwJNo42t)

### Errors and trust

#### A failure you can notice is an ordinary error

Running out of memory, a disk that can’t read and a device that’s gone all give an error that a program can handle.

- **Before:** A program had to end when memory ran out.
- **README:** rule 9
- **From:** “memory should be handled like anything else, oom is an error which is recoverable” [Dec 25, 6:40 PM](https://leanlean.fillinger.xyz/#log-EQonfiXxVAkCKG273Yv9SG) · “hmm should we consider broken hardware?” [Dec 25, 7:19 PM](https://leanlean.fillinger.xyz/#log-VMsjxeh8Y9TyZpWXWeTT5t) · “Yes, add both” [Dec 25, 7:20 PM](https://leanlean.fillinger.xyz/#log-GLQJ2Bd2DmjzpktsQuVMQW)

#### A lint for quiet defaults

It warns when a function can quietly fall back to a default, for example through `xs[i]!`. Normally it covers only your own code, and a switch makes it cover everything you call. Another switch, for a whole project, makes its warnings errors. The compiler itself doesn’t refuse such a function: it compiles what Lean does, and leaves the rest to the project.

- **Why:** It’s small, changes no compiler and breaks nobody’s code.
- **Before:** Four other ideas from the same hour: a strict setting, a stricter language on top of Lean, a strict `compile_def`, and changing Lean’s own compiler. After that the compiler refused answers like `xs[i]!` on an array, whatever the project said, until December 28.
- **State:** the lint and both switches are in main. The change to the compiler is built, has passed its checks and waits for Cole’s yes.
- **README:** layer 4, When something goes wrong
- **From:** “couldn't we just add a lint or something?” [Dec 26, 1:54 AM](https://leanlean.fillinger.xyz/#log-5p9LspggABhkmoNDh8bj95) · “Yes, add the lint” [Dec 26, 1:55 AM](https://leanlean.fillinger.xyz/#log-73LWp3BpcTUwuLVM8JkMVz) · “the option of having it only apply to our code or apply to everything” [Dec 26, 2:13 AM](https://leanlean.fillinger.xyz/#log-VvgH4eMxU33uxX4YcXRHTL) · “merge for now” [Dec 26, 2:37 AM](https://leanlean.fillinger.xyz/#log-JG31GEZa7GAAv68CThHnJu) · “2 should be a project config kinda thing? i thought we just made it a lint” [Dec 28, 2:47 PM](https://leanlean.fillinger.xyz/#log-2Mu6kjSsyYgUuyB35BVv88)

#### Warn about answers that are made up without a `!`

The lint also warns about five kinds of functions that make up an answer: a letter that nobody picked, like `"".front`, which is `'A'`, a subtraction that stops at 0, a division by 0, “not found” as a number, like `[10, 20].idxOf 99`, which is 2, and since December 28 a shift that’s too far, like `x >>> 70` on a `UInt64`, which quietly becomes `x >>> 6`. The first kind always gets a warning. The others get one only where Lean can’t show that the odd case is impossible, and a search gets none if somebody checks its answer.

- **Why:** A proof about such a function never mentions the made-up answer.
- **Before:** A warning about every `-`, which would be too noisy ([Dec 26, 2:34 AM](https://leanlean.fillinger.xyz/#log-W4KTPUG3zcyCx1v14zwdUm)).
- **README:** layer 4, When something goes wrong
- **From:** “this category feels footguny from a correctness standpoint” [Dec 26, 2:38 AM](https://leanlean.fillinger.xyz/#log-X7vwLNc46itPtVVsbssc9J) · “yes” [Dec 26, 3:03 AM](https://leanlean.fillinger.xyz/#log-81WYvaQJi9SojSsdE4QCnc) · “Merge 19, then add it” [Dec 26, 3:40 AM](https://leanlean.fillinger.xyz/#log-6jCncJsMiiKHtBDRnR9rLp) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba) · “Start both” [Dec 27, 8:42 PM](https://leanlean.fillinger.xyz/#log-6XJK4zpne78DQAs2G577wu)

#### The build catches faked proofs

It checks every file, runs Lean’s separate checker over every proof, and allows only Lean’s three axioms. A pull request starts from what `main` has built, so it checks only what changed. One that changes only text or the site skips the proofs. `main` itself checks every proof from nothing after a merge, and then another computer, where none of our files has ever run, checks them once more.

- **Why:** None of our proofs cheated, but the build had three gaps. A fourth one turned up on December 28: a file could fool the check while it was being built, and a planted 2 + 2 = 5 got through ([Dec 28, 1:48 PM](https://leanlean.fillinger.xyz/#log-U7LTRWHWaPVH9m6KwbowAH)).
- **Result:** On December 27, a full build went from 38 minutes to 18 on the same computer, and every proof is still checked twice ([Dec 27, 9:48 AM](https://leanlean.fillinger.xyz/#log-FdqRWEH61XfakdBNF3Fa4j)).
- **README:** Build it
- **From:** “any of our foundational proofs using that to cheat?” [Dec 25, 8:55 PM](https://leanlean.fillinger.xyz/#log-5yZGZF5o3vEr8FCDsxcdvw) · “Yes, close them” [Dec 25, 9:07 PM](https://leanlean.fillinger.xyz/#log-4WsKWFnDR2ieWvK864Nnwx) · “Yes, merge it” [Dec 25, 9:50 PM](https://leanlean.fillinger.xyz/#log-8XAFFp1GeSxuRPZFe2nG7n) · “yes” [Dec 26, 10:25 PM](https://leanlean.fillinger.xyz/#log-MQGf4VtN8A3LVvjWZjftMp) · “Merge 44 and 45” [Dec 26, 10:26 PM](https://leanlean.fillinger.xyz/#log-3TyA1wNUtANLdn2WxkZiYi) · “Merge 49” [Dec 26, 11:59 PM](https://leanlean.fillinger.xyz/#log-8Tq4PiMkCPThsp3Ttqndzr) · “can’t we create a rule to skip ci if there weren’t any relevant changes” [Dec 27, 7:18 AM](https://leanlean.fillinger.xyz/#log-RaxuujAQtN3vmfCXGFcNu1) · “Merge 79” [Dec 27, 8:07 AM](https://leanlean.fillinger.xyz/#log-5DSSNRFC22L1UHqQtYvUCG) · “Merge 87, close 83” [Dec 27, 9:51 AM](https://leanlean.fillinger.xyz/#log-WkoNjKYrkq9NnhgMbPkguw) · “Merge #150” [Dec 28, 1:51 PM](https://leanlean.fillinger.xyz/#log-PXhsNiW7Xnpgc16g4TKFnp). Cole’s yes to starting on the cache was in another chat.

#### No made-up answers unless the name says so

If you want math that wraps around, stops at the biggest number or says `none`, the name says that: `wrappingAdd`, `saturatingAdd`, `checkedAdd`. The same goes for things like `zipShortest` and `setIfInBounds`. A plain `+` that Lean can’t show to fit gets a warning. In a strict mode, which is off unless you turn it on, it’s an error. Our own code is in it, and a test fails if a claim is built on a made-up answer with no reason next to it. Only the compiler files that no claim is built from are left out. The first example in the README is `x.wrappingAdd x` now.

- **Why:** An answer that nobody asked for looks just like a real one. What `+` does can’t change, because that would break every Lean program.
- **Before:** Leaving wrapping and cut-off lists out of the lint, since people often want those ([Dec 26, 2:48 AM](https://leanlean.fillinger.xyz/#log-Goj2mwMmRAknSDVL5YsSur)). A stricter mode had been “something for later” ([Dec 26, 1:54 AM](https://leanlean.fillinger.xyz/#log-ComaHpT5BzeXqCE6zK2tTc)).
- **README:** rule 10, and layer 4, No made-up answers
- **From:** “i kinda feel like default values are evil. when we want that behavior (like wrapping) we should be explicit about it” [Dec 26, 3:51 AM](https://leanlean.fillinger.xyz/#log-1MCdgqimzKSGqPXiMQBqJq) · “yes” [Dec 26, 3:53 AM](https://leanlean.fillinger.xyz/#log-QuqtXNcWKTVBMV8Wg4tLAU) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba) · “Merge both” [Dec 26, 5:54 PM](https://leanlean.fillinger.xyz/#log-CTpLHxUwsvjo3qfMmUTFjc) · “Merge both” [Dec 26, 7:29 PM](https://leanlean.fillinger.xyz/#log-M23qtCXmP8kHZiVowCtKQz)

#### Refinement types that are easy to use

A type with a rule attached, like “a price that’s no more than what was paid”. Lean has them already. What’s new in LeanLean is a short way to write the rule, and `known`, which looks for the proof, for example in an `if _ : …` around the call. There are two ways to write a rule: next to the value, with `by known`, or in the type, where it gets a name.

- **Why:** With the rule in the type, a wrong value is an error before the program runs, and nothing gets made up. The rule is gone once it’s compiled, so it costs nothing.
- **Before:** An `if` and a call that did this without the `_ :` and without `by known`. That changed how Lean reads code, so it came out again ([Dec 26, 5:45 PM](https://leanlean.fillinger.xyz/#log-B4TgTZkjpMsmDB9e7uwMgb)).
- **README:** layer 4, Rules for values
- **From:** “can we do refinement types? that sounds like another useful tool for correctness” [Dec 26, 3:41 AM](https://leanlean.fillinger.xyz/#log-2WgTfTBWZyVKvDEZkN7ATj) · “Yes, after that one” [Dec 26, 3:43 AM](https://leanlean.fillinger.xyz/#log-HX7Sg72Vat1ZevHbLT27ra) · “Both” [Dec 26, 4:29 PM](https://leanlean.fillinger.xyz/#log-8F9AtnU32BizBsSXHLvggy) · “Merge 26” [Dec 26, 5:32 PM](https://leanlean.fillinger.xyz/#log-7bnBSXTeAFHCxBFPS5D3WB)

#### Look for claims that rest on made-up answers

A search through every definition under our main claims, for places where a number wraps around, stops at zero or gets a default. Lean checks that a proof proves its claim, but not that the claim says what we meant.

- **Why:** A sum that wraps around can make something “fit” that doesn’t.
- **Result:** No claim of ours turned out to cheat, but three gaps could have let a later one through ([Dec 26, 3:29 AM](https://leanlean.fillinger.xyz/#log-XBpLtwiLdDZEmpggKkNUb3)). They’re closed. The biggest change is a law for `Passed`: what’s in the registers and in memory stands for one value at most.
- **README:** layer 5
- **From:** “we should check that none of our proofs are cheating somehow by doing something like this” [Dec 26, 2:40 AM](https://leanlean.fillinger.xyz/#log-PJkACsb6LuLDkuxAEQzhpq) · “Merge 20” [Dec 26, 3:32 AM](https://leanlean.fillinger.xyz/#log-YHTGhCQdUr5k346GUc9ZQB)

#### Three reviews, every day

A fresh reviewer each looks at three questions. Does every claim and definition say what it’s there for? Is anything less proved or tested than it looks? What do we count on without saying so, also from one layer to the next? They read what was merged since the last time and one older part of `main`. The plain English next to the proofs is a guide for them. I check what they find, and only new problems come to Cole.

- **Why:** Lean checks that a proof proves its claim, and nobody but a reader can see if the claim says enough. The first three reviews, on the evening of December 27, found claims that promised too little and ways to get a wrong answer without a warning, and no faked proof.
- **Before:** Cheating rounds before December 25, then one check for made-up answers. Whether the rounds come back was open.
- **State:** set up. The first daily one ran on December 28.
- **README:** not there. It’s about how we work.
- **From:** “feels about time to start a new task to review everything for cheating” [Dec 27, 8:14 PM](https://leanlean.fillinger.xyz/#log-Ac3KAyZUsajGNtV8zaXefm) · “also do a review that our claims and definitions are aligned what their purpose is/should be” [Dec 27, 8:16 PM](https://leanlean.fillinger.xyz/#log-Cb2oKVE4EwmeZwuNjVgAD5) · “might be able to lean on the work we've been doing with the plain english step by step proofs” [Dec 27, 8:17 PM](https://leanlean.fillinger.xyz/#log-2byb58PTWo3oEHj8oJt9sb) · “start another reviewer looking for hidden assumptions” [Dec 27, 8:51 PM](https://leanlean.fillinger.xyz/#log-YKEt3AfBuHmhj67yzQziQY) · “i mean also at the abstraction levels” [Dec 27, 8:52 PM](https://leanlean.fillinger.xyz/#log-7knttvZcHCW2bpgMdcSzAF) · “setup a daily review for all the types of review we did which led to these fixes” [Dec 28, 9:39 AM](https://leanlean.fillinger.xyz/#log-PMHANBSoReGgX47rxev9C6)

#### The claims rule out more bad code

Code that loses memory can’t meet a claim any more, and neither can code with references that says “out of memory” for no reason. Normal Lean programs get only the bytes that were proved, and code that could hide a big number or read the wrong place is refused.

- **Why:** The reviews found bad code that met our claims, and a few ways to get a wrong answer without a warning when normal Lean calls our code. The claim is what people go by, so it has to rule such code out.
- **State:** in main. A few things are still open and written down, like a reference that leads to itself, and what a claim says about how often something was done.
- **README:** What you have to trust, numbers 5 to 9, and [Making values and cleaning up](../Snippets/Compiler.md#making-values-and-cleaning-up)
- **From:** “Start all five” [Dec 27, 8:37 PM](https://leanlean.fillinger.xyz/#log-SPqQ6k4nZodmK6QGCofQQ9) · “Start both” [Dec 27, 8:42 PM](https://leanlean.fillinger.xyz/#log-6XJK4zpne78DQAs2G577wu) · “Merge all seventeen” [Dec 28, 8:34 AM](https://leanlean.fillinger.xyz/#log-GFMmU6Y46SUXgfyRM3Z2g7) · “Yes, after the merges” [Dec 28, 8:36 AM](https://leanlean.fillinger.xyz/#log-L3LbYmxiMUrY4x9NigLUbJ) · “Merge all six” [Dec 28, 3:00 PM](https://leanlean.fillinger.xyz/#log-9qhBs8ktsNp5h1kMwGttTv)

#### A merge doesn’t wait for the checks

We test a pull request before it goes in, and Cole says yes. GitHub’s checks still run, but nothing waits for them. What counts is the check of `main` right after the merge. If that one fails, an issue opens on GitHub by itself, and it closes once `main` passes again. The site shows only proofs that `main`’s check has passed.

- **Why:** We test everything before a merge already. The checks took up to 48 minutes, and a merge could make the others start over. The block can come back later.
- **Before:** “A failed build blocks the merge”: nothing got into `main` until GitHub’s build had passed (“yes to the block too” [Dec 25, 11:18 PM](https://leanlean.fillinger.xyz/#log-V6DHRGw34jcohGWwwj5RTp)). Earlier on December 27, the run on a real Arm chip was going to stop blocking, but the rest wasn’t (“can we have the arm checks be non-blocking for the merge, at least for now” [Dec 27, 8:02 AM](https://leanlean.fillinger.xyz/#log-F5vkgUC5feLbbQ65CHBhQJ)).
- **README:** Build it
- **From:** “let's just remove the merge into main ci build gate entirely, we are already testing and we can always add it back later” [Dec 27, 12:36 PM](https://leanlean.fillinger.xyz/#log-Qrbe6BLXF22ZiUAzKZrf4x) · “They're off” [Dec 27, 12:37 PM](https://leanlean.fillinger.xyz/#log-Syu9KrVFvpbSgXhtRMGLsA) · “Yes, both” [Dec 27, 12:54 PM](https://leanlean.fillinger.xyz/#log-7HYtp3QkAM5raZC8WnNQ2C) · “Merge 102” [Dec 27, 12:56 PM](https://leanlean.fillinger.xyz/#log-4znpW4ux4e3oZrXsqN7oPT)

#### `main` gets built on Cole’s own server

The big check of `main` runs on a server of Cole’s when it’s free, and otherwise on GitHub’s computers. Only our own branches ever run there, never a pull request from a stranger.

- **Why:** It takes 16 to 17 minutes there with every proof checked, and about 50 on GitHub ([Dec 28, 10:38 AM](https://leanlean.fillinger.xyz/#log-XWPdKZF1BhbGZXaRCbNDCi)). The repo is public, so a stranger’s code must not get there.
- **Before:** Everything ran on GitHub’s computers. On December 26 I’d have left the server out for now.
- **State:** in use since December 27, and with more memory and CPUs since December 28
- **README:** Build it
- **From:** “we'd make it use our runner only for our pr's and main” [Dec 26, 9:41 PM](https://leanlean.fillinger.xyz/#log-VprCccuU4i4GgdLxTDxii5) · “make the build server in the cluster top priority along with the dev loop investigation” [Dec 27, 7:59 AM](https://leanlean.fillinger.xyz/#log-EubCKZ2MY9e3MJfBAd57XA) · “Merge 103” [Dec 27, 1:33 PM](https://leanlean.fillinger.xyz/#log-EJmbsQ8NW3hpA33tk6gmpr) · “yes to both” [Dec 27, 5:50 PM](https://leanlean.fillinger.xyz/#log-Rqv9269uFBUyqaJHKoyVXm) · “Merge 126” [Dec 27, 7:40 PM](https://leanlean.fillinger.xyz/#log-Ge14SbNatVUhgDuKtByHUv) · “yeah bump up the memory on our runner however much we can tbh” [Dec 27, 8:36 PM](https://leanlean.fillinger.xyz/#log-CwqMYvt3U7ejGRkdspa6kJ) · “vcpu too” [Dec 27, 8:36 PM](https://leanlean.fillinger.xyz/#log-Hw3hmrqsQspz1UqMcZR4p9) · “using private compute resources is a normal thing” [Dec 28, 10:41 AM](https://leanlean.fillinger.xyz/#log-ACE7vsXZoqgtNPt28YSCFE)

#### Writing a program to the disk is something to trust

The proof is about a list of bytes in Lean. That they get to the disk as they are is on the README’s list of what you have to trust.

- **README:** What you have to trust, number 4
- **From:** “Merge 93 and 91” [Dec 27, 10:41 AM](https://leanlean.fillinger.xyz/#log-CavLDZjHtVKU2QJCA9qQ1W)

### Programs and what they may reach

#### A program reaches only what it’s handed

The default is nothing. Whoever starts a program decides what it gets, and can’t hand over more than they have.

- **Why:** If a program picks its own limits, a bad one picks everything.
- **Before:** My first version, where a program asks for less and plain `IO` means “handed everything” ([Dec 25, 3:11 AM](https://leanlean.fillinger.xyz/#log-Dv6pwkYxZb2ghYKao1MKMq)).
- **State:** not built yet
- **README:** rule 5 and layer 6
- **From:** “the only part that rubs me the wrong way is the asking to run at lower perms/caps vs being limited to running with lower perms/caps” [Dec 25, 3:15 AM](https://leanlean.fillinger.xyz/#log-8868wkm8DuHAAj6oCm4ZpS) · “Yes, that's it” [Dec 25, 3:16 AM](https://leanlean.fillinger.xyz/#log-9eQvvYBP3DJJXxb4k5PVn7)

### The repo, the design and the site

#### A new repo, with the old one kept

LeanLean started empty. The old `troth` repo stays as it was, to copy proofs from.

- **Before:** “Reset the old one”, two minutes before ([Dec 25, 2:58 AM](https://leanlean.fillinger.xyz/#log-94QRWiziJ7GwYqyo384Lc8)).
- **README:** From the old repo
- **From:** “now that we are actually on the same page regarding what we're trying to build” [Dec 25, 2:56 AM](https://leanlean.fillinger.xyz/#log-AfCTsGd1tEqxw5ssYBM3AG) · “nah nvm just make a new repo called leanlean” [Dec 25, 2:59 AM](https://leanlean.fillinger.xyz/#log-58EF5yQWmBfPgu96mDMe4h)

#### Public, under Apache 2.0

Anyone can read it and reuse it.

- **Why:** It’s the license that Lean uses.
- **README:** License
- **From:** “i made the repo public” [Dec 25, 11:17 PM](https://leanlean.fillinger.xyz/#log-KcuxQ37Z3PVr9FBKssAeLQ) · “Yes, add it” [Dec 25, 11:18 PM](https://leanlean.fillinger.xyz/#log-SSR4QZjiM3fkKnhVB6B1xe)

#### The README is the design

The README has what LeanLean is, the first example, how to build it, the rules and what you have to trust. The chapters on layers 2 to 6 are in `Snippets/`, with all the definitions, their math and their English. A check compares the Lean in them with the code once a day. Nothing waits for it, and it opens an issue if something doesn’t fit.

- **Why:** The README got about a quarter as long, which is easier for somebody who sees LeanLean for the first time. And changing its text no longer sets off every check or holds back the site.
- **Before:** One document with all the definitions, compared with the code in every build. Before that, a separate design page, and my idea of three tabs.
- **README:** the layers, and Where everything is
- **From:** “Keep it as one” [Dec 25, 9:19 PM](https://leanlean.fillinger.xyz/#log-AFJvBCRSDRQchhrSrvQgsT) · “this document and should just be the readme” [Dec 25, 9:19 PM](https://leanlean.fillinger.xyz/#log-NLwh1R5rjrnHN55NutfNX1) · “Yes, merge it” [Dec 25, 9:35 PM](https://leanlean.fillinger.xyz/#log-MixvuWKQpNq1BZ19r4FSwn) · “could just have a snippets thing that we embed in the readme or just link to” [Dec 27, 3:29 PM](https://leanlean.fillinger.xyz/#log-PQ197GuTxG4axDzbZwjLop) · “put them in snippets/ and don't block on them, just make it a daily check if changed” [Dec 27, 3:30 PM](https://leanlean.fillinger.xyz/#log-FjTCwsjufhHaN7VyL58Enq) · “Move the chapters” [Dec 27, 3:35 PM](https://leanlean.fillinger.xyz/#log-JdE9C7oiy5AVDjYAXrLm7J) · “Yes” [Dec 27, 4:54 PM](https://leanlean.fillinger.xyz/#log-H9TsqJHxpxv7JLwwhNhfW5)

#### A map of what’s built and what you have to trust

It shows what’s there, as one graph that folds, in two halves with a wide orange border between them. On one side is what’s built, and on the other what it depends on without a proof. Only the library’s own code is on it: no plans, no tests, no examples and no Game of Life. Each node opens to its definition, math, plain English and purpose, and says how our goal needs it. A button makes the note wide. Each proof has a walkthrough in plain English, step by step, and names from Lean sit in boxes that say what they mean.

It fills the whole window, like a board that you drag and zoom, and opens with everything in view. On a phone it opens as a list. It runs as WebAssembly on a canvas, and the graphics chip keeps what’s drawn already. The links between built parts come from Lean, and the page loads the newest graph when you open it.

- **Why:** It should be obvious what’s built and what isn’t proved. A link from Lean can’t claim a connection that the code doesn’t have.
- **Before:** Until December 27 it also showed what was in progress, in scope and out of scope. At first it was a part of the page with its own scroll bars, made of HTML.
- **README:** not there. `site/README.md` has it.
- **From:** “showing what we've built, what's in-progress, what is currently in-scope, and what is out of scope” [Dec 26, 1:58 AM](https://leanlean.fillinger.xyz/#log-RbNE3AQ91vXDMWES1BErNt) · “it's important that this artifact is kept up to date” [Dec 26, 1:59 AM](https://leanlean.fillinger.xyz/#log-83aUHkyjjSyKQDFqXnUCW2) · “foldable grouping from abstraction -> impl/sub-abstraction as a graph” [Dec 26, 2:02 AM](https://leanlean.fillinger.xyz/#log-8xZF6GhUoT4jjW5TasQS2G) · “click on the node to see it's definition+math-notation+plain-english+purpose” [Dec 26, 2:03 AM](https://leanlean.fillinger.xyz/#log-EyaYqb7QMZzGDrCkU7i1My) · “Yes, links from Lean” [Dec 26, 2:06 AM](https://leanlean.fillinger.xyz/#log-XtX7cLVzdEfQKyLjpLfwv4) · “this is basically just a dag” [Dec 26, 2:07 AM](https://leanlean.fillinger.xyz/#log-6WcCrnvfoV7ieeFjk7TgKm) · “it should track wherever main is at when the page is loaded” [Dec 26, 2:10 AM](https://leanlean.fillinger.xyz/#log-3ubsnqN4ZUYXPheMHCQ6sU) · “the map thing on the site should be more of a wasm canvas app that takes the full screen” [Dec 26, 9:21 PM](https://leanlean.fillinger.xyz/#log-EP3X92qEByMFpUrYaozTh9) · “Merge it” [Dec 26, 9:50 PM](https://leanlean.fillinger.xyz/#log-A17c5GwHJvy1GxXu8eVK9U) · “Start larger” [Dec 26, 10:23 PM](https://leanlean.fillinger.xyz/#log-PYrxyoV7FKetjY5UKNwoZ6) · “performance of the map is kinda awful, is webgl or whatever the games do be a better option?” [Dec 26, 11:10 PM](https://leanlean.fillinger.xyz/#log-VT2bKAreCaTs6nya8gouHa) · “Merge 51” [Dec 26, 11:43 PM](https://leanlean.fillinger.xyz/#log-XdTpGGYPcwA27AjQhKvQJ1) · “feels like your rendering all nodes including the hidden ones even in a non-visible way” [Dec 27, 12:48 AM](https://leanlean.fillinger.xyz/#log-2v488WpxdAxziD95hMCARE) · “Merge 58” [Dec 27, 12:58 AM](https://leanlean.fillinger.xyz/#log-MPUd35QhJtKxWrSfQ29nFh) · “a button to toggle between "wide" and not wide” [Dec 27, 5:43 AM](https://leanlean.fillinger.xyz/#log-W1c4motxwS5bxynscxfgVf) · “the map shouldn’t show our non-library code” [Dec 27, 6:19 AM](https://leanlean.fillinger.xyz/#log-8XHwT8SUgeUioyfCDDwFWe) · “make sure the examples and shit aren’t in the map either” [Dec 27, 6:20 AM](https://leanlean.fillinger.xyz/#log-EWd4QKXUYQcWh3vU6RnxF9) · “just what’s there and show the trust boundaries too, should be obvious what those are” [Dec 27, 6:50 AM](https://leanlean.fillinger.xyz/#log-Njrk3aTergkSSUkBCUMhbR) · “that way we can explore what we’ve built and what we’re depending on that isn’t proved” [Dec 27, 6:50 AM](https://leanlean.fillinger.xyz/#log-WZYFt84ZgrhfbHLEkKojkD) · “show the list view by default on mobile” [Dec 27, 7:40 AM](https://leanlean.fillinger.xyz/#log-58eekzTKsrkdZzb3Kdkfbp) · “Merge it” [Dec 27, 7:47 AM](https://leanlean.fillinger.xyz/#log-M8Gxp7KJtj1NB8K3atxTdi) · “the map on the site should start at the see all zoom” [Dec 27, 10:52 AM](https://leanlean.fillinger.xyz/#log-YawduH5jgKqZebbyX5wirL) · “a english logic walkthrough of the proof step by step” [Dec 27, 2:41 PM](https://leanlean.fillinger.xyz/#log-Wdt8j1zV5Tepz7bQn1a7zG) · “it's very subtle when it's a thing rather than just a normal english word” [Dec 27, 2:54 PM](https://leanlean.fillinger.xyz/#log-K6A5fL457Gh8u55bnFz98L) · “beautiful, yes” [Dec 27, 3:05 PM](https://leanlean.fillinger.xyz/#log-LGSkdxkneuxwUPWxdKLjQN) · “test functions like that shouldn't be on the map tbh” [Dec 27, 5:05 PM](https://leanlean.fillinger.xyz/#log-JD64hZNSx2ipTqGwyEHhkp) · “Yes” [Dec 27, 5:14 PM](https://leanlean.fillinger.xyz/#log-VtYbEdE7MvtsNFAzsxk3ct) · “in addition to purpose we should add how that purpose is needed for our goal” [Dec 27, 8:47 PM](https://leanlean.fillinger.xyz/#log-3uC8P4gn32JX7Jq5qMFKAo)

#### An explorer for the compiled code

Every function that we’ve compiled has a page with its Lean, its x86-64 and Arm code and its proved claim. Where Lean can tell which part of the function an instruction comes from, the two have the same color. The map’s notes for a function stand under its code, from the same source.

- **Why:** Cole wanted something like Godbolt, the site that shows what compilers make of your code.
- **State:** built. Typing in your own code has to wait until LeanLean can compile Lean, and for WebAssembly.
- **README:** not there. `site/README.md` has it.
- **From:** “something that would be fun to add would be a godbolt like explorer” [Dec 27, 12:50 PM](https://leanlean.fillinger.xyz/#log-N7qycKy9Ba7DdeqcvDRxEK) · “Merge 100 and 106” [Dec 27, 1:45 PM](https://leanlean.fillinger.xyz/#log-JuvmCFRtRoAQEKJhU68hra) · “scroll currently gets captured by the code boxes” [Dec 27, 2:26 PM](https://leanlean.fillinger.xyz/#log-LtzHNeroiea5mU484qta6w) · “everything that is on the note on the map should also be on the explorer for that thing” [Dec 27, 2:39 PM](https://leanlean.fillinger.xyz/#log-7n8YYdNaJ9WkWpT5whScnP) · “Merge 111” [Dec 27, 2:45 PM](https://leanlean.fillinger.xyz/#log-Tcm8hDfoBjjsBwAoqhk6bk)

#### A proof explorer that’s made from the code

A tool in the repo, a bit like Rust’s rustdoc, makes pages from the code and its doc comments. A page has the claim, its numbers, the proof step by step in plain English, how it helps our goal, the machine code for the chip that you pick, and a map of the proofs around it.

The doc comments have a fixed form that lines up with the steps of the proof, and with the ways through a function. So the tool sees when a step has no explanation or no reason, and when words belong to a step that’s gone. It’s a package of its own that uses LeanLean as a library, the first one that does.

- **Why:** What matters most is that a claim says what it should, and that somebody can see it. The tool can’t tell if words are wrong, so that part stays with the reader.
- **Before:** The map and the code explorer on the site have most of it already, but about 45 walkthroughs and all the reasons stand in one file that was written by hand.
- **On the site:** it isn’t a place of its own. What it makes is the wide part of a note on the map, because the map is the proof explorer there.
- **State:** it covers every definition, function and claim, 7,821 of them, and 58 have all their words. The walkthroughs from the site are in the doc comments now.
- **README:** not there yet
- **From:** “the most important part is the verification that our claims are what they should be and that the proof actually proves those claims” [Dec 28, 6:14 PM](https://leanlean.fillinger.xyz/#log-JJpe7gFNEEGXw94u1w4UUw) · “it should be a generated artifact from a tool that we can version with the repo itself” [Dec 28, 6:14 PM](https://leanlean.fillinger.xyz/#log-Ezas53TmHEnZ9653B56opp) · “the format of the doc comments should be schema’d so it lines up with the proof steps themselves” [Dec 28, 6:16 PM](https://leanlean.fillinger.xyz/#log-T1EQNZp9rETgBQTA2EkkNo) · “same for whole functions as well” [Dec 28, 6:16 PM](https://leanlean.fillinger.xyz/#log-HUmtGuifif9kYC7VfR74ti) · “it can be the first tool that uses leanlean as a library!” [Dec 28, 6:18 PM](https://leanlean.fillinger.xyz/#log-A4ste4S2xWgHJEUkXUjyLg)

#### A public site that follows `main`

The site is about the project. Its first page opens with Game of Life playing, a recording of what the compiled program really printed. The map, Game of Life and the chat log each have a page of their own, all with the same title bar. A note on the map can be opened wide, and then it shows each step next to its explanation, and the machine code. It looks hand-drawn, like a whiteboard. The chat log reads like the chat itself, with its drawings and pictures, and with the tasks next to it as they stood at that moment.

Its source is in the repo, and GitHub makes it again after every merge. A change to a page is online a few minutes later and doesn’t wait for the proofs. What the map says comes from the newest version that has every proof checked. If the site can’t be made any more, an issue opens on GitHub. It’s at [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz), on Cloudflare.

- **Before:** A change to a page waited for every proof, up to 41 minutes. The very first version was a private page with a plain look like a business page, and the map on the front.
- **README:** Where everything is
- **From:** “we should build this as it's own public site” [Dec 26, 2:02 AM](https://leanlean.fillinger.xyz/#log-8xZF6GhUoT4jjW5TasQS2G) · “design it as a claude artifact for now since i'm guessing that is easier for you” [Dec 26, 2:03 AM](https://leanlean.fillinger.xyz/#log-2p7xtGqHUTSRkMEmcwkgDv) · “on the website thing i want to add a tab of the chat log” [Dec 26, 2:24 AM](https://leanlean.fillinger.xyz/#log-GqiMVEGXkYMGoQUUgbvDsQ) · “the map itself should have it's own tab rather than be on the main page” [Dec 26, 2:32 AM](https://leanlean.fillinger.xyz/#log-2gmsZLq6h8rECB4xE7ZMJH) · “whiteboard style” [Dec 26, 2:32 AM](https://leanlean.fillinger.xyz/#log-2gmsZLq6h8rECB4xE7ZMJH) · “looks great let's get it up on cloudflare” [Dec 26, 3:04 AM](https://leanlean.fillinger.xyz/#log-S4ZNE6UAqLy3XHSZq4ZvUn) · “Merge it” [Dec 26, 3:18 AM](https://leanlean.fillinger.xyz/#log-FotYDDAhqTMnqgyGxE5Ga6) · “make the chat log more like our real chat log here” [Dec 27, 4:19 AM](https://leanlean.fillinger.xyz/#log-4w8u7WHKLkTfLoyfe1En8J) · “could reconstruct the timeline of tasks too” [Dec 27, 4:20 AM](https://leanlean.fillinger.xyz/#log-54aGFhpso2tuXacuTeAaNi) · “we should also update the main page with the game of life thing” [Dec 27, 5:40 AM](https://leanlean.fillinger.xyz/#log-XeaTKPtLCUU6iFTBwPycSS) · “main page looks great but should have syntax highlighting” [Dec 27, 5:55 AM](https://leanlean.fillinger.xyz/#log-XbQtUkbmXvTc8KkKbhghdy) · “yes” [Dec 27, 5:57 AM](https://leanlean.fillinger.xyz/#log-AiGsxFXw6znZTBfCh6u4Yw) · “Split it” [Dec 27, 5:41 AM](https://leanlean.fillinger.xyz/#log-TP2ULCRJ2JqHi4Ldq5kNkT) · “yes” [Dec 27, 6:22 AM](https://leanlean.fillinger.xyz/#log-9CQggPqJZDuKJWHquBrbiq) · “the pictures could also just be the actual pictures if you can do that” [Dec 27, 6:41 AM](https://leanlean.fillinger.xyz/#log-Q4W1LfvUjX4HsZ51ctyQrB) · “Yes” [Dec 27, 6:56 AM](https://leanlean.fillinger.xyz/#log-2Lt7YWH9qeBTPhgWcHrH9M) · “github repo link should also open in a newtab” [Dec 27, 6:52 AM](https://leanlean.fillinger.xyz/#log-48EgFvApfpQJN32T1KLhoC) · “Merge 94” [Dec 27, 10:51 AM](https://leanlean.fillinger.xyz/#log-Au5DfauaEoFP7JJp94PxFt) · “i also don't like how the title bar stuff doesn't stay the same size or same position between the pages” [Dec 27, 10:55 AM](https://leanlean.fillinger.xyz/#log-Y1xGvnALNqiGatzmF9uJH2) · “Merge 95” [Dec 27, 11:17 AM](https://leanlean.fillinger.xyz/#log-GuxPEZA4VqNMETTBbsKmcT) · “Yes, do both” [Dec 27, 3:28 PM](https://leanlean.fillinger.xyz/#log-L2URwoy67ZsPA38zW3tRkv)

#### It says that everything is made with Claude Duet

“Everything made with Claude Duet.” stands at the top of the README and in the footer of every page.

- **Why:** So that people know that it’s made with an AI.
- **README:** the top of the README
- **From:** “add the everything made with claude duet as the ai disclaimer and in the page footer” [Dec 27, 2:35 PM](https://leanlean.fillinger.xyz/#log-3oNSP8Jry7zq55WbFqiJbR) · “Merge 109” [Dec 27, 3:13 PM](https://leanlean.fillinger.xyz/#log-XZURhErwGUzRNCRo2V173b)

#### This log

The decisions are in the repo and get caught up once a day, in one pull request. The chat, word for word, is on the site, with the tasks, their steps and their times. Both come from storage at Cloudflare. About once an hour I get the new messages ready and check them, and they go online when Cole says yes, with no pull request.

- **Before:** The decisions were updated after every merge. The chat was files in the repo, updated the same way. My first plans were a private log updated once a day, and then a cleaned chat without names.
- **From:** “might be useful to keep a log of this channel since that's where we're discussing design” [Dec 26, 2:15 AM](https://leanlean.fillinger.xyz/#log-WuS1YmX3yk6ndCciVi46h2) · “update the log+commit+push after every merge” [Dec 26, 2:24 AM](https://leanlean.fillinger.xyz/#log-34K6ufBEsseYNDHrXH8LMJ) · “i was leaning verbatim since i think that is really interesting to share” [Dec 26, 2:26 AM](https://leanlean.fillinger.xyz/#log-H2NxqQptAPVYvi4rVuWhzz) · “you can push the log to the repo” [Dec 26, 2:44 AM](https://leanlean.fillinger.xyz/#log-JYxKCtemSAuF2wiwddCj9j) · “it makes more sense to just stream it over to our cloudflare storage to use on the site” [Dec 27, 4:26 AM](https://leanlean.fillinger.xyz/#log-F671KavMNfaMvFJ872CqNK) · “then you can send the tasks with their details too” [Dec 27, 4:26 AM](https://leanlean.fillinger.xyz/#log-F671KavMNfaMvFJ872CqNK) · “Yes, all three” [Dec 27, 4:55 AM](https://leanlean.fillinger.xyz/#log-Msoy8fhVmDzg9vp8LegDGH) · “remove the update log instruction, our schedule thing takes care of that now” [Dec 27, 5:59 AM](https://leanlean.fillinger.xyz/#log-3L8vAoPup8zyFpExb6sRhp) · “Yes, once a day” [Dec 27, 6:01 AM](https://leanlean.fillinger.xyz/#log-HnvCfRJ2qqJssYn4zc5kLn) · “Publish them” [Dec 27, 7:23 AM](https://leanlean.fillinger.xyz/#log-S72SurfgdCNXLCza673pMj)

## For later

Agreed as ideas or open points. Nothing here has started.

- **A box for code without a proof:** Compiled Rust or C runs in a box that’s proved once, and touches only what it was handed. Ideally it can’t tell that it’s in a box. I think there would be two kinds, a WebAssembly sandbox and the chip’s own virtualization, with the same promise.
  “microvirtualization for unproven code especially compiled code from other languages” [Dec 25, 10:34 PM](https://leanlean.fillinger.xyz/#log-XhC2YX69fd7oZizUKQU9wa) · “the thing running in the box would have no way of knowing it was in the box” [Dec 25, 10:45 PM](https://leanlean.fillinger.xyz/#log-4EaJzVULaCnRcPRaL9XjL7) · “Add them to the README” [Dec 25, 11:36 PM](https://leanlean.fillinger.xyz/#log-AbYJMrc9ZrmTycAYATxRxS)
- **Faster code with a proof:** Any version of a function can be swapped for a faster one that’s proved equal. That goes for machine code too. The proved costs could then say which one is better, for a goal that you pick.
  “impl functions can be swapped out at will as long as we're able to prove the behaivor doesn't change” [Dec 25, 11:26 PM](https://leanlean.fillinger.xyz/#log-JJTzkgBN8t48JE9qsb2HXV) · “Add them to the README” [Dec 25, 11:36 PM](https://leanlean.fillinger.xyz/#log-AbYJMrc9ZrmTycAYATxRxS)
- **Changing a program while it runs, with a live view:** Calls always go to a function’s newest version, and a patch gets in only with a proof. Layouts would let the view show values and not bytes.
  “a live view into the running program + versioned functions where each call always uses the newest version” [Dec 25, 11:32 PM](https://leanlean.fillinger.xyz/#log-WdyPAxpZP9kYzn6MpTM9e8) · “it's just an idea for now” [Dec 25, 11:36 PM](https://leanlean.fillinger.xyz/#log-VwQDNp9J59EWs5AVLxfzwp) · “well still a thing for later” [Dec 26, 12:33 AM](https://leanlean.fillinger.xyz/#log-FiDdgnrjoD58muwFG7dpFe)
- **C’s own layout:** The real second layout, once something needs it, like passing a structure to C. Until then a small made-up one checks that Lean’s habits don’t slip in.
  “we should pick the next most useful one no?” [Dec 26, 1:02 AM](https://leanlean.fillinger.xyz/#log-CFsWH2AmHBGWThUot81eTr) · “maybe not as necessary to start on asap” [Dec 26, 1:07 AM](https://leanlean.fillinger.xyz/#log-4Ar8U4yM5BaJtydew7jjb2) · “perfect” [Dec 26, 1:08 AM](https://leanlean.fillinger.xyz/#log-68MgTQuCDTndHLeoYSt9gK)
- **Layouts for files, networks and devices:** The same `Layout` could one day describe a PNG or a device.
  “nice, that would be cool” [Dec 26, 12:30 AM](https://leanlean.fillinger.xyz/#log-P9qjWX4Drvhx3wpZcAavvS)
- **Devices:** Using a device by its address, which is what C has `volatile` for. It’s on the README’s open list.
  “did we miss the "volatile" concept?” [Dec 25, 10:17 PM](https://leanlean.fillinger.xyz/#log-JnPR1FFpgA5B2vhfzKKT4V) · “Add it to the open list” [Dec 25, 10:19 PM](https://leanlean.fillinger.xyz/#log-D9wwQNTEzh8y8cSr89WsWj)
- **Hardware that breaks without saying so:** A flipped bit, or a chip that adds wrong. It’s on the README’s open list.
  “Yes, add both” [Dec 25, 7:20 PM](https://leanlean.fillinger.xyz/#log-GLQJ2Bd2DmjzpktsQuVMQW)
- **A kernel for many programs at once:** Moved to “maybe later” when the target became Linux. Running with no operating system is [in scope](#running-with-no-operating-system-is-in-scope) again since December 27, but only for compiling Lean.
  “a much better target direction than trying to create a kernel or emulator” [Dec 25, 5:57 AM](https://leanlean.fillinger.xyz/#log-2PDEfwU8Pxxy2g9nPPk2CB) · “Yes, go with that” [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr)
- **The big Lean libraries as a test:** Compile them once LeanLean can compile any Lean program. They probably won’t hold up a merge, because nobody knows how long they take. I’d run them on a schedule.
  “once we can compile any lean program we should add the big libraries as test maybe not blocking since who knows how long that shit will take to run” [Dec 27, 4:30 AM](https://leanlean.fillinger.xyz/#log-RuUo4xZccScuZy8ctDqLQi)
- **One file for every chip:** A program file with the code for every chip that we have a target for, and several versions of a function where that pays. It picks the fastest ones for the computer it runs on. This is for the far future, and the files would get large. Every version would be proved against the same Lean function, so the choice changes only the speed. It’s on the README’s list of ideas.
  “another idea for the far future is testing universal binaries where we always utilize the most optimal function version path X correct architecture path, that way one binary could work optimally on any computer which we have a target for” [Dec 27, 5:07 AM](https://leanlean.fillinger.xyz/#log-WkX1JMnKvu3x37KKwcEv7i) · “Merge 97” [Dec 27, 12:13 PM](https://leanlean.fillinger.xyz/#log-4Jaug9v6eawoyBaF74QkdC)
- **A program that compiles itself:** A program file with its own source and the compiler, compiled on the computer where it runs. This is for the far future too. The compiler in there has to be machine code already, and the program can check the compiler’s proof before it runs anything. It’s on the README’s list of ideas.
  “once everything to compile lean is in lean we could actually just create self compiling source executables by including the compiler with the source application” [Dec 27, 8:34 AM](https://leanlean.fillinger.xyz/#log-JuPEvB6fP7M5WY3fikT92w) · “Merge 97” [Dec 27, 12:13 PM](https://leanlean.fillinger.xyz/#log-4Jaug9v6eawoyBaF74QkdC)
- **Different kinds of threads, with one scheduler:** Threads with a stack of their own, threads without one, and green threads. One scheduler runs all of them and sees each one as a workload that’s done in an async `IO` way. The rest is mine. Every claim says already how much stack a function needs at most, so a thread could get a stack of the right size, proved to be enough. A thread without a stack means cutting a function at each wait, which is new for the compiler. A calculation that never waits holds up its core, unless the compiler puts in pauses. I’d start with one core. It isn’t on the README’s list.
  “it'd be kinda cool to support different kinds of threads, stackful, stackless, green” [Dec 27, 8:04 PM](https://leanlean.fillinger.xyz/#log-U3SyArxtbj6GSd5qwPQxbV) · “they should all be scheduled by the same thing which just views them all as workloads done in an async io way” [Dec 27, 8:06 PM](https://leanlean.fillinger.xyz/#log-MKL1WLo2M6hDCvM3d4rWe9)
- **A processor with a proved design:** Run our programs on a chip whose own design is proved. People at Google work on such a proof for a small processor, in Rocq and not in Lean. It’s on the README’s list of ideas.
  “could only get more verified by running on hardware fully verified by lean like that google thing but like hell im getting my hands on anything like that” [Dec 27, 5:33 AM](https://leanlean.fillinger.xyz/#log-2xE1anjUemQPCTt8Q1VVrX) · “Merge 99” [Dec 27, 12:14 PM](https://leanlean.fillinger.xyz/#log-NjeRADfzHp8UK7Nv9WCpUY)

## Dropped

Decided against, in LeanLean’s own time.

- **A layer called Correct:** First a layer for things whose proof matches what was meant, then a shared dictionary of meanings like `Sorts`. A proof can’t check what someone meant, and nothing in LeanLean needs it.
  “another layer i was thinking could be interesting is Correct” [Dec 25, 3:22 AM](https://leanlean.fillinger.xyz/#log-HJvjPYk188fJ1QLoTkVM3m) · “fast is context/situation/data/size dependent right?” [Dec 25, 3:24 AM](https://leanlean.fillinger.xyz/#log-LWje9swLv5pe6GtSNTL6Sx) · “this doesn't feel like a foundational concept for leanlean” [Dec 25, 3:28 AM](https://leanlean.fillinger.xyz/#log-8utEGEdgqiCKdcJfoTV7H4)
- **Step limits as a promise about speed:** A claim like “never more than this many steps”. Speed is measured, not proved.
  “nah nah i don't think i like that. i still like the dictionary idea though” [Dec 25, 3:26 AM](https://leanlean.fillinger.xyz/#log-JLcaP4wVwkPb6dS2yFHVrM)
- **Abilities that a chip proves it has:** One core that can call functions doesn’t need a list of abilities.
  “not opposed but let's reconsider our target architecture” [Dec 25, 3:30 AM](https://leanlean.fillinger.xyz/#log-NfPntEay4e9kQXQXThbjEz)
- **RISC-V on an open board first:** It would have allowed proving the chip itself.
  “i think the arm route tbh, barely anyone is using riscv” [Dec 25, 3:36 AM](https://leanlean.fillinger.xyz/#log-ATmUUiMdLVe12Gjb8ZTwCk)
- **Arm without an operating system first:** Replaced by x86-64 Linux about two hours after it was chosen. The Arm work itself stayed.
  “i think the arm route tbh” [Dec 25, 3:36 AM](https://leanlean.fillinger.xyz/#log-ATmUUiMdLVe12Gjb8ZTwCk) · “Yes, go with that” [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr)
- **A made-up second layout:** Cole wanted a useful second one instead. It was built already and stays only as a check.
  “rather than a made up layout as a secondary” [Dec 26, 1:02 AM](https://leanlean.fillinger.xyz/#log-CFsWH2AmHBGWThUot81eTr)
- **Resetting the old repo:** A new repo took its place.
  “Reset the old one” [Dec 25, 2:58 AM](https://leanlean.fillinger.xyz/#log-94QRWiziJ7GwYqyo384Lc8) · “nah nvm” [Dec 25, 2:59 AM](https://leanlean.fillinger.xyz/#log-58EF5yQWmBfPgu96mDMe4h)
- **Splitting the compiler’s core into smaller files:** Nine tenths of the time goes to test files that run the compiler, and any change to the core runs them all again. The best split would save about a minute. Sharing the proofs out over GitHub’s jobs came next, but a faster full build did most of that job by itself.
  “what does proof build caching look like?” [Dec 27, 4:38 AM](https://leanlean.fillinger.xyz/#log-X6cjr8yiRd8t4d39ALFgLt) · “Look into splitting it” [Dec 27, 4:40 AM](https://leanlean.fillinger.xyz/#log-B9aS1ksib8wzhTDU1TPeBG) · “yes” [Dec 27, 6:46 AM](https://leanlean.fillinger.xyz/#log-LxV52ctRwaFctkM1mLePud) · “Close 86” [Dec 27, 10:53 AM](https://leanlean.fillinger.xyz/#log-JowKSptTw1yspmSB4XGxaX)
- **One file for each proof:** One real file went from 1.7 to 23 seconds that way, because Lean loads all the imports again for every file.
  “why would we not just want to do 1 file 1 proof with folders as necessary?” [Dec 27, 4:41 AM](https://leanlean.fillinger.xyz/#log-XmdjddeChGQ3GHEF16GFM3)
- **Plans on the map:** It shows only what’s there now. The plans are in the README and in this file.
  “change from a progress idea to a just what’s there” [Dec 27, 6:50 AM](https://leanlean.fillinger.xyz/#log-Njrk3aTergkSSUkBCUMhbR)

## Earlier directions

Decided for the project’s earlier forms. The last column says what became of each one.

### Lean+ and leanception, December 23 and 24

| Decided | From | What became of it |
| --- | --- | --- |
| A library inside Lean for writing new programs, not a fork | [Dec 23, 11:08 PM](https://leanlean.fillinger.xyz/#log-UW4xaXDtUvSYuvTMdhYcAJ) | A library it still is. The separate language inside it is gone. |
| The whole stack down to the metal, on 64-bit Arm | [Dec 23, 11:10 PM](https://leanlean.fillinger.xyz/#log-RkZuLP9pLNFziuTW3HQkWD) | Replaced by x86-64 Linux. |
| Several architectures, Arm first with RISC-V next to it | [Dec 23, 11:33 PM](https://leanlean.fillinger.xyz/#log-LjA6jUkLyV3kSD6urpSFJx) | LeanLean goes one chip at a time. |
| Replace only the C and C++ under Lean | [Dec 24, 12:02 AM](https://leanlean.fillinger.xyz/#log-7C74anU3QjDoDFCLd7JXX3) | Still the plan. |
| Constant time as something you can prove | [Dec 23, 11:49 PM](https://leanlean.fillinger.xyz/#log-A1aixjTZbZ2DasFJHh69EZ) | Not settled for LeanLean, see below. |
| Four more built-in properties: progress, isolation, secret erasure and bounded memory | [Dec 23, 11:52 PM](https://leanlean.fillinger.xyz/#log-85yzi8trQsP2LvBHGMZRsa) | Set aside with the old repo. `Safe` took over part of bounded memory. |
| The base definitions have to say what we mean | [Dec 24, 12:23 AM](https://leanlean.fillinger.xyz/#log-6A1jGfwn2awXH283ozFyZq) | Still true in spirit. It started the cheating rounds. |
| Build properties on top of properties | [Dec 24, 12:28 AM](https://leanlean.fillinger.xyz/#log-D3fTy5Hr7znKz9noDkwP2p) | Became “build up from the smallest parts”. |
| A public repo under Apache 2.0 | [Dec 24, 1:04 AM](https://leanlean.fillinger.xyz/#log-CvFUdUoZEiJtiUxfyDUhSQ) | Decided again for the new repo. |
| “Never panics” as a named property | [Dec 24, 1:53 AM](https://leanlean.fillinger.xyz/#log-1nNksMkh8HF8PpWL8qfDsG) | Set aside. The lint covers part of the same worry. |
| Our own simple memory rules on top of each chip’s real ones | [Dec 24, 1:40 AM](https://leanlean.fillinger.xyz/#log-PzS7KeUN3WcVNpznFexQ1H) | Set aside until LeanLean has threads. |
| CHERIoT as the third target, with pointers as their own type | [Dec 24, 1:25 AM](https://leanlean.fillinger.xyz/#log-VignAZwXq6jACRUWys2KTq) | Set aside. The split into address and permission does the pointers’ job. |
| Isolation leaves timing out, CHERIoT comes before Arm page tables, and what bounded memory and erasure mean | [Dec 24, 2:06 AM](https://leanlean.fillinger.xyz/#log-WZs9JJ2pjMGD3cDydHhpkq) | Set aside with the old repo. |
| Constant time means what cryptographers mean by it | [Dec 24, 2:39 AM](https://leanlean.fillinger.xyz/#log-LBSeP73aqMZU4nmnCR3Nq3) | Set aside with the old repo. |
| Never stop looking for cheats | [Dec 24, 1:37 AM](https://leanlean.fillinger.xyz/#log-XDGVGakfkAK8G5Haks2zw2) | Back since December 28, as [three reviews every day](#three-reviews-every-day). |
| Hardware facts at four levels: verified, attested, measured, assumed | [Dec 24, 2:56 AM](https://leanlean.fillinger.xyz/#log-81gGwPG1anXpU6zvXf8CiW) | Set aside. `#trusts` lists what a claim takes on trust. |
| Profiles of exact chip models | [Dec 24, 2:55 AM](https://leanlean.fillinger.xyz/#log-CZ6KnJLZ1JTYhYnWZ7VJyR) | Paused on December 25, then set aside. |
| Our own emulator, not tuned for speed | [Dec 24, 3:30 AM](https://leanlean.fillinger.xyz/#log-G2sHPw96KQwTjG88zmf4bX) | Set aside. Code runs on real chips now. |
| A language written and read mostly by AI, and readable by people | [Dec 24, 2:26 AM](https://leanlean.fillinger.xyz/#log-4fcDoKn2svGieKSBv4VC7j) | Lives on as “clear for people and agents”. |
| A Lisp-like syntax, with a math view for reading | [Dec 24, 3:06 AM](https://leanlean.fillinger.xyz/#log-9fV5mnHUBSBgAF4WwDyMKs) | Replaced by Lean-like, then by Lean itself. |
| The names leanception and `import Leanception` | [Dec 24, 2:22 AM](https://leanlean.fillinger.xyz/#log-UcC2sRQf67kizdjG5aHAmq) | Replaced by Troth. |

### Troth, from December 24, 7:33 AM

| Decided | From | What became of it |
| --- | --- | --- |
| The name Troth | [Dec 24, 7:33 AM](https://leanlean.fillinger.xyz/#log-CDPgQybgfoaaPx6x7Aaein) | Replaced by leanlean. |
| A Lean-like syntax | [Dec 24, 8:07 AM](https://leanlean.fillinger.xyz/#log-N9mRB1cAymkU48vCvvLjqB) | Replaced by real Lean. |
| Property for what you name, fact for what’s proved | [Dec 24, 7:51 AM](https://leanlean.fillinger.xyz/#log-W9rtNGoXqvmsRtQEUonk2x) | Not used in LeanLean. |
| Hot patching, live inspection, and a program that speeds itself up | [Dec 24, 7:27 AM](https://leanlean.fillinger.xyz/#log-F3KfcNnz1yQVN8ewURCDwC) | An idea for later now. |
| Learn chip bugs and timings from LLVM and GCC | [Dec 24, 7:41 AM](https://leanlean.fillinger.xyz/#log-SkBYi2GtJEGLyiBtyF8wLq) | Set aside. Facts only, no copied code. |
| Call graphs of programs and proofs | [Dec 24, 8:59 AM](https://leanlean.fillinger.xyz/#log-B3mmSpSZw665Fin3MjxgDj) | Set aside. The map does something close for proofs. |
| “Same behavior” and “only after” as properties | [Dec 24, 8:57 AM](https://leanlean.fillinger.xyz/#log-5DEwnERgFxhoTwHcvocXEz) | Set aside with the old repo. |
| Every function states its effects, the AI writes them and the compiler checks them | [Dec 24, 9:06 AM](https://leanlean.fillinger.xyz/#log-F38YZw2D5uQy91Mk3WFtys) | Lives on in `New` in a function’s type, and in the plan for devices. |
| A leftover word in an effects line stops the build | [Dec 25, 12:01 AM](https://leanlean.fillinger.xyz/#log-WDghVgTnkN14QhMF3Nnidg) | Went with the effects lines. |
| A checklist that every new definition answers | [Dec 25, 12:00 AM](https://leanlean.fillinger.xyz/#log-TUCuNYM4BMv7hhEfV4kJEA) | In the old repo only. |
| Progress keeps its meaning, with no optional time limit | [Dec 25, 12:04 AM](https://leanlean.fillinger.xyz/#log-SvkA1VuQJD1ZvEFsLHCPAq) | Set aside. A hanging program counts as safe now. |
| All work goes to memory, building blocks and Lean’s runtime | [Dec 25, 12:07 AM](https://leanlean.fillinger.xyz/#log-5foDJcA6SVaJG6kfD3yM35) | The same road, in LeanLean’s own order of work. |
| Use con-leche and write no checker of our own | [Dec 25, 12:21 AM](https://leanlean.fillinger.xyz/#log-KAvdsJmcNqhDW1yYpkwUr2) | Still true. The README names it as a second check. |
| Arm only, take RISC-V out | [Dec 25, 2:08 AM](https://leanlean.fillinger.xyz/#log-WD3H6Y4e4xMCRNhoWz3kF5) | Half done when everything stopped. The old repo still has both. |
| Stop all running tasks | [Dec 25, 2:22 AM](https://leanlean.fillinger.xyz/#log-3FDmnh5d15ziETMidwNfE5) | The turning point: the talk after it became LeanLean. |

## Not settled

- **Two ways to be safe:** Simple rules that Lean checks by itself, and your own proof when those say no. I proposed it ([Dec 25, 2:36 AM](https://leanlean.fillinger.xyz/#log-2nvwJiJtxBUw2gU58MAsok)) and it went onto the design page that Cole asked for ([Dec 25, 3:17 AM](https://leanlean.fillinger.xyz/#log-CLEXUs6oECTBZL3hTLEkZt)). It’s in the README, but Cole never said yes to this part by itself.
- **Permissions inside, capabilities at the border:** Proved code uses permissions, and unproved code gets a ticket that a kernel checks on every use. Cole asked how the two fit together ([Dec 25, 3:05 AM](https://leanlean.fillinger.xyz/#log-3xFvwcYnJwBecwNKbwA3K9), [Dec 25, 3:09 AM](https://leanlean.fillinger.xyz/#log-Hck3YyxnCTsTys7Rogr3qu)) and the answer is mine ([Dec 25, 3:09 AM](https://leanlean.fillinger.xyz/#log-LYfBrAK9FdZfs8V88c7Vhh)). It’s in the README the same way.
- **What happens to the work on secrets:** In the first hour, constant time was “an important property that i want to be provable” ([Dec 23, 11:49 PM](https://leanlean.fillinger.xyz/#log-A1aixjTZbZ2DasFJHh69EZ)). LeanLean promises nothing about time or secrets, and the README lists those proofs as waiting for a place. Nobody has said if they come back.
- **Definitions apart from proofs:** In the compiler’s files, I’d put definitions apart from proofs, give each slow proof a file of its own and group the quick ones by topic ([Dec 27, 4:41 AM](https://leanlean.fillinger.xyz/#log-DdFXVQTAfT5pcGdh8Uc3q6)). Cole said “i like that idea” ([Dec 27, 4:42 AM](https://leanlean.fillinger.xyz/#log-Wf4cUcEJJGNiurxzX9QSBi)). A split turned out to save hardly any time, so nothing has been moved.
- **New claims without their words:** When a new claim has no explanation, I’d have the build stop, and only list the older ones ([Dec 28, 6:43 PM](https://leanlean.fillinger.xyz/#log-CzcAvfyWvTYppAhFv4EYfv)). No answer yet.
- **Functions that need more values than there are registers:** The compiler refuses them. The rest could wait on the stack, and I’d add a task for that ([Dec 28, 3:16 PM](https://leanlean.fillinger.xyz/#log-NHC9z1Uwfeir8KBHrAb6pV), [Dec 28, 6:05 PM](https://leanlean.fillinger.xyz/#log-CuCqEcuKxvwd17LmiTMTqF)). No answer yet.
- **Addresses in WebAssembly:** Our values would keep 8 bytes for an address, though 4 would do there. That saves doing proofs again and takes more memory ([Dec 28, 10:29 AM](https://leanlean.fillinger.xyz/#log-EDvvgdM1LkFGuKsg3M2coC)). Cole hasn’t said anything against it.
- **Where a proof checker in Lean comes from:** Lean’s own is in C++, and our plan doesn’t say what takes its place ([Dec 27, 9:33 PM](https://leanlean.fillinger.xyz/#log-DYFSBgRD7QVtNm5NLdXC89)). It matters more for trust than for getting Lean compiled.
- **One list of steps for everything:** Memory, references and whole programs each have their own list of what a program does, and compiling Lean needs all of them in one. I’d settle that before each one grows ([Dec 27, 9:13 PM](https://leanlean.fillinger.xyz/#log-HGDgQbdaaVUzY5Q2wJi1Pu)). Nothing is decided.
- **The site’s check builds Lean a second time:** It could use what the main build made, and save about a quarter of GitHub’s computer time ([Dec 28, 6:09 PM](https://leanlean.fillinger.xyz/#log-ELmhNJcaQMG88tas7a5uZX)). No answer yet.
- **When threads and several cores come:** I’d do them after lists, strings and big numbers, and before any kernel ([Dec 26, 12:35 AM](https://leanlean.fillinger.xyz/#log-RCFeD1MZft1GMohCYu3hfg)). No answer yet.
- **Which box for unproved code comes first:** I’d start with the WebAssembly one ([Dec 25, 10:34 PM](https://leanlean.fillinger.xyz/#log-TjDgMwJ5Vzi2BWzyE217sw)). No answer yet.
- **Borrowing from Mathlib:** I suggested taking single facts when they’re needed and not adding all of it ([Dec 25, 2:06 AM](https://leanlean.fillinger.xyz/#log-BndZpjAVzPtJFicVxNPniT)). Cole asked the question and didn’t answer the suggestion.
- **A first board without an operating system:** Raspberry Pi 4 or ROCKPro64 ([Dec 25, 3:37 AM](https://leanlean.fillinger.xyz/#log-9M9HFjemgrJXkydfEfcMaV)). It was left open on purpose, and it still is.

## Where the README says something different

Compared with the README and its chapters on `main` at `f648307`, December 28. I changed neither.

- **`while`, `partial` and `xs[i]!`:** The chapter about the compiler says that they’re refused. That’s how `main` is today, and it’s decided that all three will work.
- **What comes first in layer 6:** The table of layers says “Lean’s runtime first, then Lean itself, then anything”. Ordinary programs come first now, and Lean’s runtime waits.
- **Whole programs on Arm Linux:** The order of work has them start “once larger `Int`s are in”. They’ve been in since that afternoon.
- **The old compiler proof:** On December 25 I guessed that it would carry over ([Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-94fgRFYn7Y48BUdEzoHsvj)). The README says that it wasn’t needed.
