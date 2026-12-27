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

Nothing that works in Lean stops working. That’s why `xs[i]!` stays allowed in Lean code, and why normal values keep Lean’s automatic memory. Only `compile_def` says no to `xs[i]!` on an array, because it makes up an answer without saying so, and names what to use instead.

- **Before:** My plan from a few minutes before to leave out `xs[i]!` ([Dec 25, 2:49 AM](https://leanlean.fillinger.xyz/#log-HH389G89Bm4eDqxpyteoXP)). It came up again a day later ([Dec 26, 1:47 AM](https://leanlean.fillinger.xyz/#log-1vfi1d73RaonfiY7sJVoD5)) and stayed as it was.
- **README:** rule 1
- **From:** “kinda like how all c programs are valid c++ programs” [Dec 25, 2:57 AM](https://leanlean.fillinger.xyz/#log-22kG3KGV1rqjqLAEABkWiX) · “Merge both” [Dec 26, 7:29 PM](https://leanlean.fillinger.xyz/#log-M23qtCXmP8kHZiVowCtKQz)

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

Code is always shown as Lean and as math, and the design adds plain English.

- **Why:** So that a person can check that a claim says what was meant.
- **Before:** Lisp and math, from before the syntax changed.
- **From:** [Dec 24, 8:00 AM](https://leanlean.fillinger.xyz/#log-X5T8ghrzEEXL6VVJtFRq8n) · “Lean-like and math” [Dec 24, 8:08 AM](https://leanlean.fillinger.xyz/#log-DgVpUhv9AZs5gFSp4JTDAe) · “i want to see each as lean, math, and non-jargon english” [Dec 25, 1:45 AM](https://leanlean.fillinger.xyz/#log-9yrTFidV3JiecyBjiETTwJ)

#### Performance work is on hold

Being right comes first, and speed comes back later. Pull request 30, with constants in the instructions, still went in, because it was finished and we want all of those instructions anyway. What waits is the rest, first of all a faster way to share what’s in a cell.

- **Why:** It’s too early for it. Nothing that’s being built needs the speed.
- **Before:** I’d have built the faster sharing next ([Dec 26, 6:00 PM](https://leanlean.fillinger.xyz/#log-EYukiLTfSYYDgL94giuUfz)).
- **README:** not there. Layer 5 only says what’s slow.
- **From:** “i'm thinking we just put performance work on hold till later, you know whole premature optimization dealio” [Dec 26, 6:03 PM](https://leanlean.fillinger.xyz/#log-JTiJi2yBQzc98wsYadzCfi) · “we're planning on adding all the instructions eventually” [Dec 26, 6:03 PM](https://leanlean.fillinger.xyz/#log-7nzH15ePVkffXFyfvSCKkA) · “Merge 30” [Dec 26, 6:04 PM](https://leanlean.fillinger.xyz/#log-AN4swgisrNmH8DMyxmNFZg)

#### The compiler comes before the site and the demo

The focus is the compiler on its way to compiling Lean itself. I take that to mean that the site, the map and the example program finish what’s nearly done and get no extras.

- **README:** the order of work
- **From:** “can you make sure we're prioritizing the focus work rather than the side stuff like the site and demo” [Dec 26, 11:42 PM](https://leanlean.fillinger.xyz/#log-PSUym8Vqk5nxsUFaq7hhag)

#### The next piece starts while the last one is checked

When a piece is done and only waits for its checks or its merge, I start the next one.

- **README:** not there. It’s about how we work.
- **From:** “if anything is at the point where it’s actually done but just waiting on the final merge/checks just go ahead and start the next task” [Dec 27, 2:03 AM](https://leanlean.fillinger.xyz/#log-LrgFsXdsHgrJELo6vB64ez) · “that should probably be a rule too maybe?” [Dec 27, 2:04 AM](https://leanlean.fillinger.xyz/#log-KAHpQ7qpbCT9tmfomD9TMS)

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

#### After x86-64: Arm, RISC-V, WebAssembly and graphics chips

In that order. Anything else is far in the future.

- **Why:** I ordered them by how good the official description of each chip is.
- **README:** the order of work
- **From:** “Yes, add it” [Dec 25, 7:26 PM](https://leanlean.fillinger.xyz/#log-9jhibdLPTzVLxU5pTjh2Hj) · “yeah adding anything besides those will be far future work” [Dec 25, 7:26 PM](https://leanlean.fillinger.xyz/#log-55fYB7TB5w3itxbAzeJeoJ) · “it's got an nvidia gpu too for when we get there” [Dec 26, 9:42 PM](https://leanlean.fillinger.xyz/#log-8vpWJxwBR8u8D3EGbb7Kcg)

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

#### Compiled code runs on real chips in every pull request

GitHub runs it on x86-64 and on Arm.

- **Before:** Arm had only run in an emulator.
- **README:** Build it
- **From:** “once arm is actually runnable we should put that in ci as well” [Dec 25, 11:17 PM](https://leanlean.fillinger.xyz/#log-JGfpp3HcgE2g1zkMtLAMRt) · “Yes, merge both” [Dec 25, 11:46 PM](https://leanlean.fillinger.xyz/#log-Pu6yEDnUAGWRd9o3h7TQxL)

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

#### Choices, loops and several arguments

Loops have to end, as Lean already asks. `while` and `partial` are refused. The claim says how much stack a function needs, also when that grows with the input.

- **README:** layer 5
- **From:** “Yes, do all three” [Dec 25, 12:16 PM](https://leanlean.fillinger.xyz/#log-MxL1R3QtX7HysFtSyxu4xo) · “Yes, do all three” [Dec 25, 6:37 PM](https://leanlean.fillinger.xyz/#log-JDtmkb8x24azgbmZ8fTp5s)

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

- **State:** the first two are built. Arrays and strings are built too, but for going through a string letter by letter and making a `ByteArray` ([Dec 26, 10:59 PM](https://leanlean.fillinger.xyz/#log-8FZCVS2ZuobYxTGqjzA2cL)). Big numbers can be added, subtracted, multiplied and compared, and dividing, bits and text come next ([Dec 27, 3:06 AM](https://leanlean.fillinger.xyz/#log-REUcxHS5c7bYb8h6t5zrNr)). Cole answered the question about merging that with a 👍 ([Dec 27, 3:06 AM](https://leanlean.fillinger.xyz/#log-VH4nntvZXRMNcwe81GJvGg)). Functions as values are being built at the same time ([Dec 27, 3:26 AM](https://leanlean.fillinger.xyz/#log-JKqngr9769FgnR8fRYmnCo))
- **README:** the order of work
- **From:** “Yes, start the plan” [Dec 26, 12:02 AM](https://leanlean.fillinger.xyz/#log-EyGLsRSDe9RFgAFVoMsDYS) · “Yes, start that way” [Dec 26, 12:21 AM](https://leanlean.fillinger.xyz/#log-NuFfzeZnPVsJ8Hvvfs8qEZ) · “Yes, merge it” [Dec 26, 1:31 AM](https://leanlean.fillinger.xyz/#log-XL2bEZ53nmUFwoAkMcksjY) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba) · “Arrays and strings” [Dec 26, 5:00 PM](https://leanlean.fillinger.xyz/#log-USFYntKCEkCmdrPmHPrLqw) · “Merge both” [Dec 26, 7:29 PM](https://leanlean.fillinger.xyz/#log-M23qtCXmP8kHZiVowCtKQz) · “Merge 40” [Dec 26, 9:57 PM](https://leanlean.fillinger.xyz/#log-Mb8EjFFqcaTbCNj5StGzjW) · “Merge 47” [Dec 26, 10:59 PM](https://leanlean.fillinger.xyz/#log-Nxm96g5CwpENSpvBhQEGgE)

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
- **README:** the top of the README, and layer 6
- **From:** “we at a good point to update our example program to something a little cooler” [Dec 26, 9:54 PM](https://leanlean.fillinger.xyz/#log-FBXCnowawkz5QRiCoyBGfm) · “Game of Life” [Dec 26, 9:55 PM](https://leanlean.fillinger.xyz/#log-BEHk1Mgfa8Jn87mHZVxbUP) · “Merge 52” [Dec 27, 12:19 AM](https://leanlean.fillinger.xyz/#log-M2ygoHHS5ZFnEFhqbSWY1R)

### Errors and trust

#### A failure you can notice is an ordinary error

Running out of memory, a disk that can’t read and a device that’s gone all give an error that a program can handle.

- **Before:** A program had to end when memory ran out.
- **README:** rule 9
- **From:** “memory should be handled like anything else, oom is an error which is recoverable” [Dec 25, 6:40 PM](https://leanlean.fillinger.xyz/#log-EQonfiXxVAkCKG273Yv9SG) · “hmm should we consider broken hardware?” [Dec 25, 7:19 PM](https://leanlean.fillinger.xyz/#log-VMsjxeh8Y9TyZpWXWeTT5t) · “Yes, add both” [Dec 25, 7:20 PM](https://leanlean.fillinger.xyz/#log-GLQJ2Bd2DmjzpktsQuVMQW)

#### A lint for quiet defaults

It warns when a function can quietly fall back to a default, for example through `xs[i]!`. Normally it covers only your own code, and a switch makes it cover everything you call.

- **Why:** It’s small, changes no compiler and breaks nobody’s code.
- **Before:** Four other ideas from the same hour: a strict setting, a stricter language on top of Lean, a strict `compile_def`, and changing Lean’s own compiler.
- **README:** layer 4, When something goes wrong
- **From:** “couldn't we just add a lint or something?” [Dec 26, 1:54 AM](https://leanlean.fillinger.xyz/#log-5p9LspggABhkmoNDh8bj95) · “Yes, add the lint” [Dec 26, 1:55 AM](https://leanlean.fillinger.xyz/#log-73LWp3BpcTUwuLVM8JkMVz) · “the option of having it only apply to our code or apply to everything” [Dec 26, 2:13 AM](https://leanlean.fillinger.xyz/#log-VvgH4eMxU33uxX4YcXRHTL) · “merge for now” [Dec 26, 2:37 AM](https://leanlean.fillinger.xyz/#log-JG31GEZa7GAAv68CThHnJu)

#### Warn about answers that are made up without a `!`

The lint also warns about four kinds of functions that make up an answer: a letter that nobody picked, like `"".front`, which is `'A'`, a subtraction that stops at 0, a division by 0, and “not found” as a number, like `[10, 20].idxOf 99`, which is 2. The first kind always gets a warning. The others get one only where Lean can’t show that the odd case is impossible, and a search gets none if somebody checks its answer.

- **Why:** A proof about such a function never mentions the made-up answer.
- **Before:** A warning about every `-`, which would be too noisy ([Dec 26, 2:34 AM](https://leanlean.fillinger.xyz/#log-W4KTPUG3zcyCx1v14zwdUm)).
- **README:** layer 4, When something goes wrong
- **From:** “this category feels footguny from a correctness standpoint” [Dec 26, 2:38 AM](https://leanlean.fillinger.xyz/#log-X7vwLNc46itPtVVsbssc9J) · “yes” [Dec 26, 3:03 AM](https://leanlean.fillinger.xyz/#log-81WYvaQJi9SojSsdE4QCnc) · “Merge 19, then add it” [Dec 26, 3:40 AM](https://leanlean.fillinger.xyz/#log-6jCncJsMiiKHtBDRnR9rLp) · “Yes, all of it” [Dec 26, 4:05 PM](https://leanlean.fillinger.xyz/#log-DNeAkA5XHt7pQt3TNNSuba)

#### The build catches faked proofs

It checks every file, runs Lean’s separate checker over every proof, allows only Lean’s three axioms, and runs on GitHub for every pull request. Pull requests start from what `main` has built, so they check only what changed. `main` itself checks every proof from nothing ([Dec 26, 10:26 PM](https://leanlean.fillinger.xyz/#log-1fze41KLgLHwBMjCH4vdqN)). The last check, which takes the longest, goes over each file once and four at a time. A merge doesn’t stop the check of the merge before it any more ([Dec 26, 11:59 PM](https://leanlean.fillinger.xyz/#log-Bbd5PwicwrnhVPdvmziJrz)).

- **Why:** None of our proofs cheated, but the build had three gaps.
- **README:** Build it
- **From:** “any of our foundational proofs using that to cheat?” [Dec 25, 8:55 PM](https://leanlean.fillinger.xyz/#log-5yZGZF5o3vEr8FCDsxcdvw) · “Yes, close them” [Dec 25, 9:07 PM](https://leanlean.fillinger.xyz/#log-4WsKWFnDR2ieWvK864Nnwx) · “Yes, merge it” [Dec 25, 9:50 PM](https://leanlean.fillinger.xyz/#log-8XAFFp1GeSxuRPZFe2nG7n) · “yes” [Dec 26, 10:25 PM](https://leanlean.fillinger.xyz/#log-MQGf4VtN8A3LVvjWZjftMp) · “Merge 44 and 45” [Dec 26, 10:26 PM](https://leanlean.fillinger.xyz/#log-3TyA1wNUtANLdn2WxkZiYi) · “Merge 49” [Dec 26, 11:59 PM](https://leanlean.fillinger.xyz/#log-8Tq4PiMkCPThsp3Ttqndzr). Cole’s yes to starting on the cache was in another chat.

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

#### A failed build blocks the merge

Nothing gets into `main` until GitHub’s build has passed.

- **From:** “yes to the block too” [Dec 25, 11:18 PM](https://leanlean.fillinger.xyz/#log-V6DHRGw34jcohGWwwj5RTp) · “I turned on the block” [Dec 25, 11:30 PM](https://leanlean.fillinger.xyz/#log-KpF2SkJdWbfRa16zWbdMFs)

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

One document with all the definitions, changed in the same pull request as the code. On December 27, Cole had the chapters on layers 2 to 6 moved into `Snippets/`, and the comparison with the code moved out of the build: it runs once a day, and nothing waits for it.

- **Before:** A separate design page, and my idea of three tabs.
- **From:** “Keep it as one” [Dec 25, 9:19 PM](https://leanlean.fillinger.xyz/#log-AFJvBCRSDRQchhrSrvQgsT) · “this document and should just be the readme” [Dec 25, 9:19 PM](https://leanlean.fillinger.xyz/#log-NLwh1R5rjrnHN55NutfNX1) · “Yes, merge it” [Dec 25, 9:35 PM](https://leanlean.fillinger.xyz/#log-MixvuWKQpNq1BZ19r4FSwn)

#### A map of LeanLean, always up to date

It shows what’s built, in progress, in scope and out of scope, as one graph that folds. Each node opens to its definition, math, plain English and purpose. It fills the whole window, like a board that you drag and zoom, and runs as WebAssembly on a canvas. The graphics chip keeps what’s drawn already, so that dragging and zooming don’t draw everything again, and boxes outside the window are skipped. The links between built parts come from Lean, and the page loads the newest graph when you open it.

- **Why:** A link from Lean can’t claim a connection that the code doesn’t have.
- **Before:** A part of the page with its own scroll bars, made of HTML.
- **From:** “showing what we've built, what's in-progress, what is currently in-scope, and what is out of scope” [Dec 26, 1:58 AM](https://leanlean.fillinger.xyz/#log-RbNE3AQ91vXDMWES1BErNt) · “it's important that this artifact is kept up to date” [Dec 26, 1:59 AM](https://leanlean.fillinger.xyz/#log-83aUHkyjjSyKQDFqXnUCW2) · “foldable grouping from abstraction -> impl/sub-abstraction as a graph” [Dec 26, 2:02 AM](https://leanlean.fillinger.xyz/#log-8xZF6GhUoT4jjW5TasQS2G) · “click on the node to see it's definition+math-notation+plain-english+purpose” [Dec 26, 2:03 AM](https://leanlean.fillinger.xyz/#log-EyaYqb7QMZzGDrCkU7i1My) · “Yes, links from Lean” [Dec 26, 2:06 AM](https://leanlean.fillinger.xyz/#log-XtX7cLVzdEfQKyLjpLfwv4) · “this is basically just a dag” [Dec 26, 2:07 AM](https://leanlean.fillinger.xyz/#log-6WcCrnvfoV7ieeFjk7TgKm) · “it should track wherever main is at when the page is loaded” [Dec 26, 2:10 AM](https://leanlean.fillinger.xyz/#log-3ubsnqN4ZUYXPheMHCQ6sU) · “the map thing on the site should be more of a wasm canvas app that takes the full screen” [Dec 26, 9:21 PM](https://leanlean.fillinger.xyz/#log-EP3X92qEByMFpUrYaozTh9) · “Merge it” [Dec 26, 9:50 PM](https://leanlean.fillinger.xyz/#log-A17c5GwHJvy1GxXu8eVK9U) · “Start larger” [Dec 26, 10:23 PM](https://leanlean.fillinger.xyz/#log-PYrxyoV7FKetjY5UKNwoZ6) · “performance of the map is kinda awful, is webgl or whatever the games do be a better option?” [Dec 26, 11:10 PM](https://leanlean.fillinger.xyz/#log-VT2bKAreCaTs6nya8gouHa) · “Merge 51” [Dec 26, 11:43 PM](https://leanlean.fillinger.xyz/#log-XdTpGGYPcwA27AjQhKvQJ1) · “feels like your rendering all nodes including the hidden ones even in a non-visible way” [Dec 27, 12:48 AM](https://leanlean.fillinger.xyz/#log-2v488WpxdAxziD95hMCARE) · “Merge 58” [Dec 27, 12:58 AM](https://leanlean.fillinger.xyz/#log-MPUd35QhJtKxWrSfQ29nFh)

#### A public site that follows `main`

The site is about the project, with a tab for the map and one for the chat log. It looks hand-drawn, like a whiteboard. The chat log reads like the chat itself, with the tasks next to it as they stood at that moment. Its source is in the repo, and GitHub makes it again after every merge. It’s at [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz), on Cloudflare.

- **Before:** A private page first. It had a plain look like a business page, with the map on the front.
- **README:** Where everything is
- **From:** “we should build this as it's own public site” [Dec 26, 2:02 AM](https://leanlean.fillinger.xyz/#log-8xZF6GhUoT4jjW5TasQS2G) · “design it as a claude artifact for now since i'm guessing that is easier for you” [Dec 26, 2:03 AM](https://leanlean.fillinger.xyz/#log-2p7xtGqHUTSRkMEmcwkgDv) · “on the website thing i want to add a tab of the chat log” [Dec 26, 2:24 AM](https://leanlean.fillinger.xyz/#log-GqiMVEGXkYMGoQUUgbvDsQ) · “the map itself should have it's own tab rather than be on the main page” [Dec 26, 2:32 AM](https://leanlean.fillinger.xyz/#log-2gmsZLq6h8rECB4xE7ZMJH) · “whiteboard style” [Dec 26, 2:32 AM](https://leanlean.fillinger.xyz/#log-2gmsZLq6h8rECB4xE7ZMJH) · “looks great let's get it up on cloudflare” [Dec 26, 3:04 AM](https://leanlean.fillinger.xyz/#log-S4ZNE6UAqLy3XHSZq4ZvUn) · “Merge it” [Dec 26, 3:18 AM](https://leanlean.fillinger.xyz/#log-FotYDDAhqTMnqgyGxE5Ga6) · “make the chat log more like our real chat log here” [Dec 27, 4:19 AM](https://leanlean.fillinger.xyz/#log-4w8u7WHKLkTfLoyfe1En8J) · “could reconstruct the timeline of tasks too” [Dec 27, 4:20 AM](https://leanlean.fillinger.xyz/#log-54aGFhpso2tuXacuTeAaNi)

#### This log

The decisions are in the repo and get updated after every merge. The chat, word for word, is on the site, with the tasks, their steps and their times. Both come from storage at Cloudflare. New messages get copied there about once an hour, checked first, with no pull request.

- **Before:** The chat as files in the repo, updated after every merge. My first plans were a private log updated once a day, and then a cleaned chat without names.
- **From:** “might be useful to keep a log of this channel since that's where we're discussing design” [Dec 26, 2:15 AM](https://leanlean.fillinger.xyz/#log-WuS1YmX3yk6ndCciVi46h2) · “update the log+commit+push after every merge” [Dec 26, 2:24 AM](https://leanlean.fillinger.xyz/#log-34K6ufBEsseYNDHrXH8LMJ) · “i was leaning verbatim since i think that is really interesting to share” [Dec 26, 2:26 AM](https://leanlean.fillinger.xyz/#log-H2NxqQptAPVYvi4rVuWhzz) · “you can push the log to the repo” [Dec 26, 2:44 AM](https://leanlean.fillinger.xyz/#log-JYxKCtemSAuF2wiwddCj9j) · “it makes more sense to just stream it over to our cloudflare storage to use on the site” [Dec 27, 4:26 AM](https://leanlean.fillinger.xyz/#log-F671KavMNfaMvFJ872CqNK) · “then you can send the tasks with their details too” [Dec 27, 4:26 AM](https://leanlean.fillinger.xyz/#log-F671KavMNfaMvFJ872CqNK) · “Yes, all three” [Dec 27, 4:55 AM](https://leanlean.fillinger.xyz/#log-Msoy8fhVmDzg9vp8LegDGH)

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
- **A kernel, and running with no operating system:** Moved to “maybe later” when the target became Linux.
  “a much better target direction than trying to create a kernel or emulator” [Dec 25, 5:57 AM](https://leanlean.fillinger.xyz/#log-2PDEfwU8Pxxy2g9nPPk2CB) · “Yes, go with that” [Dec 25, 5:59 AM](https://leanlean.fillinger.xyz/#log-GF5AbPtoQBVVGnMRzQ3ZHr)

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
| Never stop looking for cheats | [Dec 24, 1:37 AM](https://leanlean.fillinger.xyz/#log-XDGVGakfkAK8G5Haks2zw2) | Not settled for LeanLean, see below. |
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
- **Whether the cheating rounds come back:** Cole said “we should probably basically never stop trying to find ways to cheat the primitives” ([Dec 24, 1:37 AM](https://leanlean.fillinger.xyz/#log-XDGVGakfkAK8G5Haks2zw2)). They stopped with all other work on December 25 ([Dec 25, 2:22 AM](https://leanlean.fillinger.xyz/#log-3FDmnh5d15ziETMidwNfE5), [Dec 25, 2:23 AM](https://leanlean.fillinger.xyz/#log-5Pnpo1xKfEHjDPfcgKTa4D)) and haven’t started again. The new build catches faked proofs, but it doesn’t look for claims that say too little. The check for made-up answers did that once ([Dec 26, 3:29 AM](https://leanlean.fillinger.xyz/#log-XBpLtwiLdDZEmpggKkNUb3)).
- **When threads and several cores come:** I’d do them after lists, strings and big numbers, and before any kernel ([Dec 26, 12:35 AM](https://leanlean.fillinger.xyz/#log-RCFeD1MZft1GMohCYu3hfg)). No answer yet.
- **Which box for unproved code comes first:** I’d start with the WebAssembly one ([Dec 25, 10:34 PM](https://leanlean.fillinger.xyz/#log-TjDgMwJ5Vzi2BWzyE217sw)). No answer yet.
- **Borrowing from Mathlib:** I suggested taking single facts when they’re needed and not adding all of it ([Dec 25, 2:06 AM](https://leanlean.fillinger.xyz/#log-BndZpjAVzPtJFicVxNPniT)). Cole asked the question and didn’t answer the suggestion.
- **A first board without an operating system:** Raspberry Pi 4 or ROCKPro64 ([Dec 25, 3:37 AM](https://leanlean.fillinger.xyz/#log-9M9HFjemgrJXkydfEfcMaV)). It was left open on purpose and moved to later with the kernel.
- **Builds on Cole’s own cluster:** “we'd make it use our runner only for our pr's and main” ([Dec 26, 9:41 PM](https://leanlean.fillinger.xyz/#log-VprCccuU4i4GgdLxTDxii5)). A full build there takes 5 to 7 minutes, and GitHub needs 16 ([Dec 26, 10:06 PM](https://leanlean.fillinger.xyz/#log-R9nBUFQb4EM7DKZeCbCFKn)). The build cache and the split of the last check are in now. A change to the compiler’s core still takes about 20 minutes, and a runner could save about 10 of them. I’d leave it for now ([Dec 26, 11:59 PM](https://leanlean.fillinger.xyz/#log-Bbd5PwicwrnhVPdvmziJrz)). No answer to that yet. Strangers’ pull requests must never run on it ([Dec 26, 9:42 PM](https://leanlean.fillinger.xyz/#log-3RocQ1UWqP8TMSyd1eMNZq)).

## Where the README says something different

Compared with the README on `main` at `603fac9`, December 27. I changed neither.

- **Catching a lack of memory:** Number 8 of the README’s open list says that a function that says `New` and catches it is still missing for lists. `make` does that now, and layer 5 describes it.
- **The old compiler proof:** On December 25 I guessed that it would carry over ([Dec 25, 2:53 AM](https://leanlean.fillinger.xyz/#log-94fgRFYn7Y48BUdEzoHsvj)). The README says that it wasn’t needed.
