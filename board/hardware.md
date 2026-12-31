The descriptions in `LeanLean/Machine` say what each instruction does. Every proof rests on them, so they hold only what the proofs need. This is about how one kind of chip does it, and here more detail is better.

LLVM and GCC compile most of the world's software, and they've written down a lot about chips. We learn from that. But the format is our own, because theirs can't say some of what matters.

## What goes in

For each chip:

- **Cycles:** how long each instruction takes until its answer is there, and how soon the next one of its kind can start.
- **How much at once:** how many instructions can start in one cycle, which parts of the chip do the work, and how fast it can read new instructions.
- **Caches:** how large they are, how many bytes come in at a time, and how long a load takes from each one and from memory.
- **Which instructions it has.** That's only to look things up. A program still has to ask the chip before it uses one that not every chip has: in a rented computer, for example, some can be switched off.

And for each instruction, the same on all chips of a kind:

- **Which registers it reads and which ones it sets,** with the flags on x86-64. Nobody has to measure that. It follows from what our descriptions say, so a test can compare the two.

## Where to start

This is what was there on December 31, 2026:

- **LLVM's models:** files like [`X86SchedSkylakeClient.td`](https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/X86/X86SchedSkylakeClient.td) have the cycles, the parts of the chip and how many can start at once, for many chips from Intel, AMD, Arm and Apple. [`llvm-mca`](https://llvm.org/docs/CommandGuide/llvm-mca.html) prints them for any instruction. `compare_x86.py`, in `scripts/`, asks LLVM about our bytes already, so it can be asked about their cycles too.
- **GCC's:** one kind of file says which parts of a chip are busy for how long, like `haswell.md`. Another one has what things cost next to an addition, and how large the first two caches are, `x86-tune-costs.h`. That's good for comparing.
- **How good they are:** [the paper about uiCA](https://arxiv.org/abs/2107.14210) compared `llvm-mca` with real Intel chips in 2021, on short pieces of code. It was 12 to 26% off on average. uiCA also models how a chip reads its instructions, and was at most 2% off on average. [Another paper](https://arxiv.org/abs/2209.05994) found mistakes for 72 kinds of instructions in LLVM's model of a single chip, and they got fixed after that.
- **Checking a number:** LLVM's [`llvm-exegesis`](https://llvm.org/docs/CommandGuide/llvm-exegesis.html) measures single instructions on the computer that it runs on, and compares them with LLVM's model.

## What we do differently

- **"Unknown" is an answer.** LLVM's model of Skylake lets an instruction without an entry get a default, and some rare ones all get the same 100 cycles.
- **A number belongs to one chip.** In LLVM, Apple's M4, M5 and M6 all go by the model of Cyclone, a chip from 2013. In GCC, Skylake, Alder Lake and Granite Rapids all go by the parts of Haswell, from 2013 too. If we take a number from another chip, it says so.
- **The least and the most.** How long a division takes can depend on the numbers. LLVM's models have one number for it, and ours has both ends.
- **What the chip does, and not what helped a compiler.** Next to how many instructions a Neoverse V2 can start at once, LLVM says that a lower number worked better. That's worth knowing, but it goes in the compiler.
- **Caches, and reading instructions.** `llvm-mca` leaves both out, and its manual says so. Here they have a place from the start.

## What to settle first

- **Which sources we may use.** The rule in `log/design.md` is "Facts only, no copied code": a number with its source, and nobody's files. LLVM has the same license as LeanLean, so its numbers are fine. GCC's license is stricter, so we only compare with it. The guides from Intel, AMD and Arm and the tables by Agner Fog don't allow copying, and for [uops.info](https://uops.info), which measured very many instructions, we found no license. A single number from there is a fact. If a whole table of them still is, that's a question about the law, and nobody has answered it for us. Until then, take LLVM's numbers and our own.
- **What counts as one chip.** Two products can have the same core and different caches.
- **What kind of file it is.** Lean has to read it, and people have to be able to check it.

## Done when

- One chip from Intel or AMD and one Arm chip are in it, with every instruction in our descriptions. What nobody knows says "unknown". We can run code on both, so that "Cycles measured on real chips" can check them.
- Each number says where it's from: the source with its version, or the computer that it was measured on, and how.
- LLVM's numbers come in with a script, and it lists where ours are different, and why.
- No claim rests on the database, and the build checks that.
- A test compares the registers with our descriptions.
