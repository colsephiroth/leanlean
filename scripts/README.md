# Running and comparing

A proof is about a description of a computer. These scripts compare that description, and the compiled code, with the real thing. They try many cases and prove nothing, so no claim rests on them. [What you have to trust](../TRUST.md) says what came out so far.

Run them at the top of the repository, after `lake build`. The top of each script says what it does.

`check.py test` runs the first ones in the right order, and `check.py programs` the ordinary programs. [CONTRIBUTING.md](../CONTRIBUTING.md#before-and-after-a-merge) says when. There, only what has changed since the last time runs: `chips/before.py` says how it knows. By hand, like below, all of it runs. Each comparison starts from other random numbers every time, and says which seed they came from. `export SEED=7` gives the same ones as in the run that said 7.

- **A normal Lean program that calls the compiled code,** on Linux with an Intel or AMD chip:

  ```sh
  lake exe native
  ```

- **x86-64:** the chip of your own computer, one instruction at a time, and the compiled functions with everything around them checked. Every function in `Tests/` that has code for x86-64 runs, except for the ones that `Tests/Claims.lean` gives a reason for:

  ```sh
  sudo apt install llvm python3       # llvm-mc reads the same bytes, to see if it agrees
  lake env lean --run scripts/chips/StepsX86.lean | scripts/chips/steps_x86.py      # the instructions
  lake env lean --run scripts/chips/CasesX86.lean | scripts/chips/compare_x86.py    # the functions
  ```

- **Linux:** what we say about it, next to the Linux of your own computer, and whole programs one instruction at a time next to what Lean says:

  ```sh
  sudo apt install binutils python3   # readelf reads the same files, to see if it agrees
  lake env lean --run scripts/chips/CasesLinux.lean | scripts/chips/compare_linux.py
  ```

- **Arm:** on an Arm computer with Linux, this uses its own chip, and anywhere else an emulator:

  ```sh
  sudo apt install llvm python3       # and qemu-user for the emulator
  lake env lean --run scripts/chips/StepsArm.lean | scripts/chips/steps_arm.py
  lake env lean --run scripts/chips/CasesArm.lean | scripts/chips/compare_arm.py
  ```

- **WebAssembly:** this asks every engine that your computer has: Chrome's, also the one in Node, Firefox's, and Safari's, which Linux has as `jsc`:

  ```sh
  sudo apt install llvm python3 nodejs libjavascriptcoregtk-bin
  lake env lean --run scripts/chips/CasesWasm.lean | scripts/chips/compare_wasm.py
  ```

- **Ordinary Lean programs** that other people wrote, with their answers next to the ones from Lean's own compiler. [Corpus](../Corpus/README.md) says how that works:

  ```sh
  python3 -I scripts/corpus/corpus.py build
  python3 -I scripts/corpus/corpus.py check
  ```

- **The Lean in the README and the chapters:** is it what's in the code?

  ```sh
  printf 'import Snippets\nrun_cmd Snippets.check' | lake env lean --stdin
  ```

`site/data.py` writes down what [the website](../CONTRIBUTING.md#the-website) shows about LeanLean, and `site/Links.lean` reads the proofs for that.
