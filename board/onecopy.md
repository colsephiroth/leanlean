In Lean itself, a copy of the code with each function that gets handed around would make the program about 70 times as long.

## Where to start

- **How it is today:** `LeanLean/Compiler/Functions.lean`, "Where the code is": the code of the functions that can get handed around lies in one row, the text. Each of them brings along its own copy of everything it calls.
- **See it:** `#cost` of a function that makes a function with a `toString` in it. The list says how big the code is.
- **What helps:** functions that call each other lie in one piece of code since #195 (functions that call each other), and each one starts at a byte of its own. `Compile.Entry` and `ComesFrom` in the compiler are about that.

## Done when

- Two functions in one row that call the same third one share a single copy of it.
- The claims about them stay as they are, and `costs.txt` shows what got smaller.
