Core, Alloc and System are what compiled code needs while it runs. Base and Kit are on top of them, and they're for whoever writes a program. Base has what most programs want. Kit has one bigger job each: reading a web page, or handing out the files in a folder.

The end goal in the README is this website in a Lean browser, from a Lean server, on a Lean operating system. Those have to be built out of something, and Lean doesn't have all of it.

The name is short like the others, and says that you build something with it. On December 31, 2026, no package in Lean's list, [Reservoir](https://reservoir.lean-lang.org/), was called that.

## What makes it different from Core, Alloc and System

- **Nothing in LeanLean imports it.** If `compile_def` needs something, or our runtime does, it belongs in one of those three.
- **It's ordinary Lean.** Its files import only Lean and Base, and Base imports only Lean. So anybody can use the two with normal Lean, and `compile_def` compiles them like any other Lean. Base never uses Kit.
- **It starts empty.** By rule 8 in `CONTRIBUTING.md`, a thing goes in when one of our own programs uses it. That's why this waits for "Any main: read, print, and say what went wrong": before that, our programs can't read anything.

## What's there already

This is how it was on December 31, 2026. Our rule 1 says to use Lean's way if there is one, so look here before you write something.

- **Lean 4.37 itself:** an HTTP/1.1 server (`Std.Http`), JSON (`Lean.Json`), reading Markdown (`Lean.Data.Markdown`), dates and times (`Std.Time`), hash maps and trees (`Std.Data`). It can write HTML (`Lean.Html`), and reads it only as a part of Lean code, so it has nothing that reads a web page. There's no HTTP client that somebody could call, though the part about the protocol can take the client's side too.
- **[Batteries](https://github.com/leanprover-community/batteries),** the "batteries included" library for Lean: heaps, union-find, more kinds of lists and trees, tactics, and many small theorems. It has nothing about web pages or networks.
- **Other people's, with proofs:** [lean-zip](https://github.com/kim-em/lean-zip) packs and unpacks like zlib. [bitmap](https://github.com/varosi/bitmap) reads and writes PNG pictures. [Silmaril](https://github.com/hiloopai/silmaril-lean/blob/main/docs/projects/formats/html-browser.md) reads HTML the way browsers do, without tables, scripts and styles so far. We've only read what they say about themselves, and haven't compiled any of them.

## HTTP is Lean's own code

We built Lean's server with Lean's own compiler, and it answers. We also followed every call from `Std.Http.Server.serve`, through 3,337 pieces of code that Lean's compiler makes out of it. Under them is some C, next to what every Lean program needs, like strings and arrays. The names in quotes are pieces on this board.

- **The network:** 15 functions in C, on top of the library libuv. Linux has to open a door for others to connect to (a socket), let them in, read, write, and wait for many of them at once. **No piece on the board is about that yet,** so it needs one of its own when it's time.
- **Tasks and promises:** "Tasks, worked out on the spot". Today Lean's server uses several threads. As far as we can tell, it doesn't need them for right answers, so "Real threads and locks" can wait. One thread could wait for Linux, and keep the promise that somebody waits for when an answer comes. Nobody has tried that.
- **Timers and the clock:** "Time, random numbers, other programs" has the clock. The timers are three more functions on top of libuv.
- **IP addresses as text:** four small functions in C. They could be written in Lean.
- **And what Lean itself needs too:** "Making a ByteArray, and the bytes of a string", "Lean's hash functions", "Values that are made when Lean starts", "Values that are worked out later" and "Memory that grows".

**The protocol is apart from the network.** `Machine.step` in `Std/Http/Protocol/H1.lean` gets bytes and gives bytes, and asks the system for nothing. Only the four functions for addresses are still C there, next to what's in Lean's runtime for everybody. So it can compile long before there's a network.

The server speaks no HTTPS. That takes cryptography, and "Constant time, as a promise with a proof" is about one part of it.

## What "with its proofs" means

- **For everything in here:** each function says in math and in plain English what it promises, and the proof is there. Nothing is `partial`, and nothing panics.
- **For reading HTML:** the [standard](https://html.spec.whatwg.org/multipage/parsing.html) also says what to do with a page that's full of mistakes. So every text gives a page. Reading what we wrote gives the same page back, for the pages where that's possible. That we follow the standard can't be proved, because it's written in English. So its rules go into Lean as they stand there, and we compare with the [tests that browsers use](https://github.com/web-platform-tests/wpt).
- **For an HTTP server:** whatever bytes come in, it goes on, and needs no more memory than somebody allowed. It never takes two requests for one, or one for two. And whoever hands out a folder never hands out a file from outside of it. What the network does can't be proved: any bytes can come in, at any time.

**Lean's own server makes that hard.** 25 functions in `Std.Http` are `partial`, and 20 of them are in the protocol. Lean's logic knows nothing about what such a function does, and `Machine.step` uses them. So today nobody can prove in Lean what the server answers. There are two ways: a claim about [what comes of their text](https://github.com/colsephiroth/leanlean/blob/main/Snippets/Compiler.md#partial-functions), as we have it for other `partial` functions, or the same functions in a form where Lean sees that they end. The second one would be a change in Lean, so don't open anything there without asking @colsephiroth.

## What to settle first

- **Base or Kit?** For now, Base is for what most programs use, and Kit for one bigger job each. "Base: a small library that most programs can use" has the line between them, and it isn't settled for good.
- **In this repository, or in one of its own?** We'd begin here, as a library that the normal build leaves out, like the demo. Then it always goes with the version of Lean that we use, and it shows at once if a change to the compiler breaks something. But whoever wants only this has to download all of LeanLean. It can move once somebody else uses it.
- **May it use what other people wrote?** We'd say yes, if it has proofs that con-leche accepts and a license that fits. Then Kit holds only what nobody has. The price is that all of them have to go with the same version of Lean.
- **Which program is first?** We'd take the server for this website. HTTP is there, so the first thing in Kit would be small: from the address that somebody asks for to a file in a folder. Reading HTML comes with the browser.

## Where to start

- **Lean's server:** the top of `Std/Http.lean` has a small example. `Std/Http/Transport.lean` has `Mock`, a connection without a network, so everything but the network can be tried with it.
- **What's under it:** `src/runtime/uv/tcp.cpp` and `timer.cpp` in Lean's source, and `LeanLean/Machine/X86/Linux.lean` for what we say about Linux.
- **A library of its own in the build:** `Demo` and `DemoChecks` in `lakefile.toml`. `fromBelow` in `Checks.lean` checks who imports whom, and it doesn't know about a library outside of `LeanLean` yet.

## Done when

- One of our own programs uses something from it, and compiles whole.
- What's in it has its math, its plain English and its proofs, and con-leche has accepted them all.
- It builds with Lean and Base alone. If one of its files imports something else from LeanLean, or if Base or anything else in LeanLean imports one of them, the build stops. Try both once, and say so in the pull request.
- The README says what it's for, under "Where everything is".
