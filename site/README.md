# The site

The source of [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz): what LeanLean is for, a map of its ideas and proofs, Game of Life, and the chat log.

- **`index.html`:** the page. It goes on the site as it is.
- **`film.txt.gz`:** what the Game of Life program wrote to the screen, byte by byte. The first page and the one about Game of Life play it back, so no script there knows the rules. When the demo changes, the check on GitHub runs the program again and compares, and so does the one that looks at the demo once a day.
- **`map/`:** the map's program, in Rust. It works out what shows and where, draws it, and knows what's under your finger.
- **`map.js`:** what's between that program and the browser: the canvas, the mouse, touch and keys.
- **`wide.js`:** what a note shows when it's opened wide: the steps next to their words. `notes.py` makes its data with the proof explorer.
- **`explorer.js`:** the machine code in a wide note, and which part of the function made which instructions.
- **`colors.js`:** the colors of the Lean and the math, in a note on the map and on the first page. A name that stands in both has the same color in both.
- **`drawing.js`:** shows a drawing in the chat log the way the chat does, and lets nothing in it run.
- **`ideas.json`:** what's on the map, written by hand: what's built, what has to be trusted without a proof, the words for both, and which definitions belong to them.
- **`road.json`:** the board on the first page, written by hand: what has to be built before Lean itself compiles, and what each of those needs first.
- **`../board/`:** a longer text for each note on that board, for somebody who wants to build it.
- **`road-count.json`:** the numbers on that board. They come from a count, and nobody writes them by hand.
- **`since.json`:** the page since the first day: each piece that got built, and how much of Lean compiled at a few moments. **`since.js`** draws it.
- **`storage/worker.js`:** what gives the page the chat log and the tasks, below.
- **`make.py`:** puts the site together. It reads the links between definitions and proofs, and the machine code, out of the compiled library, with `scripts/site/Links.lean`.
- **`checked.py`:** finds the newest version of main that has all its proofs checked, for the job on GitHub.
- **`put.py`:** puts main online from a folder where it has passed the full check. That's how new proofs get on the map.
- **`fonts/`:** the fonts, so that nothing on the page comes from anybody else's server. `OFL.txt` has their license.
- **`card.png`:** the picture that shows when somebody shares a link.

## How it gets online

**For now, only `site/put.py` puts anything online,** the page too. GitHub's job for it has been switched off since December 31, 2026, like nearly all the others. What this part says about that job is for when it's on again.

After each merge into main, a job on GitHub (`.github/workflows/site.yml`) makes the site and puts the finished files on the branch `site`. Cloudflare serves what's there, as it is, and only at leanlean.fillinger.xyz: `make.py` writes the settings for that, `wrangler.json`, next to the page. That branch gets written over each time, so never change anything on it.

That job never checks a proof. So the site has two parts, and each may come from another version of main:

- **The page** is the newest one, a few minutes after its merge.
- **What the map says** about definitions, proofs and what's built comes from the newest version that has every proof checked. The map's help names that version.

For new proofs on the map, somebody has to check them. After a merge that changes Lean, do this in the folder where that version passed [the full check](../CONTRIBUTING.md#before-and-after-a-merge):

```sh
git fetch origin main && git checkout --detach origin/main
python3 -I site/put.py
```

It asks Lake if everything has passed there for these very files, and stops if not. It doesn't build Lean itself. Then it makes the whole site out of that build and writes it to the branch `site`, with the list of what's checked. That takes about 12 minutes. Later runs of the job take the list from there. You can also have GitHub check main, as [CONTRIBUTING.md](../CONTRIBUTING.md#checks-on-github) says. The job runs again when that's done, and then the map has the new proofs too.

`ideas.json` says what's built, so a change to it that comes after new Lean waits for the check of that Lean. If nothing in Lean changed since the last check, it doesn't wait. And when one merge changes both Lean and the page, the page waits too, with every change to the page after it. So give a change to the page its own pull request. The main README and the chapters in `Snippets` hold nothing back, because no check of the proofs looks at them. `make.py` takes the math and the English of a definition from there only if all the Lean above them stands in the checked version, word for word. Otherwise it leaves them out and says so.

The list of links between proofs, with the machine code in it, is kept next to the finished site, in `proofs.json.xz`. That's why most runs need no Lean.

If something in `ideas.json` doesn't fit the code any more, the job fails and says what. The last good site stays up until that's fixed.

The label `check on GitHub` has a pull request that changes the site tried with the same older proofs that it'd meet right after the merge. So one that the site couldn't be made from fails there. No merge waits for that, so put the label on before you merge something that changes the site, and look at what it says.

If it changes nothing but the site, no Lean gets built for it, and the answer is there after a few minutes. Main can have newer Lean that isn't checked yet. Then `fits.py` says which parts of the change have to wait for that, and only what's wrong in any case fails.

If the site still can't be made after a merge, the last good one stays online, and an issue called "The site stopped updating" opens by itself. It closes again once the site can be made.

## The board on the first page

It shows the way from today to Lean itself, with a note for each thing that has to be built first, and three flags: a proof checker, any Lean program, and Lean itself. `road.json` has it, and `make.py` puts the numbers in.

Each note is also an issue on GitHub that people can claim, with a longer text from `board/` that says where to start and when it's done. [CONTRIBUTING.md](../CONTRIBUTING.md) says how that goes. The files here are the list, and `.github/board.py` makes the issues from them after each merge. So nobody keeps two lists, and a change to an issue by hand gets written over.

**When a note is started or built:**

- **Started:** claim it on GitHub, with `/claim` and the name of your branch. We do that too. The page shows it as started the next time that the site gets made. If we've started one and stopped, it gets `"state": "held"`, and `"doing"` is for what nobody can claim: work that was going on before the issues were there, or that never ends, like the daily reviews. That kind has no issue and no file.
- **New:** give it a file in `board/` with its `id` as the name. If several people can work on it side by side, give it `parts`. Then each part is an issue with a file of its own, and the page still shows one note. `"first": true` marks one that's good to start with.
- **For later:** what no flag needs goes under `later`, at the end of `road.json`. It has a file in `board/` and an issue like the others, but no `stop` and no `step`. The page shows it under the way to Lean, and it doesn't count as something that's left before Lean compiles. Its issue has the label `later`, and only the owner can claim it. When it's needed on the way after all, move it to `pieces`. When it's built, it goes off the board like the others, and not into `since.json`.
- **Built:** in the same pull request, take the note out, with its file in `board/`, and its name out of the `needs` of the others. If a visitor should know about it, add it to `today`, with the part of the map that it's about. And put it at the end of `pieces` in `since.json`, as [the next section](#the-page-since-the-first-day) says. Its issue closes after the merge, with the name of whoever claimed it. If nobody did, it gets the names from the commit that took the file out: its author, and everybody in a `Co-authored-by`. So if you finish what a friend began, put the friend in there.
- **Another name:** move its file with `git mv`. The old issue closes without a name, because nobody has built it, and the new name gets an issue of its own.
- **Which notes can start:** nobody writes that down. A note without anything in `needs` can, and `make.py` works it out.

`make.py` stops if a note has no file in `board/`, if it needs something that isn't there, or that only comes after a later flag, if something on the way needs a note that's only for later, or if two notes wait for each other.

**The numbers** in `road-count.json` are from a count over all of Lean, and the page says from which day and which version. So they can be a little behind the notes. Three things go into it:

- **What each function of Lean needs:** a script reads the code that Lean's own compiler keeps for each one, and follows every call.
- **How many compile:** the compiler tries functions picked at random, with 15 seconds for each. The page says how sure that makes the number.
- **Ordinary programs:** the same for programs from Lean's own tests and from HumanEval, and the list in `Corpus/`.

The scripts for it aren't in the repository yet. Words in `road.json` ask for a number by its name, like `{random}`, so nothing there has to be changed after a new count.

## The page since the first day

[leanlean.fillinger.xyz/#since](https://leanlean.fillinger.xyz/#since) shows the way that's behind us, with a note for each piece on the day when it went into main, and a curve of how much of Lean compiled. The board on the first page has the link. What's still to build comes from the board, so nobody writes it down twice.

**A piece** in `since.json` is something new that the compiler can do, or that it can't do without, on the way to Lean itself. A mistake that got fixed isn't one, and neither is anything that Lean itself doesn't need. Each one has:

- **`name` and `what`:** a few words, and a sentence or two.
- **`at`:** when it was merged, in UTC. The newest one comes last.
- **`prs`:** the pull requests, each with a simple name.
- **`plan`:** the step in the order of work that the README had at the start, if it stood there by the end of December 26, 2026. No new piece gets one, and the page shows how much turned up after it.

**A count** has the version, how many of the random and the easier functions compiled, and what that makes for all of Lean, with the range. The same functions get tried each time, so the numbers can be compared. After a new count, `road-count.json` and the last line here change together, and `make.py` stops if they don't agree.

## The map

The map runs as WebAssembly, on a canvas that fills the window. `map/` becomes one file, `map.wasm`, and that file isn't in the repository: the job builds it from the source each time, with the Rust that `map/rust-toolchain.toml` names and no packages from outside. The same Rust always makes the same bytes. So you can check the file on the site: `make.py` prints its SHA-256, on your computer and in the job on GitHub.

- **`graph.rs`:** what's folded, and so what shows.
- **`layout.rs`:** where each box goes.
- **`pen.rs`, `text.rs` and `board.rs`:** the strokes, the letters and how they make up a picture.
- **`tiles.rs`:** the board in pieces, so that moving it costs next to nothing.
- **`app.rs`:** the camera, and what a click, a pinch or a key does.
- **`lib.rs`:** the way in and out.

`map.js` sends it the graph and what your fingers do, and gets back lists of lines and letters. It hands them to the graphics chip (WebGL 2) as they are, and the chip keeps them. All else on the page is normal HTML: search, the sheet with the details, and the same map as a list, for screen readers and for browsers that can't draw it.

On a phone, the list comes first, in the same two parts, and the map's program only gets loaded when somebody asks for the drawing. An orange number next to a part says how many things it depends on without a proof. Next to one of those, it says how many parts rest on it.

Three things keep it smooth, also with everything unfolded:

- **Tiles:** the board is cut into squares, and the list for each one gets made once, a few in each picture and ahead of where you're going. When you drag, the chip draws the same lists in another place.
- **Letters:** the browser draws each letter once. `text.rs` works out how far each point is from the letter's edge, and from that the chip draws it sharp at any size. So nothing gets drawn again when you zoom.
- **Faint links:** with everything unfolded there are tens of thousands. They get drawn into a picture that's a little larger than the screen, and that picture moves along.

Press T on the map to see how long its pictures take, on your browser and your graphics chip.

`cargo test` in `map/` tries it without a browser.

This could become the first real use of LeanLean's own compiler, once WebAssembly is one of its targets: only numbers and a few bytes of memory go in and out, and the browser gives it just three functions.

The map shows what's there, in two halves with a wide orange border between them. In front of it is what's built. Behind it is what all of that depends on and nobody has proved: our descriptions of the chips and of Linux, Lean's checker, the hardware and a few more. Plans aren't on the map. They're on the board on the first page, and under "Still open" in the chapters in `Snippets`.

Each orange line over the border says that a part rests on something that isn't proved. Lean gives those lines, as far as it can: `make.py` follows what a theorem says, and the definitions in it, but not its proof. If that needs our description of a chip, the theorem is only as good as the description. Where Lean can't see it, `rests` in `ideas.json` names it by hand. A feature of the compiler gets its lines from the compiled functions in the tests that `tried` names.

Only the library goes on the map: what's in `LeanLean/`, and the checks that go over it. Tests, examples and programs don't, and `make.py` stops if one gets in. An idea that's only shown by an example needs a definition or a theorem from the library in its place. The tests that back an idea can stand under `tried` in `ideas.json`. `make.py` looks if they're still there, and the page doesn't show them.

## The wide note

Every note can be opened wide. Then it goes on where the narrow one stops:

- **Step by step:** each way that a function can go, or each step of a proof, with what Lean has on the left and what somebody wrote about it on the right. If there are no words for a step, it says so. If the proof about a function goes the same ways as the function, the two are told together, so nothing stands there twice.
- **What else is proved about it:** the other claims. Each one opens to its conditions and its steps.
- **The machine code:** for each function that LeanLean compiles, x86-64 and Arm next to each other, and which part of the function made which instructions. The claims about these bytes stand under it.

The steps and the words come from the [proof explorer](../explorer/README.md). `notes.py` makes them small enough for the web: `pages/` has one file for each Lean file, and a note only loads the ones that it needs.

**Notes without a box.** Thousands of definitions and claims have no box, because the map would be full of them. They still have a note. The search finds them, and so do links from other notes. The map then goes to the nearest box: the part that a compiled function belongs to, or else the first thing with a box that needs this one. `things.json` is the list of them all.

**The machine code.** `scripts/site/Links.lean` reads three things out of Lean for it:

- **Which step made which instruction:** it goes through the compiler's own steps for a function and puts their instructions together again. If that isn't the proved code, byte by byte, it stops with an error.
- **Which part of the function a step stands for:** the proof of each compiled function has the Lean term in it that a step stands for. If exactly one place in the function says that, the two get the same color. If no place does, or more than one, the step gets no color. It never guesses.
- **The words for each instruction:** these are the ones that `scripts/chips/compare_x86.py` and `scripts/chips/compare_arm.py` check against LLVM.

A function that makes new values gets a second version first, which also takes care of the memory. The steps come from that one, so there the colors stop at the steps.

`make.py` writes a file for each compiled function into `code/`, and `graph.json` has the list. A function belongs to the parts of the map whose `tried` in `ideas.json` names it or its file. Nobody writes a list of functions, and nothing gets compiled in the browser.

**Who makes it.** Only `put.py` runs the proof explorer, because that needs the finished build. It keeps the result in `notes.json.xz`, next to the finished site. The runs on GitHub take it from there, so what a wide note says can be older than the rest until somebody runs `put.py` again. The links to the code know which version it's from.

## Game of Life

It's made with the library, so it has a page of its own. The recording comes from `film.txt.gz`. Press a cell, and the page counts its neighbors in that picture and shows which line of the rules it is.

The pieces of the proof are the list `life` in `ideas.json`: which definitions and theorems, what each one is for, and where it stands. `life.json` has them with their code, their math and the links between them, read out of Lean. It's a file in here, because the normal build leaves the demo out. After a change in `Demo/` or in that list, this writes it again:

```sh
lake build DemoChecks && python3 -I site/make.py --demo
```

`put.py` does the same each time, with the compiler as it is then, and nothing goes online if a proof doesn't hold or something else comes out. The page links to the last version that changed `Demo/`, and those files are still the same.

## The chat log

The chat and the tasks aren't files in this repository. The page reads them from `/log/chat.json` and `/log/tasks.json`, and those come from a small store at Cloudflare. So a new message shows up without a merge.

- **In:** after the chat has been checked for anything that shouldn't be public, both files go out sealed, as the one file on the branch `log-data`. That branch always has a single commit, so never change anything on it.
- **Kept:** `storage/worker.js` runs at Cloudflare as `leanlean-log`. It looks at that branch every ten minutes, opens what's new and keeps it. Only it has the key.
- **Out:** visitors can only read.

Pictures from the chat travel the same way, and the page reads them from `/log/pictures/`. Each one gets looked at before it goes out. When a message is taken down, its picture leaves the store too.

A drawing is a piece of HTML or SVG that Claude wrote in the chat, and `chat.json` has its code. `drawing.js` never puts that code on the page. It has the browser read it in a document where nothing runs or loads, and builds a new drawing from the elements and attributes on its lists. A drawing with anything else in it, like a script, shows up as its words. The new drawing goes into a shadow root, so its styles stay inside. The colors and the boxes are the chat's own.

The tasks panel shows the tasks as they stood at the message you've scrolled to, worked out from when each step started and finished. Where nobody wrote down when a step started, it only shows up once it's done.

## See it on your own computer

You need Lean, and [Rust](https://rustup.rs) for the map. Without Rust, the page shows the list.

```sh
lake build
python3 -I site/make.py /tmp/site
python3 -m http.server -d /tmp/site
```

Then open http://localhost:8000. The chat log only loads on the real site, unless you save its two files from there into `/tmp/site/log`.

## When something gets built or decided

Change `ideas.json`. A part goes in once it's on main, so there are only two kinds:

- **`ideas`:** what's built. `on` names the files of the library that show it. `gap` says what its limits are. If it's a tool or a check and not a proof, `how` says so, and `unproved` says why nobody has to trust it, or who does.
- **`trusted`:** what isn't proved, and what everything else depends on. Each one needs `does` (what we trust), `why` (why there's no proof), `wrong` (what happens if it's wrong) and `tested` (how far it's checked). `on` and `defs` name the definitions in the library that say it, and Lean's links to those become the lines over the border. For something without a definition, `marks` or `rests` do that. A theorem that says one of the names under `unless` doesn't count: where values go inside a whole program is up to us, and not to Lean's runtime.

The goal itself stands once, in `goal` at the top of the file, and the map shows it on its first note. Everything else in `ideas` and `trusted`, and every definition under `defs`, says how the goal needs it, right after what it's for. That's one of these two:

- **`goal`:** how our goal needs this, or what would go wrong without it. If another part needs it and the goal needs that one, say so. A sentence that would fit any other part as well says nothing.
- **`extra`:** what it's there for, if compiling Lean doesn't need it. Lean can help to find out: it knows if the code for lists, strings and the like really uses something.

`make.py` stops if one has neither, or both.

Plans aren't in there. They're on [the board](#the-board-on-the-first-page).

A part with a proof behind it can tell that proof step by step, for people who don't read Lean. That's `proof`, a list with one or more of these:

- **`of`:** the theorem, and **`name`:** a title, if there's more than one.
- **`show`, `start` and `end`:** what we want to show, what we start from, and where that ends.
- **`steps`:** each one has `say`, what's true now, and `why`. `by` names the theorems and definitions that the step goes by, and `see` the parts of the map. If one of those is trusted and not proved, it's the step that needs it, and it gets the orange border. `code` and `math` show the same thing twice, in Lean and in math.

- **`names`:** what the names mean that only this text uses, like the `x'` of a loop's next turn. For any other name, the page finds that by itself: in the code next to it, in the notes, or under `names` at the top, where the common ones are. `make.py` stops if a step uses a name that nobody explains.

Read the Lean proof first, and tell how that one goes. `make.py` knows from Lean what a proof uses, so it stops if a step goes by something that this proof doesn't use any more. It can't tell if the words are right.

Every file in `LeanLean/` has to belong to one of them, so a new file there needs a place in `ideas.json`. That's what makes the job fail most often. Definitions under `defs` need their math and plain English, from the comment in the code, the README, a chapter in `Snippets` or right there.

In all these texts, a name from Lean goes in backticks, and a word that isn't one doesn't. The page puts each name on a tile, in the color that it has in the code next to it, and shows what it means when you point at it or press it. Most names are English words too, so without the tile nobody can tell.

Solid links on the map come from Lean. Dashed ones are the `kids` in `ideas.json`.
