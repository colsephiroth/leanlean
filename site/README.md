# The site

The source of [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz): what LeanLean is, a map of its ideas and proofs, and the chat log.

- **`index.html`:** the page. The only thing that gets filled in is the size of Game of Life, from `costs.txt`.
- **`film.txt.gz`:** what the Game of Life program wrote to the screen, byte by byte. The page at the top plays it back, so no script there knows the rules. To make it again: `lake exe program`, and then `./life | gzip -9n > site/film.txt.gz`.
- **`map/`:** the map's program, in Rust. It works out what shows and where, draws it, and knows what's under your finger.
- **`map.js`:** what's between that program and the browser: the canvas, the mouse, touch and keys.
- **`colors.js`:** the colors of the Lean and the math, in a note on the map and on the first page. A name that stands in both has the same color in both.
- **`drawing.js`:** shows a drawing in the chat log the way the chat does, and lets nothing in it run.
- **`ideas.json`:** the ideas on the map, written by hand: their states, their words, and which definitions belong to them.
- **`storage/worker.js`:** what gives the page the chat log and the tasks, below.
- **`make.py`:** puts the site together. It reads the links between definitions and proofs out of the compiled library, with `scripts/Links.lean`.
- **`checked.py`:** finds the newest version of main that has all its proofs checked, for the job on GitHub.
- **`fonts/`:** the fonts, so that nothing on the page comes from anybody else's server. `OFL.txt` has their license.
- **`card.png`:** the picture that shows when somebody shares a link.

## How it gets online

After each merge into main, a job on GitHub (`.github/workflows/site.yml`) makes the site and puts the finished files on the branch `site`. Cloudflare Pages serves what's there, as it is. That branch gets written over each time, so never change anything on it.

The job doesn't wait for the proofs. Another one checks those, and that takes much longer. So the site has two parts, and each may come from another version of main:

- **The page** is the newest one, a few minutes after its merge.
- **What the map says** about definitions, proofs and what's built comes from the newest version that has every proof checked. The map's help names that version. When main's check is done, the job runs again, and then the map has the new proofs too.

`ideas.json` says what's built, so a change to it that comes after new Lean waits for the check of that Lean. If nothing in Lean changed since the last check, it doesn't wait. And when one merge changes both Lean and the page, the page waits too, with every change to the page after it. So give a change to the page its own pull request.

The list of links between proofs is kept next to the finished site, in `proofs.json.xz`. That's why most runs need no Lean.

If something in `ideas.json` doesn't fit the code any more, the job fails and says what. The last good site stays up until that's fixed.

## The map

The map runs as WebAssembly, on a canvas that fills the window. `map/` becomes one file, `map.wasm`, and that file isn't in the repository: the job builds it from the source each time, with the Rust that `map/rust-toolchain.toml` names and no packages from outside. The same Rust always makes the same bytes. So you can check the file on the site: `make.py` prints its SHA-256, on your computer and in the job on GitHub.

- **`graph.rs`:** what's folded, and so what shows.
- **`layout.rs`:** where each box goes.
- **`pen.rs`, `text.rs` and `board.rs`:** the strokes, the letters and how they make up a picture.
- **`tiles.rs`:** the board in pieces, so that moving it costs next to nothing.
- **`app.rs`:** the camera, and what a click, a pinch or a key does.
- **`lib.rs`:** the way in and out.

`map.js` sends it the graph and what your fingers do, and gets back lists of lines and letters. It hands them to the graphics chip (WebGL 2) as they are, and the chip keeps them. All else on the page is normal HTML: search, the sheet with the details, and the same map as a list, for screen readers and for browsers that can't draw it.

Three things keep it smooth, also with everything unfolded:

- **Tiles:** the board is cut into squares, and the list for each one gets made once, a few in each picture and ahead of where you're going. When you drag, the chip draws the same lists in another place.
- **Letters:** the browser draws each letter once. `text.rs` works out how far each point is from the letter's edge, and from that the chip draws it sharp at any size. So nothing gets drawn again when you zoom.
- **Faint links:** with everything unfolded there are tens of thousands. They get drawn into a picture that's a little larger than the screen, and that picture moves along.

Press T on the map to see how long its pictures take, on your browser and your graphics chip.

`cargo test` in `map/` tries it without a browser.

This could become the first real use of LeanLean's own compiler, once WebAssembly is one of its targets: only numbers and a few bytes of memory go in and out, and the browser gives it just three functions.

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

Change `ideas.json`. Each idea has one of five states:

- **`built`:** it's on main, and `on` names the files that show it. `gap` says what's still missing, and then the page says "Built in part".
- **`progress`:** somebody is working on it, and it isn't on main yet.
- **`scope`:** the README has it as something to build, and nobody has started.
- **`idea`:** written down, but not decided.
- **`out`:** put off, or left out for good. `until` says when it comes back.

Every file in `LeanLean/` has to belong to an idea, so a new file there needs a place in `ideas.json`. That's what makes the job fail most often. Definitions under `defs` need their math and plain English, from the comment in the code, the README or right there.

Solid links on the map come from Lean. Dashed ones are the `kids` in `ideas.json`.
