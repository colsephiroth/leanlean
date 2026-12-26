# The site

The source of [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz): what LeanLean is, a map of its ideas and proofs, and the chat log.

- **`index.html`:** the whole page, with no build step.
- **`ideas.json`:** the ideas on the map, written by hand: their states, their words, and which definitions belong to them.
- **`make.py`:** puts the site together. It reads the links between definitions and proofs out of the compiled library, with `scripts/Links.lean`.
- **`card.png`:** the picture that shows when somebody shares a link.

## How it gets online

After each merge into main, a job on GitHub (`.github/workflows/site.yml`) makes the site from scratch and puts the finished files on the branch `site`. Cloudflare Pages serves what's there, as it is. That branch gets written over each time, so never change anything on it.

If something in `ideas.json` doesn't fit the code any more, the job fails and says what. The last good site stays up until that's fixed.

## See it on your own computer

```sh
lake build
python3 -I site/make.py /tmp/site
python3 -m http.server -d /tmp/site
```

Then open http://localhost:8000.

## When something gets built or decided

Change `ideas.json`. Each idea has one of five states:

- **`built`:** it's on main, and `on` names the files that show it. `gap` says what's still missing, and then the page says "Built in part".
- **`progress`:** somebody is working on it, and it isn't on main yet.
- **`scope`:** the README has it as something to build, and nobody has started.
- **`idea`:** written down, but not decided.
- **`out`:** put off, or left out for good. `until` says when it comes back.

Every file in `LeanLean/` has to belong to an idea, so a new file there needs a place in `ideas.json`. That's what makes the job fail most often. Definitions under `defs` need their math and plain English, from the comment in the code, the README or right there.

Solid links on the map come from Lean. Dashed ones are the `kids` in `ideas.json`.
