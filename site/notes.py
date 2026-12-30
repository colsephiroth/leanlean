"""What a note on the map shows once it's opened wide: the steps of each function and each proof, next to the words that somebody wrote about them.

make.py uses this. All of it comes from the proof explorer, the tool in `explorer/`, which reads the finished build and says which words belong to which step. This only makes it small enough for a web page:
- `pages/MODULE.json` has all there is about the things in one Lean file. A note loads the ones that it needs.
- `things.json` is the list of everything, for the search. Most of it has no box on the map, so the list also says which box is the nearest.
- `notes.json.xz` keeps all of it next to the finished site, so that a run on GitHub, which has no Lean, can use it again.
"""
import collections, json, lzma, os, re, subprocess, tempfile

def read(folder):
    """The explorer's own files: one line of JavaScript for each thing, with JSON in it."""
    out = {}
    for f in sorted(os.listdir(os.path.join(folder, "items"))):
        with open(os.path.join(folder, "items", f), encoding="utf-8") as h: s = h.read()
        d = json.JSONDecoder().raw_decode(s[s.index(",") + 1:])[0]
        out[d["name"]] = d
    return out
def explore(root):
    """Run the explorer on what's built in `root`."""
    tool = os.path.join(root, "explorer")
    with tempfile.TemporaryDirectory() as folder:
        for a in (["lake", "build", "explorer", "Explorer"], ["lake", "exe", "explorer", "--project", "..", "--out", folder]):
            r = subprocess.run(a, cwd=tool, capture_output=True, text=True)
            # Words that don't fit are for the check of a pull request. Here, the note says so in that place.
            if r.returncode and not os.path.exists(os.path.join(folder, "list.js")) and a[1] == "exe" or r.returncode and a[1] == "build": raise SystemExit(f"The proof explorer didn't run: {(r.stdout + r.stderr)[-2000:]}")
        return read(folder)

flat = lambda t: " ".join((t or "").split())
def follows(f, c):
    """Does this proof go exactly the ways that the function goes, in the same order? Then the note tells the two together."""
    ways, steps, last = f.get("ways") or [], c.get("steps") or [], f["name"].split(".")[-1]
    return bool(ways) and len(ways) == len(steps) and re.search(rf"\bfun_(?:induction|cases) (?:\S+\.)?{re.escape(last)}(?![\w'?!.])", c.get("proof") or "") is not None \
        and all(s.get("kind") == "case" and flat(w["gives"]) in flat(s.get("says")) for w, s in zip(ways, steps))

KEEP = ("name", "kind", "module", "line", "code", "doc", "docs", "private", "ways", "conds", "steps", "goes", "says", "uses", "read")
def small(items):
    """Only what a note shows. The machine code has files of its own, in `code/`."""
    out = {}
    for n, d in items.items():
        x = {k: d[k] for k in KEEP if d.get(k)}
        if d.get("problems"): x["problems"] = [{k: p[k] for k in ("part", "label", "wrong") if p.get(k)} for p in d["problems"]]
        # The claims about it that somebody wrote, the ones with words first. The one that goes the same ways as the function leads.
        near = [a for a in d.get("about") or [] if a in items and items[a]["kind"] == "theorem" and not a.endswith(".native_eq")]
        lead = next((a for a in near if follows(d, items[a])), None)
        near.sort(key=lambda a: (a != lead, not items[a].get("docs")))
        if near: x["near"] = near
        if lead: x["lead"] = lead
        out[n] = x
    return out

FEW = 8        # So many claims about one thing get told in its note. The others get a link.
def write(folder, commit, items, box, functions, files_of):
    """`box` says which number on the map something has, if it has one, and `functions` which file in `code/`. `files_of` has the parts of the map, each with the Lean files that show it."""
    modules = sorted({d["module"] for d in items.values()}); at = {m: i for i, m in enumerate(modules)}
    by = collections.defaultdict(list)
    for n, d in items.items():
        for m in dict.fromkeys(d.get("says", []) + d.get("uses", [])):
            if m in items and m != n: by[m].append(n)
    down, up = lambda n: items[n].get("says", []) + items[n].get("uses", []), lambda n: by[n]
    def nearest(n):
        """The box to show for something that has none. For a claim that's the first one that it goes back to, and for everything else the first one that needs it. A compiled function counts too, because it belongs to a part of the map."""
        if n in functions: return functions[n]["ideas"][0]
        for next_ in (down, up) if items[n]["kind"] == "theorem" else (up, down):
            seen, todo = {n}, collections.deque([n])
            while todo:
                for m in next_(todo.popleft()):
                    if m in seen or m not in items: continue
                    if m in functions: return functions[m]["ideas"][0]
                    if m in box: return box[m]
                    seen.add(m); todo.append(m)
        # Nothing leads there, so the file says it: the part that this file belongs to, or else a box out of the same file.
        file = items[n]["module"].replace(".", "/") + ".lean"
        return next((i for i, l in files_of.items() if file in l), None) or next((box[m] for m in items if m in box and items[m]["module"] == items[n]["module"]), "leanlean")
    kinds = sorted({d["kind"] for d in items.values()})
    rows = []
    for n, d in items.items():
        wide = bool(d.get("ways") or d.get("steps") or d.get("near") or n in functions)
        rows.append([n, at[d["module"]], kinds.index(d["kind"]), box.get(n, -1), nearest(n) if n not in box else -1, bool(d.get("docs")) + 2 * wide])
    dump = lambda path, x: open(os.path.join(folder, path), "w", encoding="utf-8").write(json.dumps(x, ensure_ascii=False, separators=(",", ":")))
    os.makedirs(os.path.join(folder, "pages"), exist_ok=True)
    dump("things.json", dict(commit=commit, few=FEW, modules=modules, kinds=kinds, rows=rows))
    files = collections.defaultdict(dict)
    for n, d in items.items():
        files[d["module"]][n] = {**{k: v for k, v in d.items() if k not in ("name", "module")}, **(dict(by=by[n][:24], byAll=len(by[n])) if n not in box and by[n] else {})}
    for m, x in files.items(): dump(f"pages/{m}.json", x)
    return len(rows), sum(os.path.getsize(os.path.join(folder, "pages", f"{m}.json")) for m in files)

def load(path):
    with lzma.open(path) as f: return json.loads(f.read())
def keep(path, commit, items):
    with lzma.open(path, "wb") as f: f.write(json.dumps(dict(commit=commit, items=items), ensure_ascii=False, separators=(",", ":")).encode())
