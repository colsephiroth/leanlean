#!/usr/bin/env python3
"""Write down what the website shows about LeanLean, as one file. The website has a repository of its own, leanlean-site, and this file is all that it gets from a build. So it needs no Lean, and nothing here has to know what the page looks like.

    python3 -I scripts/site/data.py FILE    write it, like /tmp/leanlean.json.xz. Everything has to be built before: `lake build`, and `lake build Demo`
    python3 -I scripts/site/data.py put     the same for main, and put it where the site gets it: on the branch `site-data`

EXPLORED can name a folder that the proof explorer has just written for these files, like in the full check. Then it doesn't run a second time.

`put` goes after a merge, in the folder where the full check passed. It doesn't check a proof itself. It asks Lake if `lake build` and `lake build DemoChecks` have passed here, for exactly these files, and if not, the site gets nothing.
The commit may be another one, like after a merge, as long as the files are the same. It has to be on main, and doesn't have to be the newest one there. The branch always has just one commit, and only somebody who may write to it can use this.

What's in the file:
- `form`: the number of this form, below. Whoever changes what's in here gives it the next number, and the site says that it can't read it until somebody has taught it the new one.
- `commit`, `date`, `subject`, `lean`: the version that this is about, and which Lean it has. `demo` has the commit and the date of the last change to Game of Life.
- `links`: what uses what, down to the axioms, and the machine code of each compiled function. Links.lean reads that out of the build, and says more.
- `notes`: each definition and each proof step by step, next to the words about it, from the proof explorer.
- `files`: every text file here, as it stands.
- `film`: what Game of Life wrote to the screen (Demo/film.txt.gz), in base64.
"""
import base64, json, lzma, os, re, subprocess, sys, tempfile
FORM = 1
# What each entry has in form 1. If one of these changes, the site can't read it any more, so this stops. Then FORM gets the next number, and this list the new names.
ENTRIES = {
    "ours": {"axioms", "doc", "end", "id", "kind", "line", "made", "module", "name", "says", "shown", "start", "uses"},
    "lib": {"axioms", "id", "kind", "module", "name"},
    "code": {"args", "arm", "bytes", "calls", "for", "lines", "name", "own", "starts", "steps"}}
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
def git(*a, at=ROOT): return subprocess.run(["git", *a], cwd=at, check=True, capture_output=True, text=True).stdout.strip()

# ---- what uses what
def links():
    mods = [f[:-5].replace("/", ".") for f in git("ls-files", "LeanLean/*.lean", "Tests/*.lean", "Demo/*.lean").split("\n")]
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/site/Links.lean", *mods], cwd=ROOT, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr or "Links.lean failed")
    found = json.loads(r.stdout)
    for kind, names in ENTRIES.items():
        for x in found[kind]:
            if x.keys() != names: sys.exit(f"Links.lean says something else about {x.get('id') or x.get('name')} now: {sorted(x.keys() ^ names)}. That's a new form, so look at FORM in scripts/site/data.py.")
    return found

# ---- the steps and the words, from the proof explorer
flat = lambda t: " ".join((t or "").split())
def follows(f, c):
    """Does this proof go exactly the ways that the function goes, in the same order? Then the note tells the two together."""
    ways, steps, last = f.get("ways") or [], c.get("steps") or [], f["name"].split(".")[-1]
    return bool(ways) and len(ways) == len(steps) and re.search(rf"\bfun_(?:induction|cases) (?:\S+\.)?{re.escape(last)}(?![\w'?!.])", c.get("proof") or "") is not None \
        and all(s.get("kind") == "case" and flat(w["gives"]) in flat(s.get("says")) for w, s in zip(ways, steps))
KEEP = ("name", "kind", "module", "line", "code", "doc", "docs", "private", "ways", "conds", "steps", "goes", "says", "uses", "read")
def small(items):
    """Without the machine code, because `links` has that, and without what only the explorer's own pages need."""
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
def read(folder):
    """The explorer's own files: one line of JavaScript for each thing, with JSON in it."""
    items = {}
    for f in sorted(os.listdir(os.path.join(folder, "items"))):
        with open(os.path.join(folder, "items", f), encoding="utf-8") as h: s = h.read()
        d = json.JSONDecoder().raw_decode(s[s.index(",") + 1:])[0]
        items[d["name"]] = d
    return small(items)
def notes():
    if os.environ.get("EXPLORED"): return read(os.environ["EXPLORED"])
    tool = os.path.join(ROOT, "explorer")
    with tempfile.TemporaryDirectory() as folder:
        for a in ["lake", "build", "explorer", "Explorer"], ["lake", "exe", "explorer", "--project", "..", "--out", folder]:
            r = subprocess.run(a, cwd=tool, capture_output=True, text=True)
            # Words that don't fit are for the check of a pull request. Here, the note says so in that place.
            if r.returncode and (a[1] == "build" or not os.path.exists(os.path.join(folder, "list.js"))): sys.exit(f"The proof explorer didn't run: {(r.stdout + r.stderr)[-2000:]}")
        return read(folder)

# ---- put it together
def texts():
    out = {}
    for f in git("ls-files").split("\n"):
        path = os.path.join(ROOT, f)
        if not os.path.isfile(path): continue
        with open(path, "rb") as h: b = h.read()
        try: out[f] = b.decode("utf-8") if b"\0" not in b else None
        except UnicodeDecodeError: pass
    return {f: t for f, t in out.items() if t is not None}
def write(path):
    at = lambda form, *more: git("log", "-1", "--format=" + form, *more)
    # One after the other, because each of them uses the whole computer, and the second one up to 8 GB of memory.
    links_ = links()
    notes_ = notes()
    with open(os.path.join(ROOT, "Demo", "film.txt.gz"), "rb") as f: film = base64.b64encode(f.read()).decode()
    data = dict(form=FORM, commit=git("rev-parse", "HEAD"), date=at("%cI"), subject=at("%s"), demo=dict(commit=at("%H", "--", "Demo/*.lean"), date=at("%cI", "--", "Demo/*.lean")),
                links=links_, notes=notes_, files=texts(), film=film)
    data["lean"] = data["files"]["lean-toolchain"].strip().split(":v")[-1]
    # A stronger setting makes the file a third smaller and takes ten times as long.
    with lzma.open(path, "wb", preset=2) as f: f.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode())
    print(f"{os.path.basename(path)}: {data['commit'][:7]} {data['subject']}. {len(data['links']['ours'])} things from {len(data['files'])} files, {len(data['notes'])} notes, {os.path.getsize(path) // 1024} KB")

def put():
    os.environ.pop("EXPLORED", None)      # nobody knows how old that is
    git("fetch", "-q", "origin", "main")
    who = [x for k in ("user.name", "user.email") for x in ("-c", f"{k}={git('config', k)}")]
    commit = git("rev-parse", "HEAD")
    before = lambda a, b: subprocess.run(["git", "merge-base", "--is-ancestor", a, b], cwd=ROOT, capture_output=True).returncode == 0
    if not before(commit, "FETCH_HEAD"): sys.exit("This version isn't on main, so the site gets nothing.")
    # Main can have moved on since the build began, and that's fine. Only what the site has already may not be newer than this.
    there = git("ls-remote", "origin", "refs/heads/site-data").partition("\t")[0]
    if there:
        git("fetch", "-q", "origin", there)
        has = git("log", "-1", "--format=%s", there).split()[-1]
        if has != commit and before(commit, has): sys.exit(f"The site has a newer version already, {has[:7]}, so it keeps that.")
    if git("status", "--porcelain"): sys.exit("There are changes here that aren't on main, so the site gets nothing.")
    for what in [], ["DemoChecks"]:
        # With --no-build, Lake only looks if that has passed for the files as they are now, and builds nothing. The demo has its own question because the normal build leaves it out, and the site says that its proofs were checked.
        if subprocess.run(["lake", "build", "--no-build", *what], cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            sys.exit(f"`{' '.join(['lake', 'build', *what])}` hasn't passed in this folder for the files as they are now, so the site gets nothing. Start this in the folder where the full check passed, or run `python3 -I scripts/check.py full` here first.")
    with tempfile.TemporaryDirectory() as folder:
        write(os.path.join(folder, "leanlean.json.xz"))
        if git("rev-parse", "HEAD") != commit or git("status", "--porcelain"): sys.exit("Something changed here in the meantime, so the site gets nothing.")
        # The branch always has just one commit. If somebody has written to it in the meantime, this stops.
        git("init", "-q", "-b", "site-data", at=folder)
        git("add", "-A", at=folder)
        git(*who, "commit", "-q", "-m", f"What the site shows about {commit}", at=folder)
        git("push", "-q", f"--force-with-lease=site-data:{there}", git("remote", "get-url", "--push", "origin"), "site-data", at=folder)
    print("The site can get it now: https://github.com/colsephiroth/leanlean-site says how.")

if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"): sys.exit(__doc__)
    put() if sys.argv[1] == "put" else write(os.path.abspath(sys.argv[1]))
