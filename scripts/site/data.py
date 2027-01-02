#!/usr/bin/env python3
"""Write down what the website shows about LeaNaeL, as one file. The website has a repository of its own, leanlean-site, so nothing here has to know what the page looks like.

    python3 -I scripts/site/data.py FILE    write it, like /tmp/leanlean.json.xz. Game of Life has to be built before, with `lake build Demo`
    python3 -I scripts/site/data.py put     the same for main, and put it where the site gets it: on the branch `site-data`

`put` goes after a merge, in the folder where `check.py` passed: `build`, `test` and `demo`. It doesn't check a proof itself. It asks Lake if `lake build` and `lake build DemoChecks` have passed here, for exactly these files, and if not, the site gets nothing.
The commit may be another one, like after a merge, as long as the files are the same. It has to be on main, and doesn't have to be the newest one there. The branch always has just one commit, and only somebody who may write to it can use this.

What's in the file:
- `form`: the number of this form, below. Whoever changes what's in here gives it the next number, and the site says that it can't read it until somebody has taught it the new one.
- `commit`, `date`, `subject`: the version that this is about. `demo` has the commit and the date of the last change to Game of Life.
- `links`: what uses what in Game of Life, and where each piece stands. Links.lean reads that out of the build, and says more. It can also read the axioms and the machine code, and the site doesn't need those.
- `files`: the files that the site shows pieces of or compares its words with, as they stand: the Lean, the README, the chapters in Snippets and the board.
- `film`: what Game of Life wrote to the screen (Demo/film.txt.gz), in base64.

Until form 2 this also had the proofs of all of LeaNaeL and the machine code, for a map of them. The website's branch `explorer-and-map` has that map, and the version cf27af7 here has what wrote the data for it.
"""
import base64, json, lzma, os, subprocess, sys, tempfile
FORM = 3
# What each entry of `links` has in form 3. If that changes, the site can't read it any more, so this stops. Then FORM gets the next number, and this the new names.
ENTRY = {"doc", "end", "id", "kind", "line", "made", "module", "name", "says", "start", "uses"}
FILES = ("README.md", "Snippets/*.md", "board/*.json", "LeaNaeL/*.lean", "Tests/*.lean", "Demo/*.lean")
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
def git(*a, at=ROOT): return subprocess.run(["git", *a], cwd=at, check=True, capture_output=True, text=True).stdout.strip()

# ---- what uses what
def links():
    mods = [f[:-5].replace("/", ".") for f in git("ls-files", "Demo/*.lean").split("\n")]
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/site/Links.lean", *mods], cwd=ROOT, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr or "Links.lean failed")
    ours = json.loads(r.stdout)["ours"]
    for x in ours:
        if not ENTRY <= x.keys(): sys.exit(f"Links.lean doesn't say this about {x.get('id')} any more: {sorted(ENTRY - x.keys())}. That's a new form, so look at FORM in scripts/site/data.py.")
    return dict(ours=[{k: v for k, v in x.items() if k in ENTRY} for x in ours])

# ---- put it together
def texts():
    out = {}
    for f in git("ls-files", *FILES).split("\n"):
        with open(os.path.join(ROOT, f), encoding="utf-8") as h: out[f] = h.read()
    return out
def write(path):
    at = lambda form, *more: git("log", "-1", "--format=" + form, *more)
    links_ = links()
    with open(os.path.join(ROOT, "Demo", "film.txt.gz"), "rb") as f: film = base64.b64encode(f.read()).decode()
    data = dict(form=FORM, commit=git("rev-parse", "HEAD"), date=at("%cI"), subject=at("%s"), demo=dict(commit=at("%H", "--", "Demo/*.lean"), date=at("%cI", "--", "Demo/*.lean")),
                links=links_, files=texts(), film=film)
    # A stronger setting makes the file a third smaller and takes ten times as long.
    with lzma.open(path, "wb", preset=2) as f: f.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode())
    print(f"{os.path.basename(path)}: {data['commit'][:7]} {data['subject']}. {len(data['links']['ours'])} things in Game of Life, {len(data['files'])} files, {os.path.getsize(path) // 1024} KB")

def put():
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
            sys.exit(f"`{' '.join(['lake', 'build', *what])}` hasn't passed in this folder for the files as they are now, so the site gets nothing. Start this in the folder where `check.py` passed, or run `build`, `test` and `demo` here first.")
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
