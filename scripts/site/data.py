#!/usr/bin/env python3
"""Write down what the website shows about LeanLean, as one file. The website has a repository of its own, leanlean-site, so nothing here has to know what the page looks like. The steps of each proof aren't in this file, because the website will read those out of the build by itself.

    python3 -I scripts/site/data.py FILE    write it, like /tmp/leanlean.json.xz. Everything has to be built before: `lake build`, and `lake build Demo`
    python3 -I scripts/site/data.py put     the same for main, and put it where the site gets it: on the branch `site-data`. It doesn't do that right now, and says why

`put` goes after a merge, in the folder where `check.py` passed: `build`, `test` and `demo`. It doesn't check a proof itself. It asks Lake if `lake build` and `lake build DemoChecks` have passed here, for exactly these files, and if not, the site gets nothing.
The commit may be another one, like after a merge, as long as the files are the same. It has to be on main, and doesn't have to be the newest one there. The branch always has just one commit, and only somebody who may write to it can use this.

What's in the file:
- `form`: the number of this form, below. Whoever changes what's in here gives it the next number, and the site says that it can't read it until somebody has taught it the new one.
- `commit`, `date`, `subject`, `lean`: the version that this is about, and which Lean it has. `demo` has the commit and the date of the last change to Game of Life.
- `links`: what uses what, down to the axioms, and the machine code of each compiled function. Links.lean reads that out of the build, and says more.
- `files`: every text file here, as it stands.
- `film`: what Game of Life wrote to the screen (Demo/film.txt.gz), in base64.
"""
import base64, json, lzma, os, subprocess, sys, tempfile
FORM = 2
# What each entry has in form 2. If one of these changes, the site can't read it any more, so this stops. Then FORM gets the next number, and this list the new names.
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
    links_ = links()
    with open(os.path.join(ROOT, "Demo", "film.txt.gz"), "rb") as f: film = base64.b64encode(f.read()).decode()
    data = dict(form=FORM, commit=git("rev-parse", "HEAD"), date=at("%cI"), subject=at("%s"), demo=dict(commit=at("%H", "--", "Demo/*.lean"), date=at("%cI", "--", "Demo/*.lean")),
                links=links_, files=texts(), film=film)
    data["lean"] = data["files"]["lean-toolchain"].strip().split(":v")[-1]
    # A stronger setting makes the file a third smaller and takes ten times as long.
    with lzma.open(path, "wb", preset=2) as f: f.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode())
    print(f"{os.path.basename(path)}: {data['commit'][:7]} {data['subject']}. {len(data['links']['ours'])} things from {len(data['files'])} files, {os.path.getsize(path) // 1024} KB")

# The website can't read form 2 yet. It doesn't get the steps and the words next to the proofs by itself, and without those its notes would be empty. So `put` stops until it can, and whoever teaches it that takes this line out.
WAITS = "Nothing got written. The steps and the words next to the proofs don't come from here any more, and the website can't read them by itself yet. The page that's online stays as it is until it can."

def put():
    if WAITS: sys.exit(WAITS)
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
