#!/usr/bin/env python3
"""Find the newest version of main that has all its proofs checked, so that the site can be made without waiting for the ones that are being checked right now.

    python3 -I site/checked.py FOLDER KEY         on main: also goes to the newest version of the page that may go online
    python3 -I site/checked.py FOLDER KEY try     for a pull request: looks at the site as it'd be after the merge
    python3 -I site/checked.py FOLDER KEY page    the same, for one that changes nothing but the site

KEY is the name of the newest build that main has put into GitHub's cache, or nothing. check.yml puts one there only when every proof has passed, and the name ends with its commit.
The site has the last list of links with it (proofs.json.xz), for when no newer build is there. put.py puts a new one there, from a computer of our own where every proof has passed. So most of the time this needs no Lean at all.

What belongs together stays together:
- The definitions and the proofs come from a version that's checked.
- ideas.json says what's built. So it comes from the newest version that still has the same Lean as the checked one. life.json was read out of Lean, so it counts as Lean here.
- The page itself is the newest one, except when one merge changes Lean and the page at once. Then the page waits for that check too, with everything after it.
- README.md and the chapters in Snippets come from the same version as ideas.json. No check of main reads them, so they hold nothing back. make.py takes words from there only if the Lean above them is what the
  checked version has.

In FOLDER, for make.py: `code`, the files to read Lean, ideas.json and life.json from, `checked.json`, and `proofs.json.xz` if there's a list already.
A pull request has to work with each version that the site may take the proofs from after the merge, which can be much older than the pull request: the newest build, and the list that's on the site now.
So FOLDER has one folder like that for each of them, `1` and `2`. If what the pull request changes isn't in there, there's more to do. One that changes only the site gets compared with the newest of these
versions, in FOLDER-newest, and fits.py does that. Every other one has to build its own Lean.
For the steps after this one: `links` is no if a list is missing, so that Lean has to read it. `fits` is yes if fits.py has something to do, and `build` is yes if the pull request has to build its own Lean.
"""
import hashlib, json, lzma, os, subprocess, sys
folder, key, trying, page_only = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:] in (["try"], ["page"]), sys.argv[3:] == ["page"]
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def git(*a, ok=(0,), raw=False):
    r = subprocess.run(["git", *a], cwd=root, capture_output=True)
    if r.returncode not in ok: sys.exit(f"git {' '.join(a)}: {r.stderr.decode()}")
    return r.returncode if len(ok) > 1 else r.stdout if raw else r.stdout.decode().strip()
# What a proof can depend on. life.json was read out of Lean, and main's check compares it, so it waits for that too. Links.lean only reads the result, so it goes with the page.
LEAN = ["--", "*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "costs.txt", "site/life.json", ":!scripts/site/Links.lean", ":!scripts/Links.lean", ":!explorer"]
PAGE = ["--", "site", "scripts/site/Links.lean", "scripts/Links.lean", ":!site/ideas.json", ":!site/life.json", ":!site/README.md"]
def same(a, b, what): return git("diff", "--quiet", a, b, *what, ok=(0, 1)) == 0
def before(a, b): return git("merge-base", "--is-ancestor", a, b, ok=(0, 1)) == 0
def reader(at):
    # Versions from before December 31 have it right in `scripts`.
    path = next(p for p in ("scripts/site/Links.lean", "scripts/Links.lean") if git("cat-file", "-e", f"{at}:{p}", ok=(0, 1, 128)) == 0)
    return hashlib.sha256(git("show", f"{at}:{path}", raw=True)).hexdigest()
def say(**k):
    print(*(f"{a}: {b}" for a, b in k.items()), sep="\n")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f: f.writelines(f"{a}={b}\n" for a, b in k.items())

head = git("rev-parse", "HEAD")
git("fetch", "-q", "origin", "+refs/heads/site:refs/remotes/origin/site")
kept = None
if git("cat-file", "-e", "origin/site:proofs.json.xz", ok=(0, 1, 128)) == 0:
    file = git("show", "origin/site:proofs.json.xz", raw=True)
    kept = json.loads(lzma.decompress(file))

def choose(proofs):
    """From one checked version: where the ideas and the page come from."""
    line = git("rev-list", "--first-parent", f"{proofs}..{head}").split() + [proofs]     # newest first
    code = next(c for c in line if same(proofs, c, LEAN))
    page = code
    for c in reversed(line[:line.index(code)]):
        if not same(c + "~1", c, LEAN) and not same(c + "~1", c, PAGE): break
        page = c
    return code, page

built = key.rpartition("-")[2]
found = [(c, l) for c, l in [(built, None), (kept and kept["commit"], kept)] if c and before(c, head)]
if len(found) == 2 and before(found[0][0], found[1][0]): found.reverse()     # the newer one first
# A list that another Links.lean made is no use. Then a build has to be there, to read it again.
found = [(c, l, *choose(c)) for c, l in found]
found = [x for x in found if not x[1] or x[1]["reader"] == reader(x[3])]
if not found:
    if trying: say(build="yes", fits="no", links="no"); sys.exit()
    sys.exit("Main has no checked version that this can use, so the site stays as it is. site/put.py checks main and puts it online, or a check of main on GitHub.")
if not trying and kept and found[0][0] != kept["commit"] and before(found[0][0], kept["commit"]):
    sys.exit("The site shows a newer checked version than the one that's left to make it from, so it stays as it is. site/put.py checks main and puts it online, or a check of main on GitHub.")

name = lambda c: git("log", "-1", "--format=%h %s", c)
def put(folder, proofs, links, code, page):
    os.makedirs(folder)
    git("worktree", "add", "-q", "--detach", os.path.join(folder, "code"), code)
    with open(os.path.join(folder, "checked.json"), "w") as f: json.dump(dict(commit=proofs, reader=reader(page)), f)
    if links:
        with open(os.path.join(folder, "proofs.json.xz"), "wb") as f: f.write(file)
    # What the notes show when they're wide. No build on GitHub makes that, so it's always the one from the last put.py. It knows which commit it's from.
    if git("cat-file", "-e", "origin/site:notes.json.xz", ok=(0, 1, 128)) == 0:
        with open(os.path.join(folder, "notes.json.xz"), "wb") as f: f.write(git("show", "origin/site:notes.json.xz", raw=True))
    print("Proofs:", name(proofs)); print("Ideas: ", name(code)); print("Page:  ", name(page))
    for c in git("rev-list", "--first-parent", f"{code}..{head}").split():
        if not same(c + "~1", c, LEAN): print("Waits for its check:", name(c))

if trying:
    # A page that comes together with new Lean waits for its check, so it never meets an older version. Every other page does, right after the merge.
    after = [x for x in found if x[3] == head]
    if len(after) == 2 and after[0][0] == after[1][0]: after.pop()
    # Is what the pull request changes in what gets made from the newest one?
    enough = found[0] in after and (found[0][2] == head or (same(head + "~1", head, LEAN) and same(head + "~1", head, ["--", "site/ideas.json"])))
    for n, (proofs, links, code, _) in enumerate(after, 1): put(os.path.join(folder, str(n)), proofs, links, code, head)
    fits = page_only and not enough
    if fits: put(folder + "-newest", *found[0][:3], head)
    say(build="no" if enough or fits else "yes", fits="yes" if fits else "no", links="yes" if all(x[1] for x in after + found[:1] * fits) else "no")
else:
    git("checkout", "-q", "--detach", found[0][3])
    put(folder, *found[0])
    say(links="yes" if found[0][1] else "no")
