#!/usr/bin/env python3
"""Find the newest version of main that has all its proofs checked, so that the site can be made without waiting for the ones that are being checked right now.

    python3 -I site/checked.py FOLDER KEY         on main: also goes to the newest version of the page that may go online
    python3 -I site/checked.py FOLDER KEY try     for a pull request: looks at the site as it'd be after the merge

KEY is the name of the newest build that main has put into GitHub's cache, or nothing. check.yml puts one there only when every proof has passed, and the name ends with its commit.
The site has the last list of links with it (proofs.json.xz), for when no newer build is there. So most of the time this needs no Lean at all.

What belongs together stays together:
- The definitions, the proofs and the README's words come from a version that's checked.
- ideas.json says what's built. So it comes from the newest version that still has the same Lean as the checked one. life.json was read out of Lean, so it counts as Lean here.
- The page itself is the newest one, except when one merge changes Lean and the page at once. Then the page waits for that check too, with everything after it.

In FOLDER, for make.py: `code`, the files to read Lean, ideas.json and life.json from, `checked.json`, and `proofs.json.xz` if there's a list already.
A pull request has to work with each version that the site may take the proofs from after the merge, which can be much older than the pull request: the newest build, and the list that's on the site now.
So FOLDER has one folder like that for each of them, `1` and `2`. If what the pull request changes isn't in there, it also has to build its own Lean.
For the steps after this one: `links` is no if a list is missing, so that Lean has to read it, and `quick` is no if the pull request has to build its own.
"""
import hashlib, json, lzma, os, subprocess, sys
folder, key, trying = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:] == ["try"]
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def git(*a, ok=(0,), raw=False):
    r = subprocess.run(["git", *a], cwd=root, capture_output=True)
    if r.returncode not in ok: sys.exit(f"git {' '.join(a)}: {r.stderr.decode()}")
    return r.returncode if len(ok) > 1 else r.stdout if raw else r.stdout.decode().strip()
# What a proof can depend on, or the words next to it. life.json was read out of Lean, and main's check compares it, so it waits for that too. Links.lean only reads the result, so it goes with the page.
LEAN = ["--", "*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "costs.txt", "README.md", "site/life.json", ":!scripts/Links.lean"]
PAGE = ["--", "site", "scripts/Links.lean", ":!site/ideas.json", ":!site/life.json", ":!site/README.md"]
def same(a, b, what): return git("diff", "--quiet", a, b, *what, ok=(0, 1)) == 0
def before(a, b): return git("merge-base", "--is-ancestor", a, b, ok=(0, 1)) == 0
def reader(at): return hashlib.sha256(git("show", f"{at}:scripts/Links.lean", raw=True)).hexdigest()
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
    if trying: say(quick="no", links="no"); sys.exit()
    sys.exit("Main has no checked build yet, so the site stays as it is. It gets made again when main's check is done.")

name = lambda c: git("log", "-1", "--format=%h %s", c)
def put(folder, proofs, links, code, page):
    os.makedirs(folder)
    git("worktree", "add", "-q", "--detach", os.path.join(folder, "code"), code)
    with open(os.path.join(folder, "checked.json"), "w") as f: json.dump(dict(commit=proofs, reader=reader(page)), f)
    if links:
        with open(os.path.join(folder, "proofs.json.xz"), "wb") as f: f.write(file)
    print("Proofs:", name(proofs)); print("Ideas: ", name(code)); print("Page:  ", name(page))
    for c in git("rev-list", "--first-parent", f"{code}..{head}").split():
        if not same(c + "~1", c, LEAN): print("Waits for its check:", name(c))

if trying:
    # A page that comes together with new Lean waits for its check, so it never meets an older version. Every other page does, right after the merge.
    after = [x for x in found if x[3] == head]
    if len(after) == 2 and after[0][0] == after[1][0]: after.pop()
    # Is what the pull request changes in what gets made from the newest one? If not, build its own Lean, and see if its ideas.json fits that.
    quick = found[0] in after and (found[0][2] == head or (same(head + "~1", head, LEAN) and same(head + "~1", head, ["--", "site/ideas.json"])))
    for n, (proofs, links, code, _) in enumerate(after, 1): put(os.path.join(folder, str(n)), proofs, links, code, head)
    say(quick="yes" if quick else "no", links="yes" if all(x[1] for x in after) else "no")
else:
    git("checkout", "-q", "--detach", found[0][3])
    put(folder, *found[0])
    say(links="yes" if found[0][1] else "no")
