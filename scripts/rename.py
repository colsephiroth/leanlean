#!/usr/bin/env python3
"""LeanLean is called LeaNaeL now. This changes the name in a folder with a copy of this repository, and it's here until every branch from before has the new one.

    python3 -I scripts/rename.py update FOLDER     for a branch from before the change: the new name, and then a merge with the version of main that got it. If it stops, nothing has changed
    python3 -I scripts/rename.py names FOLDER      only the new name, without a commit
    python3 -I scripts/rename.py back FOLDER       the old name again. After `names`, that gives exactly what was there before
    python3 -I scripts/rename.py github FOLDER     the addresses on GitHub, once the repositories have moved
    python3 -I scripts/rename.py website FOLDER    the address of the website, once it has moved
    python3 -I scripts/rename.py data FOLDER       the name of the file that the website reads, when the website looks for the new one

A branch from before doesn't have this file. So start the one from main, and FOLDER is where the branch is checked out, with everything committed.

It's `LeaNaeL` where it was `LeanLean`, in the words, the names in Lean and the folders, and `leanael` where it was `leanlean`, like in `lake exe leanael`. What was said or written down at some time keeps the name it had then: the log, and the
notes in `.memory-graph`.
"""
import os, re, subprocess, sys, tempfile

STAYS = ("log/", ".memory-graph/", "scripts/rename.py")
# The new name has one letter less. If two spaces or more come after it, something stands in line there, so it gets one more.
WIDE = r"(?=  )"
# These have steps of their own, because each of them has to change together with something outside of this repository.
LATER = r"github\.com/[\w.-]+/leanlean[\w-]*|colsephiroth/leanlean[\w-]*|leanlean-site|leanlean\.fillinger\.xyz|leanlean\.json\.xz"
NEWER = r"(?:github\.com/)?LeaNaeL/(?:leanael|site)\b|leanael\.org|leanael\.json\.xz"
STEPS = {
    "names": [(LATER, None), ("LeanLean" + WIDE, "LeaNaeL "), ("LeanLean", "LeaNaeL"), ("leanlean" + WIDE, "leanael "), ("leanlean", "leanael")],
    "back": [(NEWER, None), ("LeaNaeL " + WIDE, "LeanLean"), ("LeaNaeL", "LeanLean"), ("leanael " + WIDE, "leanlean"), ("leanael", "leanlean")],
    "github": [("colsephiroth/leanlean-site", "LeaNaeL/site"), ("colsephiroth/leanlean", "LeaNaeL/leanael"), ("leanlean-site", "LeaNaeL/site")],
    "website": [(r"leanlean\.fillinger\.xyz", "leanael.org")],
    "data": [(r"leanlean\.json\.xz", "leanael.json.xz")]}


def git(at, *a, **more):
    return subprocess.run(["git", *a], cwd=at, check=True, capture_output=True, text=True, **more).stdout.strip()

def change(text, step):
    """Each place gets the first line of the step that fits. None leaves it as it is."""
    lines = STEPS[step]
    def new(m):
        to = lines[m.lastindex - 1][1]
        return m[0] if to is None else to
    return re.sub("|".join(f"({old})" for old, _ in lines), new, text)

def in_order(text):
    """The functions in costs.txt stand in the order of their names, and the build compares it with what it writes itself."""
    head, line, rows = text.partition("function | bytes of code | stack | new memory\n")
    return head + line + "".join(sorted(rows.splitlines(keepends=True), key=lambda r: r.split(" | ")[0]))

def rename(folder, files, step):
    """Changes these files, and gives back how many places that were and in how many files, and how many files have another name."""
    places = changed = moved = 0
    for f in files:
        path = os.path.join(folder, f)
        if f.startswith(STAYS) or os.path.islink(path) or not os.path.isfile(path): continue
        with open(path, "rb") as h: before = h.read()
        try: text = before.decode("utf-8")
        except UnicodeDecodeError: text = None
        if text is not None and (after := change(text, step)) != text:
            places += sum(a != change(a, step) for a in re.findall("|".join(old for old, _ in STEPS[step]), text))
            changed += 1
            if f == "costs.txt": after = in_order(after)
            with open(path, "wb") as h: h.write(after.encode("utf-8"))
        if step in ("names", "back") and (to := change(f, step)) != f:
            os.makedirs(os.path.dirname(os.path.join(folder, to)) or ".", exist_ok=True)
            os.rename(path, os.path.join(folder, to))
            moved += 1
            # Git knows no empty folders, so nothing is left where the last file went away.
            try: os.removedirs(os.path.dirname(path))
            except OSError: pass
    return places, changed, moved

def files_in(folder):
    return [f for f in git(folder, "ls-files", "-z").split("\0") if f]

def renamed(at, tree):
    """The same tree of Git with the new name."""
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryDirectory() as other:
        env = {**os.environ, "GIT_DIR": git(at, "rev-parse", "--absolute-git-dir"), "GIT_WORK_TREE": folder, "GIT_INDEX_FILE": os.path.join(other, "index")}
        git(folder, "read-tree", tree, env=env)
        git(folder, "checkout-index", "-a", env=env)
        rename(folder, [f for f in git(folder, "ls-files", "-z", env=env).split("\0") if f], "names")
        git(folder, "add", "-A", "-f", ".", env=env)
        return git(folder, "write-tree", env=env)

def merged(at, *what):
    """What Git makes of a merge, as a tree, or None and where it doesn't know what to do."""
    r = subprocess.run(["git", "merge-tree", "--write-tree", "--name-only", "--no-messages", *what], cwd=at, capture_output=True, text=True)
    if r.returncode > 1: sys.exit(r.stderr)
    tree, *where = r.stdout.split("\n")
    return (None, [w for w in where if w]) if r.returncode else (tree, [])

def update(at, main="origin/main"):
    """Git by itself would see a conflict wherever the branch changed a line with the name in it. So both sides get the new name first, and then it only has to join what's really different."""
    change_ = git(at, "log", "--first-parent", "--diff-filter=A", "--format=%H", main, "--", "LeaNaeL.lean").split("\n")[-1]
    if not change_: sys.exit(f"{main} doesn't have the new name yet. `git fetch origin main` gets the newest one.")
    before = git(at, "rev-parse", change_ + "^")
    tree, where = merged(at, "HEAD", before)
    if not tree: sys.exit(f"First this branch needs main as it was right before the change, and Git can't put that in by itself. Do `git merge {before}`, commit, and then start this again. It's about: {', '.join(where)}.")
    commit = lambda tree, *parents: git(at, "commit-tree", tree, *(x for p in parents for x in ("-p", p)), "-m", "Call it LeaNaeL")
    tree, where = merged(at, "--merge-base=" + commit(renamed(at, before), before), commit(renamed(at, tree), before), change_)
    if not tree: sys.exit(f"Git can't join these by itself, so nothing has changed: {', '.join(where)}.")
    git(at, "merge", "--ff-only", commit(tree, "HEAD", change_))
    print("This branch has the new name now, in one commit. `git merge origin/main` puts in what came after.")

if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("update", *STEPS): sys.exit(__doc__)
    step, folder = sys.argv[1:]
    folder = git(folder, "rev-parse", "--show-toplevel")
    if git(folder, "status", "--porcelain"): sys.exit("There are changes in this folder that aren't committed, so this leaves it alone.")
    new = os.path.exists(os.path.join(folder, "LeaNaeL.lean"))
    if step in ("names", "update") and new: sys.exit("This one has the new name already.")
    if step not in ("names", "update") and not new: sys.exit("This one doesn't have the new name yet.")
    if step == "update": update(folder)
    else: print("%d places in %d files, and %d files with a new name." % rename(folder, files_in(folder), step))
