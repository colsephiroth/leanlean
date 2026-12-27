#!/usr/bin/env python3
"""For a pull request that changes only the site: does it fit the newest proofs that main has checked?

    python3 -I site/fits.py FOLDER     after checked.py, with the same FOLDER

Main can have newer Lean than those proofs. So this makes the site with the page and the ideas.json of the pull request. If something doesn't fit, it does the same with what's on main now, and
whatever doesn't fit there either isn't about this pull request. For the rest, it looks at the files on main: if it's in the newer Lean, it only has to wait for main's check. If not, it's a mistake.
Nothing here can say if it fits the newer Lean in every way. The job that makes the site finds out, once main's check is through, and until then the site stays as it is.
"""
import glob, os, re, shutil, subprocess, sys
folder = os.path.abspath(sys.argv[1])
newest, root = folder + "-newest", os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
code = os.path.join(newest, "code")
def git(*a, cwd=root): return subprocess.run(["git", *a], cwd=cwd, check=True, capture_output=True, text=True).stdout
def read(*path):
    with open(os.path.join(*path), encoding="utf-8") as f: return f.read()

# The step before this one may have asked Lean for the list of links already.
if not os.path.exists(os.path.join(newest, "proofs.json.xz")):
    for other in glob.glob(os.path.join(folder, "*", "proofs.json.xz")):
        if read(os.path.dirname(other), "checked.json") == read(newest, "checked.json"): shutil.copy(other, newest)

def make(at):
    """Make the site with the page and the ideas.json from there. This gives back what doesn't fit, or None if it broke, and all that it said."""
    shutil.copy(os.path.join(at, "site", "ideas.json"), os.path.join(code, "site", "ideas.json"))
    env = {k: v for k, v in os.environ.items() if k != "GITHUB_ACTIONS"} | dict(CHECKED=newest)
    r = subprocess.run([sys.executable, "-I", os.path.join(at, "site", "make.py"), newest + "-site"], env=env, capture_output=True, text=True)
    wrong = [l.removeprefix("WRONG ") for l in r.stdout.split("\n") if l.startswith("WRONG ")]
    broke = r.returncode and not wrong or "No map.wasm" in r.stdout and shutil.which("cargo")
    return None if broke else wrong, r.stdout + r.stderr
def tell(kind, title, text): print(f"::{kind} title={title}::{text}" if os.environ.get("GITHUB_ACTIONS") else f"{kind.upper()} {title}: {text}")

mine, said = make(root)
if mine == []: print(said + "All of it fits the newest proofs that are checked."); sys.exit()
main = os.path.join(newest, "main")
git("worktree", "add", "-q", "--detach", main, "HEAD^1")
if os.path.isdir(os.path.join(root, ".lake")): os.symlink(os.path.join(root, ".lake"), os.path.join(main, ".lake"))      # if it has to ask Lean too
theirs, _ = make(main)
if mine is None:
    print(said)
    if theirs is None: tell("notice", "Waits for main's check", "What's on main now can't be made with the newest checked proofs either, so there's no telling yet if this pull request fits.")
    else: tell("error", "The site can't be made", "It works with what's on main now, and not with this pull request. The lines above say why.")
    sys.exit(theirs is not None)

new = set(re.findall(r"[\w'!?]+", "\n".join(l[1:] for l in git("diff", git("rev-parse", "HEAD", cwd=code).strip(), "HEAD", "--", "*.lean").split("\n") if l.startswith("+"))))
def later(wrong):
    """Is this only wrong because main's newer Lean isn't checked yet?"""
    if m := re.search(r"Lean doesn't know '(.+)' any more$", wrong) or re.match(r"(\S+) has no math or no English", wrong): return any(w in new for w in [w for w in m[1].split(".") if w not in ("LeanLean", "Tests", "X86", "Arm")][-2:])
    if m := re.search(r": (\S+) isn't on main$", wrong): return os.path.isfile(os.path.join(root, m[1]))
    if m := re.search(r"'(.*)' isn't in (\S+)$", wrong): return os.path.isfile(os.path.join(root, m[2])) and m[1] in read(root, m[2])
    return False
bad, old = 0, [x for x in mine if x in (theirs or [])]
if old: print(len(old), "things on main wait for its check already. They aren't from this pull request.")
for x in mine:
    if x in old: continue
    if later(x): tell("notice", "Waits for main's check", x.replace("isn't on main", "isn't in the checked version").replace("Lean doesn't know", "the checked version doesn't know").replace(" any more", " yet"))
    else: bad += 1; tell("error", "site/ideas.json doesn't fit the code", x)
print("Look at the errors, and change site/ideas.json." if bad else "Nothing is wrong. What waits goes online once main's check has passed.")
sys.exit(bad > 0)
