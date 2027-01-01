#!/usr/bin/env python3
"""Put main online, with all that passed in this folder.

    python3 -I site/put.py        in the folder where the full check passed, with main as it is on GitHub, and no changes

GitHub makes the site again after each merge, but it doesn't check proofs then, so the map would never get new ones. This brings them. It checks no proof itself. It asks Lake if `lake build` and `lake build DemoChecks` have
passed here, for exactly these files, and if not, nothing goes online. So a version that has passed the full check (scripts/check.py) doesn't go through it a second time. The commit may be another one, like after a merge, as long as the files are the same.
Game of Life has its own question because the normal build leaves it out, and the page says that its proofs were checked. make.py reads the pieces of that proof again, to see if life.json still has what Lean says.
Then make.py makes the whole site out of that build. In it is proofs.json.xz, the list of what's checked and for which commit. GitHub's runs start from that one until there's a newer one.

It needs Lean, and Rust for the map. And it writes over the branch `site`, so only somebody who may do that can use it.
"""
import os, subprocess, sys, tempfile
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def git(*a, at=root): return subprocess.run(["git", *a], cwd=at, check=True, capture_output=True, text=True).stdout.strip()

git("fetch", "-q", "origin", "main")
who = [x for k in ("user.name", "user.email") for x in ("-c", f"{k}={git('config', k)}")]
commit = git("rev-parse", "HEAD")
if commit != git("rev-parse", "FETCH_HEAD"): sys.exit("This isn't the newest main, so nothing goes online.")
if git("status", "--porcelain"): sys.exit("There are changes here that aren't on main, so nothing goes online.")
for what in [], ["DemoChecks"]:
    # With --no-build, Lake only looks if that has passed for the files as they are now, and builds nothing.
    if subprocess.run(["lake", "build", "--no-build", *what], cwd=root, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        sys.exit(f"`{' '.join(['lake', 'build', *what])}` hasn't passed in this folder for main as it is now, so nothing goes online. Start this in the folder where the full check passed, or run `python3 -I scripts/check.py full` here first.")
if subprocess.run([sys.executable, "-I", os.path.join(root, "site", "make.py"), "--demo"], cwd=root).returncode or git("status", "--porcelain"): sys.exit("site/life.json isn't what Lean says about Game of Life, so nothing goes online.")
with tempfile.TemporaryDirectory() as folder:
    site = os.path.join(folder, "site")
    if subprocess.run([sys.executable, "-I", os.path.join(root, "site", "make.py"), site]).returncode: sys.exit("The site doesn't fit the code, so nothing goes online.")
    if not os.path.exists(os.path.join(site, "map.wasm")): sys.exit("The map's program is missing, so nothing goes online.")
    if git("rev-parse", "HEAD") != commit or git("status", "--porcelain"): sys.exit("Something changed here in the meantime, so nothing goes online.")
    # GitHub's own run after the merge has often written there while this was at work. That's only the page with an older list, so this goes over it. But if main has moved on, what's there may be newer than this.
    git("fetch", "-q", "origin", "main")
    if commit != git("rev-parse", "FETCH_HEAD"): sys.exit("Main has moved on in the meantime, so nothing goes online. Get the newest main and start this again.")
    git("fetch", "-q", "origin", "+refs/heads/site:refs/remotes/origin/site")
    there = git("rev-parse", "origin/site")
    # The branch always has just one commit. If somebody writes to it right now, this stops.
    git("init", "-q", "-b", "site", at=site)
    git("add", "-A", at=site)
    git(*who, "commit", "-q", "-m", f"The site for {commit}", at=site)
    git("push", "-q", f"--force-with-lease=site:{there}", git("remote", "get-url", "--push", "origin"), "site", at=site)
print("The site has main as it is now, with every proof that passed here.")
