"""Runs a command, and says which Lean files needed the most memory while it ran.

    python3 -I .github/memory.py lake build

Several files get built at the same time, and together they have to fit. If they don't, the build just dies there, and nothing says which file it was. So this warns as soon as a single file takes more than LIMIT.
It looks once a second and only counts what a file needs for itself, because all of them share what they import. It never makes a build fail.
"""
import os, subprocess, sys, time
LIMIT = 2500  # MB
ALONE = ("Checks.lean", "TestChecks.lean", "DemoChecks.lean")  # These come when all the rest is built, so they have the memory to themselves.
def lean():
    """The Lean files that are being built now, and how many MB each one takes."""
    for p in filter(str.isdigit, os.listdir("/proc")):
        try:
            with open(f"/proc/{p}/cmdline") as f: cmd = f.read().split("\0")
            if os.path.basename(cmd[0]) != "lean": continue
            with open(f"/proc/{p}/status") as f: status = f.read()
        except OSError: continue  # it has just ended
        name = next((os.path.relpath(c) for c in cmd if c.endswith(".lean")), None)
        if name and "RssAnon:" in status: yield name, int(status.split("RssAnon:")[1].split()[0]) // 1024
build, most, together = subprocess.Popen(sys.argv[1:]), {}, 0
while build.poll() is None:
    now = dict(lean())
    together = max(together, sum(now.values()))
    for name, mb in now.items():
        before, most[name] = most.get(name, 0), max(mb, most.get(name, 0))
        if before <= LIMIT < mb and name not in ALONE:
            print(f"::warning file={name}::This file takes more than {LIMIT} MB while it's built. With a few like that at the same time, a computer with little memory runs out of it.", flush=True)
    time.sleep(1)
print(f"The most memory at once was {together} MB, and these files needed the most:", *(f"{mb:6} MB  {name}" for name, mb in sorted(most.items(), key=lambda x: -x[1])[:8]), sep="\n")
sys.exit(build.returncode if build.returncode >= 0 else 128 - build.returncode)
