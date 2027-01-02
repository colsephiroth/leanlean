#!/usr/bin/env python3
"""Check what's in this folder: quickly while you work, and in full once before a merge.

    python3 -I scripts/check.py quick    while you work: the whole library and the tests that don't take long. It says nothing about the rest
    python3 -I scripts/check.py files    every file, without con-leche at the end. That's what the comparisons with a chip need
    python3 -I scripts/check.py full     everything that has to pass before a merge, and it stops at the first thing that doesn't

`quick` leaves out the tests in slow.txt, the ones that import them, and nothing else. So a new test is in there by itself. A test that this branch adds or changes is in there too, also a slow one. When one turns out to be slow, or isn't
any more, the script changes slow.txt, and that goes into the pull request.

`full` is about one version of the code: what's committed here, as Git's tree. It says which one that is when all has passed, and that counts wherever the same tree turns up, also after a merge. If this computer can't do
one of the checks, `full` goes on, says so at the end, and comes back with 3. Then that check still has to run somewhere. `full --without Intel` leaves one out on purpose, with the same end.

The comparisons look into another process. If this computer only lets a program do that when another one starts it, TRACE_WITH is the command to put in front.
"""
import os, re, shutil, signal, subprocess, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLOW = os.path.join(ROOT, "scripts", "slow.txt")
# The library, and the programs that use it and are built quickly.
LIBRARIES = ["LeanLean", "App", "site.Links", "corpus.Corpus"]
# Everything that `lake build` makes, except for the last check. lakefile.toml has the list.
def targets():
    with open(os.path.join(ROOT, "lakefile.toml"), encoding="utf-8") as f: line = next(l for l in f if l.startswith("defaultTargets"))
    return [t for t in re.findall(r'"(\w+)"', line) if t != "Checks"]
# A test goes on the list when it takes this many seconds, and comes off when it takes no more than the second number. They're far apart because computers are different, and a busy one takes two or three times as long. The list began
# with everything over 20 seconds on a cloud computer with nothing else to do.
LONG, SHORT = 60, 8
# What a step of the full check comes back with when this computer can't do it. That says nothing about the code.
CANT = 77


def out(*a):
    return subprocess.run(a, cwd=ROOT, check=True, capture_output=True, text=True).stdout

def tests():
    """Every test, and what it imports."""
    found = {}
    for path in out("git", "ls-files", "--cached", "--others", "--exclude-standard", "Tests/*.lean").split():
        if os.path.exists(os.path.join(ROOT, path)):
            with open(os.path.join(ROOT, path), encoding="utf-8") as f: found[path[:-5].replace("/", ".")] = re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", f.read(), re.M)
    return found

def slow():
    with open(SLOW, encoding="utf-8") as f: return set(f.read().split())

def below(all_, names):
    """These tests, and the ones that they import."""
    got, todo = set(), list(names)
    while todo:
        name = todo.pop()
        if name in all_ and name not in got:
            got.add(name)
            todo += all_[name]
    return got

def changed():
    """The tests that this branch adds or changes."""
    try: start = out("git", "merge-base", "HEAD", "origin/main").strip()
    except subprocess.CalledProcessError: return set()
    paths = out("git", "diff", "--name-only", start, "--", "Tests/*.lean").split() + out("git", "ls-files", "--others", "--exclude-standard", "Tests/*.lean").split()
    return {p[:-5].replace("/", ".") for p in paths}

def quick_tests(all_, slow_, changed_):
    left_out = {n for n in all_ if below(all_, [n]) & slow_}
    return sorted((all_.keys() - left_out) | below(all_, changed_ & all_.keys()))

def build(what):
    """`lake build`, and how long each test took that it built."""
    took = {}
    lake = subprocess.Popen(["lake", "build", "-v", *what], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in lake.stdout:
        if m := re.match(r"\S+ \[\d+/\d+\] Built (Tests\.\S+) \(([\d.]+)(ms|s)\)", line): took[m[1]] = float(m[2]) / (1000 if m[3] == "ms" else 1)
        # `-v` is only there for the times, and the commands that come with it would hide everything else.
        if not re.match(r"trace: |✔ |ℹ .* (Ran|Built|Replayed) ", line): print(line, end="", flush=True)
    return lake.wait(), took

def keep(took):
    """Put slow.txt right."""
    before, all_ = slow(), tests()
    now = {n for n in before if n in all_ and took.get(n, LONG) > SHORT} | {n for n, s in took.items() if s >= LONG}
    if now != before:
        with open(SLOW, "w", encoding="utf-8") as f: f.writelines(n + "\n" for n in sorted(now))
        print(f"slow.txt is different now, so please put it into your pull request. New: {sorted(now - before)}. Gone: {sorted(before - now)}.")

def quick():
    all_ = tests()
    mine = quick_tests(all_, slow(), changed())
    code, took = build(LIBRARIES + mine)
    keep(took)
    if code: sys.exit("The quick check found something.")
    print(f"The quick check passes: the library and {len(mine)} of {len(all_)} tests. The other {len(all_) - len(mine)}, con-leche and the comparisons come with the full check.")

def files():
    code, took = build(targets())
    if code: sys.exit("Not every file builds.")
    # This usually comes right before the full check, which wants no changes here. So slow.txt stays as it is, and `quick` changes it.
    if late := sorted(n for n, s in took.items() if s >= LONG and n not in slow()): print(f"These take long and aren't in slow.txt: {', '.join(late)}.")
    print("Every file builds. con-leche hasn't looked at them yet.")


class Full:
    """The steps of the full check. Some run next to each other, and the first one that fails stops them all."""
    def __init__(self, without):
        if unknown := [n for n in without if n not in ("snippets", "Arm", "Intel", "Linux", "ordinary programs", "the site's data")]: sys.exit(f"`full` can't leave out {', '.join(unknown)}.")
        self.without = without
        self.logs = os.path.join(ROOT, ".lake", "check")
        os.makedirs(self.logs, exist_ok=True)
        self.running, self.missing, self.said = {}, [], []

    def start(self, name, command, folder=".", needs=()):
        if name in self.without:
            self.missing.append(name)
            return
        if lacks := [n for n in needs if not shutil.which(n)]:
            self.missing.append(f"{name} (there's no {' and no '.join(lacks)} here)")
            return
        log = open(os.path.join(self.logs, re.sub(r"\W+", "-", name) + ".txt"), "w+", encoding="utf-8")
        # In a group of its own, so that whatever it starts can be stopped too.
        self.running[name] = subprocess.Popen(["bash", "-c", "set -o pipefail\n" + command], cwd=os.path.join(ROOT, folder), stdout=log, stderr=subprocess.STDOUT, start_new_session=True), log, time.time()
        print(f"{time.strftime('%H:%M')} {name}: begins", flush=True)

    def wait(self, *names):
        """Until these are done, or all of them. Whatever else runs gets looked at too."""
        while any(n in self.running for n in names or list(self.running)):
            for name, (process, log, began) in list(self.running.items()):
                if process.poll() is None: continue
                del self.running[name]
                log.seek(0)
                text = log.read()
                log.close()
                if process.returncode == CANT:
                    self.missing.append(f"{name} ({(text.splitlines() or ['?'])[-1]})")
                    print(f"{time.strftime('%H:%M')} {name}: can't run here", flush=True)
                    continue
                if process.returncode:
                    self.stop()
                    print("\n".join(text.splitlines()[-40:]))
                    sys.exit(f"{name}: this doesn't pass, so everything else has stopped. All that it said is in {log.name}.")
                self.said += [f"{name} {seed}" for seed in re.findall(r"^Random numbers: (seed \d+)", text, re.M)]
                print(f"{time.strftime('%H:%M')} {name}: passes, after {time.time() - began:.0f} s", flush=True)
            time.sleep(0.5)

    def stop(self):
        for process, *_ in self.running.values():
            try: os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError: pass
        self.running = {}

    def run(self):
        if out("git", "status", "--porcelain"): sys.exit("There are changes here that aren't committed. The full check is about what goes into main, so commit them first.")
        tree = out("git", "rev-parse", "HEAD^{tree}").strip()
        self.start("every file", "lake build " + " ".join(targets()))
        self.wait()
        # None of these builds anything, so they can go next to con-leche. What fails most often and is done soon comes first.
        compare = "lake env lean --run scripts/chips/Cases{0}.lean | $TRACE_WITH python3 scripts/chips/compare_{1}.py"
        self.start("snippets", "printf 'import Snippets\\nrun_cmd Snippets.check' | lake env lean --stdin")
        self.start("Arm", compare.format("Arm", "arm"), needs=["llvm-mc"] + ["qemu-aarch64"] * (os.uname().machine != "aarch64"))
        if os.uname().machine == "x86_64":
            self.start("Intel", compare.format("X86", "x86"), needs=["llvm-mc"])
            self.start("Linux", compare.format("Linux", "linux"), needs=["readelf"])
        else: self.missing += ["Intel", "Linux on an Intel or AMD chip"]
        self.start("every proof", "lake build")
        self.wait("every proof")
        # One after the other from here, because each of them uses the whole computer.
        for name, command, folder, needs in (
                ("the demo's proofs", "lake build DemoChecks", ".", []),
                ("the demo", "lake exe leanlean Demo/Program.lean --out .lake/check/life && .lake/check/life > .lake/check/film.txt && gunzip -c Demo/film.txt.gz | cmp - .lake/check/film.txt", ".", []),
                ("words next to proofs", "rm -rf ../.lake/check/explorer && lake build explorer Explorer && lake exe explorer --project .. --out ../.lake/check/explorer", "explorer", []),
                ("ordinary programs", "python3 -I scripts/corpus/corpus.py build && python3 -I scripts/corpus/corpus.py --at-once 4 check", ".", []),
                # The website has a repository of its own. Only what it gets from here belongs to this check, and the page doesn't. The steps and the words are there already, from two steps before.
                ("the site's data", "python3 -I .github/board.py check && EXPLORED=.lake/check/explorer python3 -I scripts/site/data.py .lake/check/leanlean.json.xz", ".", [])):
            # These have a limit for each function, so nothing else may slow them down. Four at a time, because each one takes more than 1 GB, and a computer with many cores would run out.
            if name == "ordinary programs": self.wait()
            self.start(name, command, folder, needs)
            self.wait(name)
        self.wait()
        if out("git", "status", "--porcelain") or out("git", "rev-parse", "HEAD^{tree}").strip() != tree: sys.exit("Something changed here in the meantime, so this says nothing.")
        if self.said: print("Random numbers:", ", ".join(self.said))
        if self.missing:
            print(f"What ran passes for tree {tree}. This still has to run somewhere: {', '.join(self.missing)}.")
            sys.exit(3)
        print(f"The full check passes for tree {tree}.")

def full(*without):
    check = Full(list(without))
    # When somebody stops this from outside, what it started has to stop too.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("Stopped."))
    try: check.run()
    finally: check.stop()

if __name__ == "__main__":
    how = {"quick": quick, "files": files, "full": full}
    which, rest = sys.argv[1:2], sys.argv[2:]
    if not which or which[0] not in how or rest and (which != ["full"] or rest[::2] != ["--without"] * (len(rest) // 2) or len(rest) % 2): sys.exit(__doc__)
    how[which[0]](*rest[1::2])
