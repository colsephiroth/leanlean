"""What ran right before, so that only what's different now has to run again.

A comparison can't come out differently if everything that goes into it is the same: the bytes of the function, how much of the stack it may use, what it should do, the scripts, the chip or the emulator, and the system under
them. All of that goes into one SHA-256, its key. If a function was right with a key before, it doesn't run again with the same one. And if anything about that is unclear, it does.

Only the random values would be other ones. So somebody who wants to try more of them runs everything: `check.py test --everything`, or one of the scripts by hand, because without `check.py` nothing is left out.

`check.py` uses this for whole steps, and `corpus.py` for each program. And the scripts that run compiled functions use it for each function. They get two files from `check.py`:

- BEFORE has the keys of what was right before, one on each line. The scripts only read it.
- NOW gets a line for each function that's right, as soon as all of its kind are: `new` or `same`, the key, the step that it belongs to, the function, and the file that it's from."""
import functools
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))


def key(*parts):
    """One SHA-256 for all of this, in this order."""
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


@functools.cache
def sum_of(path):
    """The SHA-256 of a file, by its place in the repository or on the computer."""
    with open(os.path.join(ROOT, path), "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def place(module):
    """Where a Lean file of ours is, by the name that Lean knows it by. Nothing if it isn't ours."""
    path = module.replace(".", "/") + ".lean"
    return next((p for p in (path, "scripts/" + path) if os.path.isfile(os.path.join(ROOT, p))), None)


@functools.cache
def sources(*modules):
    """These Lean files and everything of ours that they import, each with its SHA-256, and what else decides what Lean makes of them."""
    found, todo = {}, list(modules)
    while todo:
        name = todo.pop()
        path = place(name)
        if path is None and name in modules:
            sys.exit(f"There's no file for {name}.")
        if path is None or path in found:
            continue
        found[path] = sum_of(path)
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            todo += re.findall(r"^(?:(?:public|meta|private) )*import (?:all )?(\S+)", f.read(), re.M)
    return sorted(found.items()) + [(p, sum_of(p)) for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")] + [tool("lean")]


@functools.cache
def tool(name):
    """A program on this computer: what's in its file, and what it says about itself. The second one is for the libraries that come with it."""
    path = shutil.which(name)
    if path is None:
        sys.exit(f"There's no {name} here.")
    said = subprocess.run([path, "--version"], capture_output=True, text=True, cwd=ROOT)
    return name, sum_of(os.path.realpath(path)), said.stdout + said.stderr


@functools.cache
def scripts(name):
    """A script from this folder and the ones that it imports, each with its SHA-256."""
    found, todo = {}, [name]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        path = os.path.join(HERE, name)
        found[name] = sum_of(path)
        with open(path, encoding="utf-8") as f:
            names = re.findall(r"^\s*(?:from (\w+) import|import (\w+))", f.read(), re.M)
        todo += [f"{a or b}.py" for a, b in names if os.path.exists(os.path.join(HERE, f"{a or b}.py"))]
    return sorted(found.items())


def python():
    return "Python", sys.version


@functools.cache
def computer():
    """This chip, and the Linux on it. What changes from one moment to the next, like how fast it runs right now, stays out."""
    with open("/proc/cpuinfo") as f:
        first = f.read().split("\n\n")[0]
    about = [line for line in first.splitlines() if re.match(r"(vendor_id|cpu family|model|model name|stepping|microcode|flags|Features|CPU (implementer|architecture|variant|part|revision))\s*:", line)]
    return platform.machine(), about, list(os.uname())[2:4]


def known():
    """The keys of everything that was right before."""
    path = os.environ.get("BEFORE")
    if not path or not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8") as f:
        return {line.split(" ", 1)[0] for line in f}


def write_down(lines):
    """Each of these is right: `new` or `same`, its key, what it belongs to, its name, and the file that it's from."""
    if out := os.environ.get("NOW"):
        with open(out, "a", encoding="utf-8") as f:
            f.write("".join(" ".join(line) + "\n" for line in lines))


def ran(new, same, what):
    """How many of them ran, for whoever reads the log. `check.py` looks for these words."""
    by = f"{new} {what}{'' if new == 1 else 's'} ran"
    return by + (f", and {same} {'was' if same == 1 else 'were'} the same as before." if same else ".")


class Before:
    """`chip` is the name of the step in what gets written down, and `rest` is everything that counts for all of its functions."""

    def __init__(self, chip, files, *rest):
        self.known, self.chip = known(), chip
        # Only the functions from these files, if somebody asks for that.
        self.files = set(os.environ.get("FILES", "").split())
        self.base = key(chip, [(f, sum_of(os.path.join(HERE, f))) for f in sorted({"before.py", *files})], python(), *rest)
        self.file_of, self.now, self.ran, self.same = {}, [], 0, 0

    def todo(self, kind, codes, together=False, *more):
        """Which of these functions have to run. `together` is for kinds where each one also depends on the others, so that it's all of them or none. `more` is what else counts for this kind."""
        keys = {n: key(self.base, kind, n, stacks, [b.hex() for b in code], more) for n, (stacks, *code) in codes.items()}
        if together:
            keys = {n: key(self.base, kind, n, sorted(keys.items())) for n in keys}
        mine = {n for n in codes if not self.files or self.file_of.get(n) in self.files}
        new = {n for n in mine if keys[n] not in self.known}
        if together and new:
            mine = new = set(codes)
        self.now = [("new" if n in new else "same", keys[n], self.chip, n, self.file_of.get(n, "-")) for n in codes if n in mine]
        return new

    def fine(self):
        """All of them are right, so this may be written down."""
        self.ran += sum(line[0] == "new" for line in self.now)
        self.same += sum(line[0] == "same" for line in self.now)
        write_down(self.now)
        self.now = []

    def says(self):
        """The last line, for whoever reads the log."""
        return ran(self.ran, self.same, "function")
