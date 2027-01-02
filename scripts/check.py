#!/usr/bin/env python3
"""Check what's in this folder. There are four kinds, and each one only does what belongs to it.

    python3 -I scripts/check.py build            the library in `LeanLean`, and con-leche goes over its proofs
    python3 -I scripts/check.py test             everything else in Lean and its proofs, and the compiled functions and our descriptions next to real chips and a real Linux. The library comes first, if it isn't built yet
    python3 -I scripts/check.py test FILE...     only these tests, like Tests/X86/Rows.lean, with the functions in them on the chips. It doesn't say anything about the rest, and con-leche doesn't look at them
    python3 -I scripts/check.py demo             Game of Life: its proofs, and whether the program still writes what's in Demo/film.txt.gz
    python3 -I scripts/check.py programs         do the ordinary programs in the folder Corpus still compile, and say the same as with Lean's own compiler?

Before a merge, `build` and `test` have to pass. The other two are for changes that they're about, and for now and then.

Nothing runs twice for the same thing. Lake builds a file again only if something under it is different, and con-leche goes over a file again only then. And a function runs on a chip again only if its code, its answers, the scripts or the chip changed.
`scripts/chips/before.py` says how that works, and what was right before is in .lake/build/kept.txt. It's like the list of the proofs that con-leche has accepted: a file that wants to trick it can do that while it's built. So that's fine for your own
work, and a computer that builds for other people has to keep it somewhere else.

    --only files       only build the files. Good while you work, because it takes the least time
    --only proofs      only what goes over the proofs, with what has to be built for it
    --only rest        only what comes after that
    --without NAME     leave out one of the steps, like Intel. It says so at the end
    --everything       run it all again on the chips, also what was right before. That tries other random values, too. With SEED set, it always does that

Each one is about one version of the code: what's committed here, as Git's tree. It says at the end which one that is, and that counts wherever the same tree turns up, also after a merge. With changes that aren't committed it runs too, but then it
counts for nobody else. It stops at the first thing that doesn't pass. If this computer can't do something, it goes on, says so at the end, and comes back with 3. Then that still has to run somewhere.

The comparisons look into another process. If this computer only lets a program do that when another one starts it, TRACE_WITH is the command to put in front.
"""
import os, re, shlex, shutil, signal, subprocess, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts", "chips"))
import before
KEPT, NOW, LOGS = (os.path.join(ROOT, ".lake", p) for p in ("build/kept.txt", "check/now.txt", "check"))
# What a step comes back with when this computer can't do it. That says nothing about the code.
CANT = 77
LIBRARY = "ConLeche Lint Machine Core Alloc Compiler Programs LeanLean".split()
KINDS, PARTS = ("build", "test", "demo", "programs"), ("files", "proofs", "rest")


def out(*a):
    return subprocess.run(a, cwd=ROOT, check=True, capture_output=True, text=True).stdout

# Everything that `lake build` makes, except for the last check. lakefile.toml has the list.
def targets():
    with open(os.path.join(ROOT, "lakefile.toml"), encoding="utf-8") as f: line = next(l for l in f if l.startswith("defaultTargets"))
    return [t for t in re.findall(r'"(\w+)"', line) if t != "TestChecks"]

def module(path):
    """The name that Lean knows a file by: `Tests/X86/Rows.lean` is `Tests.X86.Rows`."""
    name = re.sub(r"\.lean$", "", os.path.normpath(path)).replace("/", ".").removeprefix("scripts.")
    return name if before.place(name) else sys.exit(f"There's no file {path} here.")


class Check:
    """The steps. Some run next to each other, and the first one that fails stops them all."""
    def __init__(self, kind, files=(), only=None, without=(), everything=False):
        self.kind, self.files, self.only, self.without = kind, files, only, set(without)
        os.makedirs(LOGS, exist_ok=True)
        open(NOW, "w").close()
        self.env = os.environ | {"NOW": NOW, "BEFORE": "" if everything or "SEED" in os.environ else KEPT, "FILES": " ".join(files)}
        os.environ["BEFORE"] = self.env["BEFORE"]
        self.known = before.known()
        self.running, self.missing, self.said, self.names = {}, [], [], set()

    def part(self, name): return self.only in (None, name)

    def say(self, *a): print(time.strftime("%H:%M"), *a, flush=True)

    def start(self, name, command, needs=(), same=None):
        """`same` gives everything that the step depends on. If it was right before with all of that, it doesn't run."""
        self.names.add(name)
        if name in self.without:
            self.missing.append(name)
            return
        if lacks := [n for n in needs if not shutil.which(n)]:
            self.missing.append(f"{name} (there's no {' and no '.join(lacks)} here)")
            return
        key = same and before.key("step", name, command, same())
        if key in self.known:
            self.keep("same", key, name)
            self.say(f"{name}: the same as before, so it doesn't run")
            return
        log = open(os.path.join(LOGS, re.sub(r"\W+", "-", name) + ".txt"), "w+", encoding="utf-8")
        # In a group of its own, so that whatever it starts can be stopped too.
        self.running[name] = subprocess.Popen(["bash", "-c", "set -o pipefail\n" + command], cwd=ROOT, env=self.env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True), log, time.time(), key
        self.say(f"{name}: begins")

    def keep(self, how, key, name):
        with open(NOW, "a", encoding="utf-8") as f: f.write(f"{how} {key} step {name.replace(' ', '_')} -\n")

    def wait(self, *names):
        """Until these are done, or all of them. Whatever else runs gets looked at too."""
        while any(n in self.running for n in names or list(self.running)):
            for name, (process, log, began, key) in list(self.running.items()):
                if process.poll() is None: continue
                del self.running[name]
                log.seek(0)
                text = log.read()
                log.close()
                if process.returncode == CANT:
                    self.missing.append(f"{name} ({(text.splitlines() or ['?'])[-1]})")
                    self.say(f"{name}: can't run here")
                    continue
                if process.returncode:
                    self.stop()
                    print("\n".join(text.splitlines()[-40:]))
                    sys.exit(f"{name}: this doesn't pass, so everything else has stopped. All that it said is in {log.name}.")
                self.said += [f"{name} {seed}" for seed in re.findall(r"^Random numbers: (seed \d+)", text, re.M)]
                if key: self.keep("new", key, name)
                some = re.findall(r"^(?:\d+ \w+ ran, and \d+ (?:was|were) the same as before\.|These only run together.*)$", text, re.M)
                self.say(f"{name}: passes, after {time.time() - began:.0f} s" + "".join(f". {s.rstrip('.')}" for s in some))
            time.sleep(0.2)

    def stop(self):
        for process, *_ in self.running.values():
            try: os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError: pass
        self.running = {}

    def write_down(self):
        """What was right this time goes on the list, in front of what's there already. Each line stands for itself, so lines from different times can be next to each other, and old ones can go."""
        with open(NOW, encoding="utf-8") as f: lines = [l.split(" ", 1)[1] for l in f if re.fullmatch(r"(new|same) [0-9a-f]{64} \S+ \S+ \S+\n", l)]
        if os.path.exists(KEPT):
            with open(KEPT, encoding="utf-8") as f: lines += f.readlines()
        os.makedirs(os.path.dirname(KEPT), exist_ok=True)
        with open(KEPT + ".new", "w", encoding="utf-8") as f: f.writelines(list(dict.fromkeys(lines))[:50000])
        os.replace(KEPT + ".new", KEPT)

    # ---- the steps
    def build(self):
        if self.part("files"): self.lake("library files", LIBRARY)
        if self.part("proofs"): self.lake("library proofs", ["Checks"])

    def test(self):
        if self.files: return self.some()
        if self.part("files"): self.lake("every file", targets())
        # None of these builds anything, so they can go next to con-leche. What fails most often and is done soon comes first.
        if self.part("rest"):
            self.start("the board", "python3 -I .github/board.py check")
            shown = ["README.md", *out("git", "ls-files", "--cached", "--others", "--exclude-standard", "Snippets/*.md", "Demo/*.lean").split()]
            self.start("snippets", "printf 'import Snippets\\nrun_cmd Snippets.check' | lake env lean --stdin", same=lambda: [before.sources("Snippets"), [(f, before.sum_of(f)) for f in shown if os.path.exists(os.path.join(ROOT, f))]])
            self.chips()
        if self.part("proofs"): self.lake("every proof", ["TestChecks"])

    def chips(self):
        intel, arm = os.uname().machine == "x86_64", os.uname().machine == "aarch64"
        emulator = [] if arm else ["qemu-aarch64"]
        for name, cases, script, needs, can in (
                ("Arm instructions", "StepsArm", "steps_arm.py", ["llvm-mc", *emulator], True), ("Intel instructions", "StepsX86", "steps_x86.py", ["llvm-mc"], intel),
                ("Arm", "CasesArm", "compare_arm.py", emulator, True), ("Intel", "CasesX86", "compare_x86.py", [], intel), ("Linux", "CasesLinux", "compare_linux.py", ["readelf"], intel)):
            if not can:
                self.names.add(name)
                self.missing.append(f"{name} (that takes an Intel or AMD chip)")
                continue
            self.start(name, f"lake env lean --run scripts/chips/{cases}.lean | $TRACE_WITH python3 scripts/chips/{script}", needs,
                       lambda cases=cases, script=script, needs=needs: [before.sources("chips." + cases), before.scripts(script), before.python(), before.computer(), [before.tool(n) for n in needs]])

    def some(self):
        """Only some tests. Lean finds the functions in there by itself, so a copy of the usual program with other imports is enough."""
        commands, imports = {}, set(self.files)
        for name, chip, cases, script, needs in ("Arm", "arm", "CasesArm", "compare_arm.py", [] if os.uname().machine == "aarch64" else ["qemu-aarch64"]), ("Intel", "x86", "CasesX86", "compare_x86.py", []):
            if name == "Intel" and os.uname().machine != "x86_64": continue
            mine = [f for f in self.files if f.startswith("Tests.")]
            if not mine: continue
            with open(os.path.join(ROOT, "scripts", "chips", cases + ".lean"), encoding="utf-8") as f: text = f.read()
            all_ = cases.replace("Cases", "Tests.") + ".Called"
            text = text.replace(f"import {all_}\n", "".join(f"import {f}\n" for f in mine), 1).replace(all_.replace("Called", "called"), f"(some_called_on {chip})")
            path = os.path.join(".lake", "check", cases + ".lean")
            with open(os.path.join(ROOT, path), "w", encoding="utf-8") as f: f.write(text)
            imports |= {i for i in re.findall(r"^import (\S+)", text, re.M) if before.place(i)}
            commands[name] = f"lake env lean --run {path} | $TRACE_WITH python3 scripts/chips/{script}", needs
        if self.part("files"): self.lake("these files", sorted(imports) if self.part("rest") and self.only is None else sorted(self.files))
        if self.part("rest"):
            for name, (command, needs) in commands.items(): self.start(name, command, needs)

    def demo(self):
        if self.part("files"): self.lake("demo files", ["Demo", "leanlean"])
        if self.part("proofs"): self.lake("demo proofs", ["DemoChecks"])
        if self.part("rest"):
            self.start("demo film", "lake exe leanlean Demo/Program.lean --out .lake/check/life && .lake/check/life > .lake/check/film.txt && gunzip -c Demo/film.txt.gz | cmp - .lake/check/film.txt",
                       same=lambda: [before.sources("App.Main", "Demo.Program"), before.sum_of("Demo/film.txt.gz"), before.computer()])

    def programs(self):
        if self.part("files"):
            self.start("corpus tool", "python3 -I scripts/corpus/corpus.py build")
            self.wait()
        # These have a limit for each function, so nothing else may slow them down. Four at a time, because each one takes more than 1 GB, and a computer with many cores would run out.
        if self.part("rest"): self.start("ordinary programs", "python3 -I scripts/corpus/corpus.py --at-once 4 check")

    def lake(self, name, what):
        self.start(name, "lake build " + shlex.join(what))
        self.wait(name)

    def run(self):
        dirty = out("git", "status", "--porcelain")
        tree = out("git", "rev-parse", "HEAD^{tree}").strip()
        getattr(self, self.kind)()
        self.wait()
        if unknown := self.without - self.names: sys.exit(f"`{self.kind}` has no step {', '.join(sorted(unknown))}. It has {', '.join(sorted(self.names))}.")
        if out("git", "status", "--porcelain") != dirty or out("git", "rev-parse", "HEAD^{tree}").strip() != tree: sys.exit("Something changed here in the meantime, so this says nothing.")
        if self.said: print("Random numbers:", ", ".join(self.said))
        what = f"`{self.kind}`" + f" for {', '.join(self.files)}" * bool(self.files) + f", only the {self.only}," * bool(self.only)
        where = "what's in this folder, with changes that aren't committed" if dirty else f"tree {tree}"
        if self.missing:
            print(f"What ran of {what} passes for {where}. This still has to run somewhere: {', '.join(self.missing)}.")
            sys.exit(3)
        print(f"{what} passes for {where}.")


def main(words):
    kind, files, options = None, [], {"without": []}
    while words:
        word = words.pop(0)
        if word == "--everything": options["everything"] = True
        elif word == "--only" and words and words[0] in PARTS and "only" not in options: options["only"] = words.pop(0)
        elif word == "--without" and words: options["without"].append(words.pop(0))
        elif word.startswith("-") or kind is None and word not in KINDS: sys.exit(__doc__)
        elif kind is None: kind = word
        elif kind == "test": files.append(module(word))
        else: sys.exit(__doc__)
    if kind is None or files and options.get("only") == "proofs": sys.exit(__doc__)
    check = Check(kind, files, **options)
    # When somebody stops this from outside, what it started has to stop too.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("Stopped."))
    try: check.run()
    finally:
        check.stop()
        check.write_down()

if __name__ == "__main__": main(sys.argv[1:])
