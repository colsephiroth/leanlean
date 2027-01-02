"""Ordinary Lean programs through compile_def. Corpus/README.md says what for.

    corpus.py build                                               makes the tool. The other ones need it
    corpus.py count OUT.jsonl                                     tries them all, with one line in OUT for each program
    corpus.py count OUT.jsonl --only PROGRAM...                   tries just these, and leaves the other lines in OUT as they are
    corpus.py check                                               is there anything in Corpus/count.jsonl that doesn't work any more? This is quick, and with `check.py programs` it only tries what's different since the last time
    corpus.py compare OLD.jsonl NEW.jsonl                         what compiles in one count and not in the other. It fails if something got lost
    corpus.py page COUNT.jsonl                                    writes the page about a count, like Corpus/Count.md
    corpus.py said                                                does Lean's version of each program print what Lean's tests expect?

Before the command there can be --seconds N, how long one function may take, and --at-once N. A program is called by its folder and name, like HumanEval/HumanEval133.
"""
import argparse, collections, concurrent.futures, glob, json, os, re, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(HERE, "scripts", "chips"))
import before
TOOL, PROGRAMS, COUNT = (os.path.join(HERE, p) for p in (".lake/build/bin/corpus", "Corpus/programs", "Corpus/count.jsonl"))

# What the compiler said, and what that means. The first line that fits counts.
GAPS = [
    ("partial", "Functions that nobody proved to end: `partial`, `while`, `partial_fixpoint`, also in Lean's library", r"\[partial\]|marked partial|_unsafe_rec|While\.0\.repeatM|Loop\.forIn"),
    ("made-up answers", "Answers that Lean makes up when there's none: `xs[i]!`, `toNat!`, `head!`", r"This makes up an answer|'(panic|mkPanic)"),
    ("slow", "Compiling takes too long, or too much memory", r"^too slow|^too much memory|^crash"),
    ("iterators", "Ranges like `1...=n`, and iterators like `xs.iter`", r"Std\.(Iter|Rx|Iterators)|Classical\.choice|internalState|\.iter\b|\.\.\.[=<]?|IteratorLoop|toIterM|Deflate|Shrink"),
    ("floats", "Numbers with a decimal point, `Float`", r"Float|toModel"),
    ("hash maps", "Hash maps and hash sets, which need `USize` and a hash", r"mkIdx|DHashMap|mixHash|hash\b"),
    ("USize", "`USize`", r"System\.Platform\.numBits|USize"),
    ("tree maps", "`TreeMap` and `TreeSet`", r"DTreeMap|TreeMap|TreeSet"),
    ("fractions", "Fractions, `Rat`", r"'Rat\.|\bRat\b"),
    ("bytes", "Making a `ByteArray` or a `FloatArray`", r"\{ data := |ByteArray|utf8Encode"),
    ("thunks", "Making a `Thunk`", r"\{ fn := "),
    ("each other", "Functions that call each other, in a way that the compiler can't do yet", r"These functions call each other"),
    ("registers", "Too much to remember at once for the registers", r"too much to remember|registers for that|so far I can only hand over \d"),
    ("ends", "Seeing that a function ends, when it isn't one plain number that gets smaller", r"gets smaller|calls itself with a smaller|one number that gets smaller|a number that gets smaller|WellFounded"),
    ("any type", "Calling a function that works for any type and calls itself, like `List.replicate`", r"works for any type|for one fixed type|for certain types"),
    ("matches", "A `match` where it can't rule out a case, or a condition that it can't prove", r"I don't know how to work this out|I can't see that this holds|still holds"),
    ("any size", "A number that may not fit in a register, from another function", r"fits in a register|a register can't hold more"),
    ("comparing", "Comparing two values with `=` or `==` on the way, or asking `x ∈ xs`", r"compares values|only compare numbers|decides something"),
    ("pieces of strings", "Pieces of strings, and their bytes", r"Slice|bytes of a string|String\."),
    ("own proof", "The compiler's own proof doesn't check", r"\(kernel\)|pplication type mismatch|counted this another way|doesn't check|The proof for|failed to synthesize|maximum recursion"),
    ("types", "Types that it can't describe yet", r"describe|with a value of this type|no one type|depends on|computed field"),
]
NAMES = {k: n for k, n, _ in GAPS} | {"letters": "Lean functions that go through a string: `for c in s`, `s.chars`, `s.split`, `s.toList`, `s.toNat!`", "other": "Something else"}
ON_STRINGS = r"^String\.(?!(append|ofList|push|length|toSlice|empty|singleton|mk)$)|String.*(ForIn|Iter)"


def gap(program, name, said):
    k = next((k for k, _, p in GAPS if re.search(p, said)), "other")
    if k != "iterators":
        return k
    # Lean goes through a string with an iterator inside. So what the function itself uses says which of the two it is.
    uses = program["uses"]
    mine = uses.get("program" if name == "main" else name, [])
    if any(re.search(ON_STRINGS, u) for u in mine):
        return "letters"
    if "Classical.choice" in said and not any(re.search(r"Iter|iter|Rx|Rc|Ro|Ri|Slice|PRange", u) for u in mine):
        return "letters" if any(re.search(ON_STRINGS, u) for us in uses.values() for u in us) else "partial"
    return k


def lines(path):
    out = []
    if os.path.exists(path):
        for l in open(path):
            try:
                out.append(json.loads(l))
            except ValueError:
                pass
    return out


def given(path):
    """The words that Lean's own tests start it with, and whether it's meant to fail."""
    path = re.sub(r"\.txt$", "", path) + ".init.sh"
    if not os.path.exists(path):
        return [], False
    text = open(path).read()
    # With two of them, the first one is for the test, and the other one for measuring.
    m = re.search(r"TEST_ARGS=\((.*?)\)", text)
    return m[1].split() if m else [], "TEST_EXIT=" in text


def run(path, secs, more):
    """One program. When the tool hangs on something, that gets left out, and it starts again."""
    skip, calls = {}, {}
    while True:
        with tempfile.TemporaryDirectory() as d:
            out = d + "/out"
            p = subprocess.Popen([TOOL, path, out, str(secs), *more, *skip], cwd=HERE, env=ENV, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            size, since, why = -1, time.time(), None
            while p.poll() is None:
                time.sleep(0.2)
                now = os.path.getsize(out) if os.path.exists(out) else 0
                if now != size:
                    size, since = now, time.time()
                try:
                    memory = int(open(f"/proc/{p.pid}/statm").read().split()[1]) * 4096
                except (OSError, IndexError, ValueError):
                    memory = 0
                calling = bool(calls_in(out)) if why is None and time.time() - since > 20 else False
                why = "too slow" if time.time() - since > (20 if calling else secs + 25) else "too much memory" if memory > MEMORY else None
                if why:
                    p.kill()
                    p.wait()
            said = lines(out)
        for l in said:
            if "call" in l and "start" not in l:
                calls[l["call"], l["text"]] = l
        last = said[-1] if said else {}
        if "start" not in last:
            return said, skip, list(calls.values())
        why = why or "crash"
        if "n" in last and "no=" + last["n"] not in skip:
            skip["no=" + last["n"]] = why
        elif "call" in last and "quiet=" + last["call"] not in skip:
            call = {k: last[k] for k in ("call", "text", "made")}
            # If Lean's own code didn't get through, there's nothing to compare. If ours didn't, that's a difference.
            calls[last["call"], last["text"]] = call | ({"no answer": "Lean's own code: " + why} if last["start"] == "Lean" else {"same": False, "lean": "", "ours": why})
            if not last["made"]:
                return said, skip, list(calls.values())
            skip["quiet=" + last["call"]] = why
        else:
            return said, skip, list(calls.values())


def calls_in(out):
    """Is it in the middle of a call?"""
    last = (lines(out) or [{}])[-1]
    return "call" in last and "start" in last


def name_of(path):
    return re.sub(r"\.lean(\.txt)?$", "", "/".join(path.split("/")[-2:]))


def one(path, secs, more=()):
    words, fails = given(path)
    said, skip, calls = run(path, secs, [*more, *("arg=" + w for w in words)])
    out = {"program": name_of(path)}
    if len(said) < 2:
        return out | {"left out": "it doesn't start"}
    head, what = said[0], said[1]
    if head["errors"]:
        return out | {"left out": "this Lean doesn't take it: " + " ".join(head["errors"][0].split())[:200]}
    if fails:
        return out | {"left out": "it's meant to fail"}
    if not head["pure"]:
        return out | {"left out": "it does more than print: " + " ".join(head["said errors"][0].split())[:200]}
    if what["odd"]:
        return out | {"left out": what["odd"][0]}
    if not what["functions"]:
        return out | {"left out": "it has no functions"}
    found = {"uses": what["uses"]}
    out |= {"functions": {}, "calls": sorted(calls, key=lambda c: (c["made"], c["call"], c["text"]))}
    for n, r, ms in [(l["n"], l["r"], l["ms"]) for l in said if "r" in l] + [(n[3:], r, 1000 * secs) for n, r in skip.items() if n.startswith("no=")]:
        out["functions"][n] = {"r": r, "s": round(ms / 1000)} | ({} if ok(r) else {"gap": gap(found, n, r)})
    return out


def ok(r):
    return r.startswith("ok")


def paths(only=()):
    ps = {name_of(p): p for p in sorted(glob.glob(PROGRAMS + "/*/*.lean") + glob.glob(PROGRAMS + "/*/*.lean.txt"))}
    for n in only:
        if n not in ps:
            sys.exit(f"There's no program {n}.")
    return [p for n, p in ps.items() if not only or n in only]


def in_order(work, on):
    """At the same time, and the answers in order."""
    with concurrent.futures.ThreadPoolExecutor(AT_ONCE) as pool:
        yield from pool.map(work, on)


def build():
    """leanc is the C compiler that comes with Lean."""
    os.makedirs(HERE + "/.lake/build", exist_ok=True)
    subprocess.run(["leanc", "-c", "-O2", "scripts/corpus/corpus.c", "-o", ".lake/build/corpus.o"], cwd=HERE, check=True)
    # Lake doesn't see a change in corpus.o, so without this it would keep a tool with the old one in it.
    if os.path.exists(TOOL):
        os.remove(TOOL)
    subprocess.run(["lake", "build", "LeanLean", "corpus.Said", "corpus"], cwd=HERE, check=True)


def count(out, only):
    before = {p["program"]: p for p in lines(out)} if only else {}
    done = []
    with open(out + ".part", "w") as f:
        for r in in_order(lambda p: one(p, SECONDS or 30), paths(only)):
            done.append(r)
            # An answer that's the same as Lean's doesn't have to be written down.
            for c in r.get("calls", ()):
                if c.get("same"):
                    c.pop("lean", None); c.pop("ours", None)
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
            f.flush()
    os.remove(out + ".part")
    now = before | {r["program"]: r for r in done}
    with open(out, "w") as f:
        f.writelines(json.dumps(now[n], ensure_ascii=False) + "\n" for n in sorted(now))
    print(first_line(lines(out)))
    return wrong(done)


def wrong(programs):
    """The most important thing: did our code ever say something else than Lean's?"""
    bad = [(p["program"], c) for p in programs for c in p.get("calls", ()) if c.get("same") is False]
    for name, c in bad:
        print(f"::error::A different answer in {name}: {c['text']}\n  Lean's code: {c['lean']}\n  ours:        {c['ours']}")
    return bool(bad)


def depends():
    """What counts for every program: the whole compiler, this script, the C in the tool, and the computer. Any change in there makes all of them run again."""
    return before.sources("LeanLean", "corpus.Corpus", "corpus.Said"), [(f, before.sum_of(f)) for f in ("scripts/corpus/corpus.c", "scripts/corpus/corpus.py")], before.tool("leanc"), before.python(), before.computer(), SECONDS


def check():
    old = [p for p in lines(COUNT) if any(ok(f["r"]) for f in p.get("functions", {}).values())]
    want = {p["program"]: [n for n, f in p["functions"].items() if ok(f["r"])] for p in old}
    at = {name_of(p): p for p in paths()}
    # The ones that were fine before with all of this don't have to run again: `scripts/chips/before.py`.
    base, known = before.key("program", depends()), before.known()
    def key(p):
        files = [f for f in (at[p["program"]], re.sub(r"\.txt$", "", at[p["program"]]) + ".init.sh") if os.path.exists(f)]
        return before.key(base, p["program"], p, [before.sum_of(f) for f in files])
    keys = {p["program"]: key(p) for p in old if p["program"] in at}
    same = {n for n, k in keys.items() if k in known}
    before.write_down(("same", keys[n], "ordinary_programs", n, "-") for n in sorted(same))
    everything = len(old)
    old = [p for p in old if p["program"] not in same]
    want = {p["program"]: want[p["program"]] for p in old}
    lost = 0
    new = []
    def work(name):
        return one(at[name], SECONDS or 200, ["only=" + n for n in want[name]]) if name in at else {"program": name, "left out": "it isn't there any more"}
    for r in in_order(work, want):
        new.append(r)
        for n in want[r["program"]]:
            f = r.get("functions", {}).get(n, {"r": r.get("left out", "it isn't there any more")})
            if not ok(f["r"]):
                lost += 1
                print(f"::error::This compiled before, and doesn't any more: {r['program']}, {n}\n  {f['r']}")
    # A call that got compared before has to be there again. Otherwise a mistake in the tool could make all of this look fine.
    had = sum("same" in c for p in old for c in p["calls"])
    has = sum("same" in c for p in new for c in p.get("calls", ()))
    print(f"{sum(map(len, want.values())) - lost} of {sum(map(len, want.values()))} functions still compile, counting `main`, and {sum(c.get('same', False) for p in new for c in p.get('calls', ()))} of {has} calls give Lean's answer.")
    if has < had and not lost:
        print(f"::error::Only {has} calls were compared, and the last count compared {had}.")
    bad = wrong(new) or lost > 0 or has < had
    compared = {p["program"]: sum("same" in c for c in p["calls"]) for p in old}
    def fine(r):
        name = r["program"]
        return all(ok(r.get("functions", {}).get(n, {"r": ""})["r"]) for n in want[name]) and not any(c.get("same") is False for c in r.get("calls", ())) and sum("same" in c for c in r.get("calls", ())) >= compared[name]
    before.write_down(("new", keys[r["program"]], "ordinary_programs", r["program"], "-") for r in new if not bad or fine(r))
    if same:
        print(before.ran(everything - len(same), len(same), "program"))
    return bad


def first_line(all_):
    ps = [p for p in all_ if "functions" in p]
    named = [f for p in ps for n, f in p["functions"].items() if n != "main"]
    whole = [p for p in ps if all(ok(f["r"]) for f in p["functions"].values())]
    calls = [c for p in ps for c in p["calls"] if "same" in c]
    return f"{len(whole)} of {len(ps)} programs compile whole, and {sum(ok(f['r']) for f in named)} of their {len(named)} functions. {sum(c['same'] for c in calls)} of {len(calls)} calls give the same answer as Lean's own code."


def short(text):
    """In one line, and with the names that the program uses. Lean puts something in front of a `private` one."""
    return " ".join(text.replace("_private.0.", "").split())[:230]


def never_compared(ps):
    """The functions that compile, and none of whose calls got compared, each with the reason."""
    out = []
    for p in ps:
        for n, f in p["functions"].items():
            mine = [c for c in p["calls"] if c["call"] == ("said" if n == "main" else n)]
            if ok(f["r"]) and not any("same" in c for c in mine):
                out.append((p["program"], n, short(mine[0]["no answer"]) if mine else "The program's own tests don't call it with anything that's written out, and nobody knows how to make up a value of its types."))
    return out


def page(path):
    all_ = lines(path)
    ps = [p for p in all_ if "functions" in p]
    out = ["# What compiles today", "", "`python3 -I scripts/corpus/corpus.py page Corpus/count.jsonl` makes this page. [README.md](README.md) says what the numbers mean.", "", f"**{first_line(all_)}**", ""]
    by = collections.defaultdict(list)
    alone = collections.Counter()
    for p in ps:
        for n, f in p["functions"].items():
            if not ok(f["r"]):
                by[f["gap"]].append((p["program"], n, f))
        g = {f["gap"] for f in p["functions"].values() if not ok(f["r"])}
        if len(g) == 1:
            alone[g.pop()] += 1
    order = sorted(by, key=lambda k: (-len({p for p, _, _ in by[k]}), k))
    out += ["## What stops the rest", "", "| Programs | Nothing else stops them | Functions | What's missing |", "| --- | --- | --- | --- |"]
    for k in order:
        out.append(f"| {len({p for p, _, _ in by[k]})} | {alone[k]} | {len(by[k])} | {NAMES[k]} |")
    where = collections.defaultdict(lambda: [0, 0, 0, 0])
    for p in ps:
        w = where[p["program"].split("/")[0]]
        rs = [ok(f["r"]) for n, f in p["functions"].items()]
        mine = [ok(f["r"]) for n, f in p["functions"].items() if n != "main"]
        w[0] += all(rs); w[1] += 1; w[2] += sum(mine); w[3] += len(mine)
    out += ["", "## Where they're from", "", "| Folder | Programs that compile whole | Functions that compile |", "| --- | --- | --- |"]
    out += [f"| `{k}` | {a} of {b} | {c} of {d} |" for k, (a, b, c, d) in sorted(where.items())]
    out += ["", "## What compiles whole", ""] + ["- " + p["program"] for p in ps if all(ok(f["r"]) for f in p["functions"].values())]
    never = never_compared(ps)
    if never:
        out += ["", "## What compiles, and no answer got compared", "", f"{len(never)} functions, `main` counted too. The claims say what they do. But nobody has seen them run.", ""] + [f"- {p}, `{n}`: {why}" for p, n, why in never]
    for k in order:
        out += ["", f"## {NAMES[k]}", ""] + [f"- {p}, `{n}`: {short(f['r'])}" for p, n, f in by[k]]
    with open(os.path.join(os.path.dirname(os.path.abspath(path)), "Count.md"), "w") as f:
        f.write("\n".join(out) + "\n")


def compare(old, new):
    a, b = ({(p["program"], n): f["r"] for p in lines(x) for n, f in p.get("functions", {}).items()} for x in (old, new))
    lost = 0
    for k in sorted(a.keys() | b.keys()):
        was, now = ok(a.get(k, "")), ok(b.get(k, ""))
        if now and not was:
            print("compiles now:", *k)
        if was and not now:
            lost += 1
            print("::error::This compiled before, and doesn't any more:", *k, "\n ", " ".join(b.get(k, "it isn't there any more").split())[:300])
    print("Before: " + first_line(lines(old)) + "\nNow:    " + first_line(lines(new)))
    return lost > 0


def said():
    """Nothing gets compiled with compile_def here. This looks at `Said`, which stands in for `IO`."""
    def work(path):
        expected = re.sub(r"\.txt$", "", path) + ".out.expected"
        if not os.path.exists(expected):
            return None
        r = one(path, 5, ["say"])
        c = next((c for c in r.get("calls", ()) if c["call"] == "said"), {})
        m = re.fullmatch(r'"\d+ (.*)= 0"', c.get("lean", ""), re.S)
        return r["program"], bool(m) and m[1].strip() == open(expected).read().strip(), c.get("no answer") or c.get("lean", "")[:200]
    rs = [r for r in in_order(work, paths()) if r]
    for name, same, text in rs:
        if not same:
            print(f"::error::{name} doesn't print what Lean's tests expect: {text}")
    print(f"{sum(s for _, s, _ in rs)} of {len(rs)} programs print what Lean's tests expect.")
    return not all(s for _, s, _ in rs)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--seconds", type=int)
    a.add_argument("--at-once", type=int, default=os.cpu_count())
    a.add_argument("--programs", help="another folder with folders of programs")
    c = a.add_subparsers(dest="command", required=True)
    c.add_parser("build"); c.add_parser("check"); c.add_parser("said")
    p = c.add_parser("count"); p.add_argument("out"); p.add_argument("--only", nargs="+", default=[])
    p = c.add_parser("compare"); p.add_argument("old"); p.add_argument("new")
    p = c.add_parser("page"); p.add_argument("path")
    a = a.parse_args()
    SECONDS, AT_ONCE, PROGRAMS = a.seconds, a.at_once, os.path.abspath(a.programs or PROGRAMS)
    if a.command in ("count", "check", "said"):
        lean = subprocess.run(["lean", "--print-prefix"], cwd=HERE, capture_output=True, text=True, check=True).stdout.strip()
        ENV = os.environ | {"LEAN_PATH": f"{HERE}/.lake/build/lib/lean:{lean}/lib/lean"}
        # What one program may take, in bytes.
        MEMORY = max(3e9, 0.9 * os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / AT_ONCE)
    sys.exit(bool({"build": build, "check": check, "said": said, "count": lambda: count(a.out, a.only), "compare": lambda: compare(a.old, a.new), "page": lambda: page(a.path)}[a.command]()))
