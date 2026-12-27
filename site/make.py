#!/usr/bin/env python3
"""Make the LeanLean site: a folder of plain files that any web server can hand out.

    lake build LeanLean Tests && python3 -I site/make.py FOLDER

When the demo changes, its pieces have to be read out of Lean again, and written down in site/life.json:

    lake build DemoChecks && python3 -I site/make.py --demo

What goes in: the page (index.html, map.js, colors.js, drawing.js, card.png, film.txt.gz and the fonts), the map's program (map.wasm, built from map/), and graph.json, the data behind the map. life.json has the pieces of Game of Life in it, for a page of their own. They come from
- ideas.json, next to this file: what's built, what's trusted without a proof, their words, and which pieces of Game of Life to show, written by hand,
- the compiled library, with scripts/Links.lean: what uses what, down to the axioms,
- the Lean files: every definition as it stands, with the math and the plain English from the comment above it or from the README.
Only what's in LeanLean/ goes on the map. Tests, examples and programs don't.
If something in ideas.json doesn't fit the code any more, this says what, and ends with an error.

On GitHub, CHECKED is the folder that checked.py made. Then ideas.json and the Lean files come from there, from a version that has all its proofs checked, and only the page is the newest one.
"""
import collections, hashlib, json, lzma, os, re, shutil, subprocess, sys
sys.setrecursionlimit(20000)
here = os.path.dirname(os.path.abspath(__file__))
demo, checked = sys.argv[1] == "--demo", os.environ.get("CHECKED")
folder = None if demo else os.path.abspath(sys.argv[1])
clone = os.path.join(checked, "code") if checked else os.path.dirname(here)
hand = json.load(open(os.path.join(clone, "site", "ideas.json"), encoding="utf-8"))
if "trusted" not in hand:
    # The checked version is older than this form of ideas.json. So the newest one stands in for it, without the parts whose files aren't checked yet.
    hand = json.load(open(os.path.join(here, "ideas.json"), encoding="utf-8"))
    there = lambda f: os.path.isfile(os.path.join(clone, f.partition(" | ")[0]))
    later = {x["id"] for x in hand["ideas"] if not all(map(there, x.get("on", [])))}
    hand["ideas"] = [x for x in hand["ideas"] if x["id"] not in later]
    for x in hand["ideas"] + hand["trusted"]:
        if "kids" in x: x["kids"] = [k for k in x["kids"] if k not in later]
        if "tried" in x: x["tried"] = [f for f in x["tried"] if there(f)]
    for l in hand["lanes"]: l["parts"] = [i for i in l["parts"] if isinstance(i, dict) or i not in later]
    if later: print("Not checked yet, so it isn't on the map:", ", ".join(sorted(later)))
bad = []

def run(*a, cwd=clone): return subprocess.run(a, cwd=cwd, capture_output=True, text=True)
def git(*a): return run("git", *a).stdout.strip()
def read(path):
    with open(os.path.join(clone, path), encoding="utf-8") as f: return f.read()

# ---- from Lean: what uses what
raw = os.environ.get("LINKS")          # a file from an earlier run, to save time while trying things
kept = checked and os.path.join(checked, "proofs.json.xz")      # the list from the last time, next to what checked.py says about this one
if raw: links = json.load(open(raw))
elif kept and os.path.exists(kept): links = json.loads(lzma.open(kept).read())["links"]
else:
    mods = [f[:-5].replace("/", ".") for f in git("ls-files", "LeanLean/*.lean", "Tests/*.lean", *["Demo/*.lean"] * demo).split("\n") if f != "Demo/Write.lean"]
    r = run("lake", "env", "lean", "--run", "scripts/Links.lean", *mods, cwd=os.path.dirname(here))
    if r.returncode: sys.exit(r.stderr or "Links.lean failed")
    links = json.loads(r.stdout)
ours = {x["id"]: x for x in links["ours"]}
lib = {x["id"]: x for x in links["lib"]}

# Things that Lean made and that belong to nobody: look through them.
hidden = {i for i, x in ours.items() if x["line"] is None and not x["made"]}
def through(ids, seen):
    for i in ids:
        if i not in hidden: yield i
        elif i not in seen:
            seen.add(i); yield from through(ours[i]["says"] + ours[i]["uses"], seen)
says, uses = {}, {}
for i, x in ours.items():
    if i in hidden: continue
    s = [j for j in dict.fromkeys(through(x["says"], set())) if j != i]
    says[i], uses[i] = s, [j for j in dict.fromkeys(through(x["uses"], set())) if j != i and j not in s]

# Things that need each other become one node.
index, low, stack, on, same = {}, {}, [], set(), {}
def visit(v):
    index[v] = low[v] = len(index); stack.append(v); on.add(v)
    for w in says[v] + uses[v]:
        if w not in says: continue
        if w not in index: visit(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], index[w])
    if low[v] == index[v]:
        ring = []
        while not ring or ring[-1] != v: ring.append(stack.pop()); on.discard(ring[-1])
        ring.sort(key=lambda n: (ours[n]["line"] or 0, n))
        for w in ring: same[w] = ring
for v in says:
    if v not in index: visit(v)

# ---- words: the code as it stands, its math and its English
def statement(code):
    """A theorem without its proof."""
    if not re.match(r"(?:(?:private|protected|noncomputable) )*theorem ", code): return code
    depth = 0
    for i, c in enumerate(code):
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and code.startswith(":=", i): return code[:i].rstrip()
        elif depth == 0 and code.startswith("\n  | ", i): return code[:i].rstrip()
    return code
readme = read("README.md")
def in_readme(first):
    for b in re.finditer(r"```lean\n(.*?)```\n(.*?)(?=\n```|\n#|\Z)", readme, re.S):
        if first and first in re.sub(r"\s+", " ", b[1]):
            ma = re.search(r"- \*\*Math:\*\* (.*?)(?=\n- |\n\n|\Z)", b[2], re.S)
            en = re.search(r"- \*\*English:\*\* (.*?)(?=\n- |\n\n|\Z)", b[2], re.S)
            if ma and en: return ma[1].replace("\\", ""), re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", en[1])
    return None, None
def tidy(s): return s and re.sub(r"\s*\n\s*(?!- )", " ", re.sub(r"\n\s*- ", "\0", s)).replace("\0", "\n- ").strip()
sources = {}
def words(i):
    x = ours[i]
    file = x["module"].replace(".", "/") + ".lean"
    if x["line"] is None: return dict(file=file, line=None, code=x.get("shown") and "theorem " + x["shown"].replace("LeanLean.", "").replace("Tests.", ""), math=None, english=None, doc=None)
    text = sources.setdefault(file, read(file).split("\n"))
    code = "\n".join(text[x["start"] - 1:x["end"]])
    code = re.sub(r"\A\s*/--.*?-/\s*", "", code, flags=re.S)
    code = re.sub(r"\A(?:@\[(?!csimp)[^\n\]]*\]\s*)+", "", code)
    code = statement(code.rstrip())
    doc = x["doc"] or ""
    ma = re.search(r"\*\*Math:\*\* (.*?)(?=\n\s*\n|\Z)", doc, re.S)
    en = re.search(r"\*\*English:\*\* (.*?)(?=\n\s*\n|\Z)", doc, re.S)
    ma, en = ma and ma[1], en and en[1]
    if not (ma and en): 
        a, b = in_readme(re.sub(r"\s+", " ", code.split("\n")[0]))
        if a and b: ma, en = a, b
    if not en:      # no plain English under that name, but maybe a comment
        rest = re.sub(r"\*\*Math:\*\* .*?(?=\n\s*\n|\Z)", "", doc, flags=re.S).strip()
        en = re.sub(r"\*\*(.*?)\*\*", r"\1", rest.split("\n\n")[0]) or None
    return dict(file=file, line=x["line"], code=code, math=tidy(ma), english=tidy(en))

# ---- put it together
# The map shows only what's there, on two sides: what's built, and what it depends on that nobody has proved.
ideas = {x["id"]: x for x in hand["ideas"] + hand["trusted"]}
if len(ideas) != len(hand["ideas"] + hand["trusted"]): bad.append("two ideas have the same id")
trusts = [x["id"] for x in hand["trusted"]]
told = {}
inside = lambda i: ours[i]["module"].startswith("LeanLean.")
def here_or_bad(i, d):
    """Is this a definition of the library? Nothing else goes on the map."""
    if d not in says: bad.append(f"{i}: Lean doesn't know '{d}' any more")
    elif not inside(d): bad.append(f"{i}: '{d}' is in {ours[d]['module']}. Only what's in LeanLean/ goes on the map")
    else: return True
for x in ideas.values():
    i, state = x["id"], x.get("state")
    if not re.fullmatch(r"[a-z0-9-]+", i): bad.append(f"{i}: an id has only a-z, 0-9 and -")
    if (state == "trusted") != (i in trusts): bad.append(f"{i}: 'trusted' is the state of what's in the list `trusted`, and of nothing else")
    if state not in ("built", "trusted", None): bad.append(f"{i} is '{state}', and the map shows only what's there. Plans belong in README.md or log/design.md")
    for k in x.get("kids", []):
        if k not in ideas: bad.append(f"{i}: no idea {k}")
        elif k in trusts: bad.append(f"{i}: {k} is trusted, so it belongs in 'rests'")
    for k in x.get("rests", []):
        if k not in trusts: bad.append(f"{i}: nothing trusted is called {k}")
    for k in x.get("by", []):
        if k not in ideas or k in trusts: bad.append(f"{i}: no check {k}")
    for k in {"built": ["on"], "trusted": ["how", "wrong", "tested"]}.get(state, []):
        if not x.get(k): bad.append(f"{i} is {state}, so it needs '{k}'")
    if not state and (x.get("on") or x.get("defs")): bad.append(f"{i} has files or definitions, so it needs a state")
    if x.get("how") and state == "built" and not x.get("unproved") and not x.get("rests"): bad.append(f"{i} isn't a proof, so say under 'unproved' what that means")
    for f in x.get("on", []):
        if f.startswith("Tests/"): bad.append(f"{i}: {f} belongs in 'tried', because 'on' shows on the map")
    for f in x.get("on", []) + x.get("tried", []):
        path, _, word = f.partition(" | ")
        if not os.path.isfile(os.path.join(clone, path)): bad.append(f"{i}: {path} isn't on main")
        elif word and word not in read(path): bad.append(f"{i}: '{word}' isn't in {path}")
    for d in x.get("defs", []):
        if here_or_bad(i, d["lean"]): told[same[d["lean"]][0]] = d
    for d in x.get("more", []) + x.get("marks", []) + x.get("unless", []): here_or_bad(i, d)
for l in hand["lanes"]:
    for i in l["parts"]:
        if isinstance(i, str) and i not in ideas: bad.append(f"lane {l['name']}: no idea {i}")
named = {f.partition(" | ")[0] for x in ideas.values() for f in x.get("on", [])}
for f in git("ls-files", "LeanLean/*.lean").split("\n"):
    if f not in named: bad.append(f"{f} is on main, but no idea names it. Is there something new?")

# ---- what rests on what's trusted. Lean says it, wherever Lean can: a theorem is about our description of a chip if you need that description to know what the theorem says.
# So this follows what a theorem says and what the definitions in it are made of, but not its proof.
theorem = lambda i: ours[i]["kind"] == "theorem"
def meaning(start, seen):
    todo = list(start)
    while todo:
        i = same[todo.pop()][0]
        if i in seen: continue
        seen.add(i)
        for k in same[i]: todo += [j for j in (says[k] if theorem(k) else says[k] + uses[k]) if j in says and not theorem(j)]
    return seen
roots = {x["id"]: [same[d][0] for d in [d["lean"] for d in x.get("defs", [])] + x.get("more", []) if d in says] for x in hand["trusted"]}
# What a description of a chip is made of is as trusted as the description, if it stands in the same files. But it's written in words that all of the library shares, like Mem, and those aren't.
def at_home(i, d): return ours[d]["module"].replace(".", "/") + ".lean" in {f.partition(" | ")[0] for f in ideas[i].get("on", [])}
shared = meaning([d for x in hand["ideas"] for d in [d["lean"] for d in x.get("defs", [])] + x.get("more", []) if d in says and not theorem(d) and not meaning([d], set()) & {r for l in roots.values() for r in l}], set())
below = {i: {j for j in meaning(roots[i], set()) - shared if at_home(i, j)} | set(roots[i]) for i in trusts}
side = set().union(*below.values())
# The definitions that say it, for each trusted idea: a claim that has one of them in it rests on that idea.
says_it = {i: {same[d][0] for d in ideas[i].get("marks", []) if d in says} or set(roots[i]) for i in trusts}
BIT = {i: 1 << n for n, i in enumerate(trusts)}
about_ = {}
def says_what(i):
    """What you have to know to read this, as the trusted ideas in it, one bit each."""
    i = same[i][0]
    if i not in about_:
        m = sum(BIT[t] for t in trusts if i in says_it[t])
        for k in same[i]:
            for j in dict.fromkeys(says[k] if theorem(k) else says[k] + uses[k]):
                if j in says and same[j][0] != i and not theorem(j): m |= says_what(j)
        about_[i] = m
    return about_[i]
def claims(i):
    """The same, for a theorem. A whole program has all its memory to itself, so where a value goes in there is nobody else's business: that's what `unless` is for."""
    names = {j for k in same[same[i][0]] for j in says[k]}
    return says_what(i) & ~sum(BIT[t] for t in trusts if theorem(i) and names & set(ideas[t].get("unless", [])))
def rests_on(i):
    """The trusted ideas that a definition or a theorem rests on, one bit each."""
    return finish(claims(i) | (BIT["checker"] if any(theorem(k) or ours[k]["axioms"] for k in same[i]) else 0))
def finish(m):
    if m & (BIT["x86"] | BIT["arm"] | BIT["linux"]): m |= BIT["works"]
    return m
def tried(x):
    """What the claims in the tests of a part rest on. The tests aren't on the map, but they have the code that this part makes, and what that rests on."""
    m = 0
    for f in x.get("tried", []):
        path, _, word = f.partition(" | ")
        module, name = path[:-5].replace("/", "."), re.match(r"def (\S+)$", word)
        for i in says:
            if not theorem(i) or inside(i): continue
            if name and re.search(rf"\b{re.escape(name[1])}\.(?:arm\.)?compiled$", i) or not word and ours[i]["module"] == module: m |= claims(i)
    return m
order, number, libs = [], {}, {}
def add(i):
    todo = [i]
    while todo:
        i = same[todo.pop()][0]
        if i in number: continue
        number[i] = len(order); order.append(i)
        todo += [j for k in same[i] for j in says[k] + uses[k] if j in says]
for x in ideas.values():
    for d in x.get("defs", []):
        if d["lean"] in says: add(d["lean"])
    for d in x.get("more", []):
        if d in says: add(d)
bit = {"propext": 1, "Classical.choice": 2, "Quot.sound": 4}
def mask(a):
    for y in a:
        if y not in bit: bad.append(f"a new axiom: {y}"); bit[y] = 8
    return sum({bit[y] for y in a})
def about(i, d):
    """What the page says about one definition. `d` is what somebody wrote about it by hand, or nothing."""
    ring = same[i]
    ws = [words(k) for k in ring]
    kinds = dict(theorem="theorem", structure="structure", inductive="inductive")
    x, w = ours[i], ws[0]
    code = "\n\n".join(c["code"] for c in ws if c["code"]) or None
    kind = "class" if (code or "").startswith("class ") else "instance" if re.match(r"(?:\w+ )*instance\b", code or "") else "abbrev" if re.match(r"(?:\w+ )*abbrev ", code or "") else kinds.get(x["kind"], "def")
    n = dict(name=d and d.get("name") or x["name"].removeprefix("LeanLean.").removeprefix("Tests."), kind=kind, file=w["file"], line=w["line"], code=code, math=w["math"], english=w["english"])
    if x["made"]: n["made"] = x["name"].rsplit(".", 1)[1]
    if len(ring) > 1: n["with"] = [ours[k]["name"].removeprefix("LeanLean.") for k in ring[1:]]
    if d:
        if d.get("code"): n["code"] = d["code"]
        n["purpose"] = d["purpose"]
        if d.get("math"): n.update(math=d["math"], english=d["english"], ours=1)
        if not n["math"] or not n["english"]: bad.append(f"{d['name']} has no math or no English in the code or the README any more")
    n["axioms"] = mask(x["axioms"])
    return n
nodes = []
for i in order:
    n, ring = about(i, told.get(i)), same[i]
    pick = lambda group: list(dict.fromkeys(number[same[j][0]] for k in ring for j in group[k] if j in says and same[j][0] != i))
    n["says"] = pick(says); n["uses"] = [j for j in pick(uses) if j not in n["says"]]
    used = list(dict.fromkeys(j for k in ring for j in says[k] + uses[k] if j in lib))
    n["lib"] = [libs.setdefault(j, len(libs)) for j in used if lib[j]["axioms"]]
    n["plain"] = len(used) - len(n["lib"])
    n["needs"] = rests_on(i)
    if i in side: n["trusted"] = [t for t in trusts if i in below[t]]
    nodes.append({k: v for k, v in n.items() if v not in (None, [], "", 0)})
library = [[lib[j]["name"], lib[j]["module"], mask(lib[j]["axioms"]), lib[j]["kind"]] for j in libs]

# What an idea rests on, says Lean: go down from its definitions, and stop at the first ones that belong to another idea.
home = collections.defaultdict(set)
for x in hand["ideas"]:
    for d in x.get("defs", []):
        if d["lean"] in says: home[number[same[d["lean"]][0]]].add(x["id"])
def rests(i):
    start = [n for n, h in home.items() if i in h]
    seen, found, todo = set(start), {}, list(start)
    while todo:
        n = nodes[todo.pop()]
        for j in n.get("says", []) + n.get("uses", []):
            if j in seen: continue
            seen.add(j)
            others = home.get(j, set()) - {i}
            for o in others: found[o] = found.get(o, 0) + 1
            if not others: todo.append(j)
    return sorted(found, key=lambda o: -found[o])
def seen(x):
    y = {k: v for k, v in x.items() if k not in ("defs", "more", "tried", "marks", "unless", "rests")}
    if x.get("more"): y["more"] = [number[same[d][0]] for d in x["more"] if d in says]
    if x.get("defs"):
        y["defs"] = [number[same[d["lean"]][0]] for d in x["defs"] if d["lean"] in says]
        y["rests"] = rests(x["id"])
    if x.get("state") == "built":
        # What isn't a proof has only what's written by hand. For all the rest, Lean checked it, and the claims in it say what they're about.
        m = sum(BIT[t] for t in x.get("rests", []))
        if not x.get("how"):
            for d in [d["lean"] for d in x.get("defs", [])] + x.get("more", []):
                if d in says: m |= nodes[number[same[d][0]]].get("needs", 0)
            m |= BIT["checker"] | tried(x)
        y["needs"] = finish(m)
    return y
show = [seen(x) for x in hand["ideas"]]
def with_kids(x):
    """What an idea that only holds others rests on: all that they do."""
    if "needs" not in x:
        x["needs"] = 0
        for k in x.get("kids", []): x["needs"] |= with_kids(shown[k])
    return x["needs"]
shown = {x["id"]: x for x in show}
for x in show: with_kids(x)
trust = [dict(seen(x), needs=BIT[x["id"]]) for x in hand["trusted"]]
for x in trust:
    # How many theorems of the library rest on it, also those that aren't on the map by themselves.
    x["count"] = sum(1 for i in says if inside(i) and theorem(i) and rests_on(i) & x["needs"])

# ---- Game of Life: a program made with the library, so it has a page of its own. Its pieces, and which of them needs which, going by Lean.
# The normal build leaves it out. So this comes from life.json here, from the last time that the demo changed, and the check on GitHub made sure then that it's what Lean says about proofs that hold.
pieces_file = os.path.join(clone, "site", "life.json")
pieces = {}
for d in hand["life"] if demo else []:
    if d["lean"] not in says: bad.append(f"Game of Life: Lean doesn't know '{d['lean']}' any more")
    else: pieces[same[d["lean"]][0]] = d
def needs(i):
    """The other pieces that this one needs, and the ideas on the map that it stands on. Everything that isn't a piece itself gets looked through."""
    seen, todo, got, found = {i}, [i], [], collections.Counter()
    while todo:
        for j in dict.fromkeys(same[k][0] for v in same[todo.pop()] for k in says[v] + uses[v] if k in says):
            if j in seen: continue
            seen.add(j)
            if j in pieces: got.append(j)
            elif inside(j): found.update(home.get(number.get(j), ()))
            else: todo.append(j)
    return got, sorted(found, key=lambda o: (-found[o], o))      # always in the same order, because this gets compared
# How big the program is comes from the demo itself, where Lean checks it.
size = re.search(r"^example : main\.file\.length = (\d+) ", read("Demo/Program.lean"), re.M)
size = f"{int(size[1]):,}" if size else ""
found = {i: needs(i) for i in pieces}
def under(i): return {j for k in found[i][0] for j in {k} | under(k)}
life = []
for i, d in pieces.items():
    d = {k: v.replace("{size}", size) if isinstance(v, str) else v for k, v in d.items()}
    n, (got, stands) = about(i, d), found[i]
    got = [j for j in got if not any(j in under(k) for k in got)]      # what another one brings along doesn't need a link of its own
    if d.get("code") and d["code"] not in read(n["file"]): bad.append(f"Game of Life: '{d['code']}' isn't in {n['file']}")
    life.append(dict({k: v for k, v in n.items() if v is not None}, id=d["id"], where=d["where"].split(), needs=[pieces[j]["id"] for j in got], ideas=stands if d.get("stands") else []))

if demo:
    if bad: sys.exit("\n".join(bad))
    with open(pieces_file, "w", encoding="utf-8") as f: f.write("[\n" + ",\n".join(json.dumps(x, ensure_ascii=False) for x in life) + "\n]\n")
    sys.exit()
with open(pieces_file, encoding="utf-8") as f: life = json.load(f)
if [(x["id"], " ".join(x["where"]), x.get("purpose")) for x in life] != [(d["id"], d["where"], d.get("purpose")) for d in hand["life"]]: bad.append("the list of pieces of Game of Life has changed. Build the demo and run site/make.py --demo")
for x in life:
    for i in x["ideas"]:
        if i not in ideas: bad.append(f"Game of Life: no idea {i} any more. Build the demo and run site/make.py --demo")
# Its proofs were checked in the version that changed it last, so the links go there.
drawn = dict(commit=git("log", "-1", "--format=%H", "--", "Demo"), date=git("log", "-1", "--format=%cI", "--", "Demo"))

proofs = json.load(open(os.path.join(checked, "checked.json"))) if checked else dict(commit=git("rev-parse", "HEAD"))
at = lambda form: git("log", "-1", "--format=" + form, proofs["commit"])
all_ = [i for i in says if ours[i]["module"].startswith("LeanLean")]
data = dict(
    checked=dict(commit=proofs["commit"], date=at("%cI"), subject=at("%s"), lean=read("lean-toolchain").strip().split(":v")[-1]),
    repo="https://github.com/colsephiroth/leanlean",
    numbers=dict(nodes=len(nodes), links=sum(len(n.get("says", [])) + len(n.get("uses", [])) for n in nodes), library=len(library), all=len(says)),
    lanes=hand["lanes"], ideas=show, trusted=trust, lean=nodes, library=library)
text = "{\n" + ",\n".join(f'"{k}": ' + ("[\n" + ",\n".join(json.dumps(x, ensure_ascii=False, separators=(",", ":")) for x in v) + "\n]" if isinstance(v, list) else json.dumps(v, ensure_ascii=False)) for k, v in data.items()) + "\n}\n"
os.makedirs(folder, exist_ok=True)
with open(os.path.join(folder, "graph.json"), "w", encoding="utf-8") as f: f.write(text)
with open(os.path.join(folder, "life.json"), "w", encoding="utf-8") as f: json.dump(dict(repo=data["repo"], checked=drawn, pieces=life), f, ensure_ascii=False, separators=(",", ":"))
for f in ("map.js", "colors.js", "drawing.js", "card.png", "film.txt.gz"): shutil.copy(os.path.join(here, f), folder)
with open(os.path.join(here, "index.html"), encoding="utf-8") as f: page = f.read()
page, there = re.subn(r"<!--size-->[\d,]*<!--/size-->", size, page)
if not size or not there: bad.append("the size of Game of Life isn't in Demo/Program.lean or on the page any more")
with open(os.path.join(folder, "index.html"), "w", encoding="utf-8") as f: f.write(page)
# How Cloudflare serves the folder. The site only answers at leanlean.fillinger.xyz, because the workers.dev address would skip that domain's protections.
with open(os.path.join(folder, "wrangler.json"), "w", encoding="utf-8") as f:
    json.dump(dict(name="leanlean", compatibility_date="2026-12-17", workers_dev=False, preview_urls=False, observability=dict(enabled=True), assets=dict(directory=".")), f, indent=1)
with open(os.path.join(folder, ".assetsignore"), "w", encoding="utf-8") as f: f.write("wrangler.json\n.assetsignore\n.wrangler\n.git\n.gitignore\nnode_modules\n")
shutil.copytree(os.path.join(here, "fonts"), os.path.join(folder, "fonts"), dirs_exist_ok=True)

# The map's program, always from its source. The same Rust makes the same file, byte by byte, so anybody can check the one on the site.
def program():
    if not shutil.which("cargo"): return "there's no Rust here (https://rustup.rs)"
    r = subprocess.run(["cargo", "build", "--release", "--locked", "--target", "wasm32-unknown-unknown"], cwd=os.path.join(here, "map"), capture_output=True, text=True)
    if r.returncode: return r.stderr.strip()
    wasm = os.path.join(here, "map", "target", "wasm32-unknown-unknown", "release", "map.wasm")
    shutil.copy(wasm, folder)
    with open(wasm, "rb") as f: b = f.read()
    print("Program: map.wasm,", len(b) // 1024, "KB, SHA-256", hashlib.sha256(b).hexdigest())
wrong = program()
if wrong:
    if os.environ.get("GITHUB_ACTIONS"): sys.exit("The map's program didn't build: " + wrong)
    print("No map.wasm, so this page shows the map as a list:", wrong)

print("Commit:", data["checked"]["commit"][:7], data["checked"]["subject"])
print("Built:", sum(1 for x in show if x.get("state")), "| not a proof:", ", ".join(x["id"] for x in show if x.get("how")))
for x in trust: print(f"Trusted: {x['id']}: {sum(1 for y in show if y.get('state') and y['needs'] & x['needs'])} parts and {x['count']} theorems rest on it, {len(below[x['id']])} definitions in it")
print("From Lean:", data["numbers"], f"| in LeanLean/ and not on the page: {len(all_) - sum(1 for i in order if ours[i]['module'].startswith('LeanLean'))} of {len(all_)}", f"| {len(text) // 1024} KB")
if checked:      # for checked.py, the next time
    if not os.path.exists(kept):
        with lzma.open(kept, "wb") as f: f.write(json.dumps(dict(proofs, links=links), ensure_ascii=False, separators=(",", ":")).encode())
    shutil.copy(kept, folder)
# On GitHub, a line like this shows up as an error on the run's page.
mark = "::error title=site/ideas.json doesn't fit the code::" if os.environ.get("GITHUB_ACTIONS") else "WRONG "
for x in dict.fromkeys(bad): print(mark + x)
print("Everything fits." if not bad else "Look at these, and change site/ideas.json.")
sys.exit(1 if bad else 0)
