#!/usr/bin/env python3
"""Make the LeanLean site: a folder of plain files that any web server can hand out.

    lake build LeanLean Tests && python3 -I site/make.py FOLDER

When the demo changes, its pieces have to be read out of Lean again, and written down in site/life.json:

    lake build DemoChecks && python3 -I site/make.py --demo

What goes in: the page (index.html, map.js, colors.js, drawing.js, card.png, film.txt.gz and the fonts), road.json for the board on the first page, since.js and since.json for the page since the first day, the map's program (map.wasm, built from map/), and graph.json, the data behind the map. `code/` has a file for each compiled function, and `pages/` one for each Lean file: that's what a note shows when it's wide. notes.py makes the second kind with the proof explorer. life.json has the pieces of Game of Life in it, for a page of their own. They come from
- ideas.json, next to this file: what's built, what's trusted without a proof, their words, and which pieces of Game of Life to show, written by hand,
- the compiled library, with scripts/Links.lean: what uses what, down to the axioms, and the machine code of every compiled function with where each instruction comes from,
- the Lean files: every definition as it stands, with the math and the plain English from the comment above it, from the README or from a chapter in Snippets.
Only what's in LeanLean/ goes on the map. Tests, examples and programs don't.
If something in ideas.json doesn't fit the code any more, this says what, and ends with an error.

On GitHub, CHECKED is the folder that checked.py made. Then ideas.json and the Lean files come from there, from a version that has all its proofs checked, and only the page is the newest one.
"""
import collections, hashlib, json, lzma, os, re, shutil, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import notes
sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".github"))
import board as claimable   # who works on which piece, and does each one have a text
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
    if later: print("Not checked yet, so it isn't on the map:", ", ".join(sorted(later)))
bad = []

def run(*a, cwd=clone, **more): return subprocess.run(a, cwd=cwd, capture_output=True, text=True, env=os.environ | more)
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
    r = run("lake", "env", "lean", "--run", "scripts/Links.lean", *mods, cwd=os.path.dirname(here), SOURCES=clone)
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
def spaced(s): return " ".join(s.split())
def items(text):
    """Cut a text into its Lean commands, like scripts/Snippets.lean does: what it says, if there's a comment behind it, and the namespace that it stands in."""
    out, inside, depth, bare_ = [], [], 0, ""
    for part in re.split(r"(/-|-/)", text):
        if part == "/-": depth += 1
        elif part == "-/": depth = max(depth - 1, 0)
        elif not depth: bare_ += part
    for line in bare_.split("\n"):
        code, dashes, comment = line.partition("--")
        if code and not code.endswith(" "): code, comment = line, ""
        w = spaced(code)
        if not w or code[0] == " " or code.startswith(("termination_by", "decreasing_by")) or out and out[-1][0].startswith("@[") and out[-1][0].endswith("]"):
            if out: out[-1] = (spaced(out[-1][0] + " " + w), out[-1][1] or bool(comment.strip()), out[-1][2])
            continue
        if w.startswith("namespace "): inside = inside + w[10:].split(".")
        if w.startswith("end ") and inside[-len(w[4:].split(".")):] == w[4:].split("."): inside = inside[:-len(w[4:].split("."))]
        out.append((w.replace("_root_.LeanLean.", ""), bool(comment.strip()), ".".join(inside)))
    return out
NAMES = ("def", "theorem", "structure", "abbrev", "inductive", "class")
def named_(text):
    """Which word of it is the name, or nothing."""
    w = text.split(" ")
    k = next((k for k, x in enumerate(w) if x in NAMES), len(w))
    return k + 1 if k + 1 < len(w) else None
in_code = {}
def known():
    """Everything that stands in the checked version, by the last part of its name, or by its first word."""
    for f in git("ls-files", "LeanLean/*.lean", "Tests/*.lean", "Demo/*.lean").split("\n") if not in_code else []:
        for text, _, inside in items(read(f)):
            k = named_(text)
            in_code.setdefault(text.split(" ")[k].rpartition(".")[2] if k else text.split(" ")[0], []).append((text, inside))
    return in_code
def stands(text):
    """Does this stand in the code, word for word? Only the attribute in front may be missing, and it may stop where the proof or the body begins."""
    w, k = text.split(" "), named_(text)
    whole = text.startswith(("structure ", "class ", "inductive "))
    name = w[k].split(".") if k else []
    for code, at in known().get(name[-1] if k else w[0], []):
        for n in range(len(name) or 1):      # `def A.b` is also `def b` in the namespace `A`
            space, t = ".".join(name[:n]), " ".join(w[:k] + [".".join(name[n:])] + w[k + 1:]) if k else text
            if (not space or at == space or at.endswith("." + space)) and any(c == t or not whole and c.startswith((t + " :=", t + " where")) for c in (code, code.partition("] ")[2] if code.startswith("@[") else code)): return True
    return False
# The README and the chapters say things about pieces of Lean, and no check of main looks at them. So their words only count if all of the Lean above them stands in the checked version just like that.
shown = [read(f) for f in git("ls-files", "README.md", "Snippets/*.md").split("\n")]
blocks = [dict(flat=spaced(b[1]), items=items(b[1]), after=b[2], ok=None) for t in shown for b in re.finditer(r"```lean\n(.*?)```\n(.*?)(?=\n```|\n#|\Z)", t, re.S)]
outdated = set()
def in_design(first, name):
    """The math and the English from the README or a chapter, for the definition that begins with this line."""
    for p in blocks:
        here = first and first in p["flat"]
        if not here and not any((k := named_(t)) and f".{name}".endswith("." + t.split(" ")[k]) for t, _, _ in p["items"]): continue
        # What Lean says to a command isn't checked here, but a definition has to stand in the code even with a comment behind it.
        if p["ok"] is None: p["ok"] = all(c and not named_(t) or stands(t) for t, c, _ in p["items"])
        if not p["ok"]: outdated.add(name)
        elif here:
            ma = re.search(r"- \*\*Math:\*\* (.*?)(?=\n- |\n\n|\Z)", p["after"], re.S)
            en = re.search(r"- \*\*English:\*\* (.*?)(?=\n- |\n\n|\Z)", p["after"], re.S)
            if ma and en:
                outdated.discard(name)
                return ma[1].replace("\\", ""), re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", en[1])
    return None, None
def tidy(s): return s and re.sub(r"\s*\n\s*(?!- )", " ", re.sub(r"\n\s*- ", "\0", s)).replace("\0", "\n- ").strip()
def marked(s, code, math):
    """The comments in the Lean files don't always put a name in backticks when it's only one letter, and then it looks like a word. So `b` and `a - b` get theirs here. A large letter only does if the code or the math has such a name. An `a` by itself is a word, unless a comma or the end of the sentence comes next."""
    if not s or not code: return s
    has = set(re.findall(r"(?<![\w.'])[a-zA-Z](?![\w'])", re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S) + " " + re.sub(r"[ᵇˢⁿ₀-₉]", "", math or ""))) - {"A", "I", "C"} | set("bcdefghijklmnopqrstuvwxyz")
    one = r"⌊?(?:[A-Za-z]\([a-z]\)|[A-Za-z]|\d+[ᵇˢⁿ⁰¹²³⁴-⁹]*)⌋?"
    def mark(m):
        names = set(re.findall("[A-Za-z]", m[0]))
        return f"`{m[0]}`" if names and (names <= has if len(m[0]) > 1 else names <= has - (set() if re.match(r"[.,;:)]", m.string[m.end():]) else {"a"})) else m[0]
    return "".join(t if n % 2 else re.sub(rf"(?<![\w`'’.“/-]){one}(?: [-−+·/] {one})*(?![\w`'’”/-]|\.\w)", mark, t) for n, t in enumerate(re.split(r"(`[^`]*`|“[^”]*”)", s)))
def first_words(doc):
    rest = re.sub(r"\*\*Math:\*\* .*?(?=\n\s*\n|\Z)", "", doc or "", flags=re.S).strip()
    return tidy(re.sub(r"\*\*(.*?)\*\*", r"\1", rest.split("\n\n")[0])) or None
sources, skipped = {}, {}
def words(i):
    x = ours[i]
    file = x["module"].replace(".", "/") + ".lean"
    if x["line"] is None: return dict(file=file, line=None, code=x.get("shown") and "theorem " + x["shown"].replace("LeanLean.", "").replace("Tests.", ""), math=None, english=None, doc=None)
    text = sources.setdefault(file, read(file).split("\n"))
    all_ = "\n".join(text[x["start"] - 1:x["end"]])
    code = re.sub(r"\A\s*/--.*?-/\s*", "", all_, flags=re.S)
    code = re.sub(r"\A(?:@\[(?!csimp)[^\n\]]*\]\s*)+", "", code)
    skipped[i] = len(all_) - len(code)
    code = statement(code.rstrip())
    doc = x["doc"] or ""
    ma = re.search(r"\*\*Math:\*\* (.*?)(?=\n\s*\n|\Z)", doc, re.S)
    en = re.search(r"\*\*English:\*\* (.*?)(?=\n\s*\n|\Z)", doc, re.S)
    ma, en = ma and ma[1], en and en[1]
    if not (ma and en): 
        a, b = in_design(re.sub(r"\s+", " ", code.split("\n")[0]), x["name"])
        if a and b: ma, en = a, b
    if not en: en = first_words(doc)      # no plain English under that name, but maybe a comment
    return dict(file=file, line=x["line"], code=code, math=tidy(ma), english=marked(tidy(en), code, tidy(ma)), doc=doc)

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
called = {}
for i in says: called.setdefault(ours[i]["name"], i)      # by the name that people write, because a private theorem has a longer one inside of Lean
last_names = {x["name"].rsplit(".", 1)[-1] for x in ours.values()}
def parts(doc):
    """The parts of a comment, as the explorer in `explorer/` reads them: "**Goal:** text", and under some of them entries like "- `label`: says" with a line "Why:". The explorer checks if they fit. This only shows them."""
    out, part, entry, gap = {}, None, None, False
    for line in doc.split("\n"):
        t, deep = line.strip(), len(line) - len(line.lstrip())
        if not t: gap = True; continue
        if m := re.fullmatch(r"\*\*(Math|English|Goal|Extra|If|Proof|Ways|Refuses|Trusted):\*\* ?(.*)", t):
            part = out[m[1]] = dict(text=m[2], entries=[], end=""); entry = None
        elif not part: pass
        elif m := re.fullmatch(r"- `(.+?)`: (.*)", t):
            entry = dict(labels=m[1].split("`, `"), say=m[2], last="say")
            (part["entries"][-1].setdefault("inner", []) if deep >= 2 and part["entries"] else part["entries"]).append(entry)
        elif entry and (not gap or deep >= 2):
            if m := re.fullmatch(r"(Why|Math): (.*)", t): entry["last"] = m[1].lower(); t = m[2]; entry[entry["last"]] = t
            else: entry[entry["last"]] += " " + t
        elif part["entries"]: entry = None; part["end"] = (part["end"] + " " + t).strip()
        elif gap: part = None      # more words about the whole thing
        else: part["text"] += " " + t
        gap = False
    def clean(e):
        code = re.fullmatch(r"`(.+?)` is (.*)", e.get("math", ""))
        return dict(labels=e["labels"], say=e["say"], why=e.get("why", ""), **dict(code=code[1], math=code[2]) if code else {}, **{"inner": list(map(clean, e["inner"]))} if "inner" in e else {})
    return {k: dict(x, entries=list(map(clean, x["entries"]))) for k, x in out.items()}
def every(steps): return [s for t in steps for s in [t] + every(t.get("inner", []))]
upper = lambda t: t[:1].upper() + t[1:]

def walked(i, p):
    """A proof, told step by step. The words are in the comment above it, and `ideas.json` only says which proof it is. This puts them next to each other."""
    about = f"{i}: the proof of {p.get('of')}"
    if "steps" in p:      # a checked version from before December 30 has the words in `ideas.json`
        for s in p["steps"]: s.setdefault("by", [])
        return
    if p.get("of") not in called or not theorem(called[p["of"]]): bad.append(f"{about}: there's no such theorem any more"); return
    # A command makes the claim about the code of a function. Then the words are at the function.
    at_ = p.get("words", p["of"])
    if at_ not in called: bad.append(f"{about}: there's no {at_} any more"); return
    here_or_bad(i, called[p["of"]])
    said = parts(ours[called[at_]]["doc"] or "")
    if "Proof" not in said or "English" not in said: bad.append(f"{about}: the comment above {at_} has no **Proof:** or no **English:**"); return
    p.update(show=upper(said["English"]["text"]), start=upper(said["Proof"]["text"]), steps=said["Proof"]["entries"], end=upper(said["Proof"]["end"]))
    if len(ideas[i]["proof"]) > 1 and not p.get("name"): bad.append(f"{about} needs a 'name', because {i} has more than one proof")
    needed, todo = set(), [called[p["of"]], called[at_]]
    while todo:
        j = todo.pop()
        if j not in needed: needed.add(j); todo += [k for k in says[j] + uses[j] if k in says]
    spaces = [".".join(at_.split(".")[:n]) + "." for n in range(at_.count(".") + 1, 0, -1)] + [""]
    for s in every(p["steps"]):
        s.update(say=upper(s["say"]), why=upper(s["why"]))
        # Some of the steps are theorems that the proof goes by, and others only have a name in there.
        s["by"] = [d for l in s["labels"] for d in [next((z + l for z in spaces if called.get(z + l) in needed), None)] if d and inside(called[d])]
    text = " ".join([p["show"], p["start"], p["end"]] + [s["say"] + " " + s["why"] for s in every(p["steps"])])
    code = "\n".join([words(j)["code"] or "" for j in [called[p["of"]], called[at_]] + [d["lean"] for d in ideas[i].get("defs", [])[:1] if d["lean"] in ours]] + [s.get("code", "") + " " + " ".join(s["labels"]) for s in every(p["steps"])])
    said_ = set(re.findall(r"`([^`]+)`", text))
    for n in said_:
        if re.fullmatch(r"[^\W\d][\w']*", n) and n not in p.get("names", {}) and n not in hand.get("names", {}) and n not in last_names and not re.search(rf"(?<![\w'.]){re.escape(n)}(?![\w'])", code): bad.append(f"{about} says `{n}`, and nothing says what that is. Say it under 'names'")
    for n in p.get("names", {}):
        if n not in said_: bad.append(f"{about}: nothing in there says `{n}`, but it's under 'names'")
    for k in p.get("see", []):
        if k not in ideas: bad.append(f"{about}: no idea {k}")
theorem = lambda i: ours[i]["kind"] == "theorem"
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
    for p in x.get("proof", []): walked(i, p)
# How our goal needs each thing, or what it's there for if compiling Lean doesn't need it. A checked version from before December 28 doesn't have these yet.
if hand.get("goal"):
    for i, x in [(i, x) for i, x in ideas.items() if i != "leanlean"] + [(f"{i}, {d['lean']}", d) for i, x in ideas.items() for d in x.get("defs", [])]:
        above = {"Goal", "Extra"} & set(parts(ours[x["lean"]]["doc"] or "")) if x.get("lean") in ours else ()
        if above and (x.get("goal") or x.get("extra")): bad.append(f"{i} says what it's for in the comment above it already. Take 'goal' and 'extra' out of here")
        elif not above and bool(x.get("goal")) == bool(x.get("extra")): bad.append(f"{i} needs either 'goal', which says how our goal needs it, or 'extra', which says what it's for if compiling Lean doesn't need it")
named = {f.partition(" | ")[0] for x in ideas.values() for f in x.get("on", [])}
for f in git("ls-files", "LeanLean/*.lean").split("\n"):
    # A file that only imports others, like LeanLean/Machine.lean, has nothing of its own.
    if f not in named and not all(l.startswith("import ") for l in read(f).splitlines()): bad.append(f"{f} is on main, but no idea names it. Is there something new?")

# ---- what rests on what's trusted. Lean says it, wherever Lean can: a theorem is about our description of a chip if you need that description to know what the theorem says.
# So this follows what a theorem says and what the definitions in it are made of, but not its proof.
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
    return (says_what(i) | (BIT["c-code"] if theorem(i) and other_code(names) else 0)) & ~sum(BIT[t] for t in trusts if theorem(i) and names & set(ideas[t].get("unless", [])))
def other_code(names):
    """Does a claim with these names in it leave some code to somebody else? Then it's about a real chip, because C may use instructions that we don't describe, and it names code that has no claim of its own."""
    return bool(names & {"LeanLean.X86.RealChip", "LeanLean.Arm.RealChip"}) and any(j.endswith(".code") and j.removesuffix("code") + "compiled" not in ours for j in names if j in ours)
def rests_on(i):
    """The trusted ideas that a definition or a theorem rests on, one bit each."""
    return finish(claims(i) | (BIT["checker"] if any(theorem(k) or ours[k]["axioms"] for k in same[i]) else 0))
def finish(m):
    if m & (BIT["x86"] | BIT["arm"] | BIT["linux"] | BIT.get("wasm", 0)): m |= BIT["works"]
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
    for p in x.get("proof", []):
        for d in [p["of"]] + [d for s in every(p.get("steps", [])) for d in s["by"]]:
            if d in called: add(called[d])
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
        n.update({k: d[k] for k in ("goal", "extra") if d.get(k)} or {k.lower(): upper(p["text"]) for k, p in parts(x["doc"] or "").items() if k in ("Goal", "Extra")})
        if d.get("math"): n.update(math=d["math"], english=d["english"], ours=1)
        if (not n["math"] or not n["english"]) and not outdated & {ours[k]["name"] for k in ring}: bad.append(f"{d['name']} has no math or no English in the code, the README or Snippets any more")
    n["axioms"] = mask(x["axioms"])
    return n
# ---- the explorer: every compiled function, with its machine code and where each instruction comes from
# Links.lean did the hard part: which step made which instruction, and which place in the Lean function a step belongs to. This only puts it next to the words.
def place(i, at):
    """Lines and columns in the file, as places in the code that the page shows."""
    text = sources[ours[i]["module"].replace(".", "/") + ".lean"]
    def to(line, column): return sum(len(l) + 1 for l in text[ours[i]["start"] - 1:line - 1]) + column - skipped[i]
    return [to(*at[:2]), to(*at[2:])]
def split_(s):
    """The pieces of a Lean term, like `Returns`, `linux`, `(a, b)`."""
    out, depth, last = [], 0, ""
    for c in s:
        if c in "([{⟨": depth += 1
        if c in ")]}⟩": depth -= 1
        if c.isspace() and not depth: out.append(last); last = ""
        else: last += c
    return [x for x in out + [last] if x]
SMALL = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")
def commas(s):
    """The parts of `a, (b, c)`, going by the commas outside of any brackets."""
    out, depth = [""], 0
    for c in s:
        depth += (c in "([{⟨") - (c in ")]}⟩")
        if c == "," and not depth: out.append("")
        else: out[-1] += c
    return [x.strip() for x in out]
def bare(s):
    """Without brackets around all of it, if they don't make a pair."""
    return s[1:-1] if s[0] == "(" and len(split_(s)) == 1 and s[-1] == ")" and len(commas(s[1:-1])) == 1 else s
def in_math(s, proofs=()):
    """A short Lean term, in math: `gcd a (b - 1)` is gcd(a, b - 1). Nothing, if it isn't that simple. A proof that a function gets doesn't show, because it changes no answer."""
    s = re.sub(r"\{ value := ([\w.']+) \}", r"\1", s.strip())      # something that's only lent
    if not re.fullmatch(r"[\w\s.()+*,<%/^'?!-]+", s) or re.search(r"\b(?:fun|if|let|match)\b", s): return None
    if s[0] == "(" and s[-1] == ")" and len(split_(s)) == 1:
        parts = [in_math(p, proofs) for p in commas(s[1:-1])]
        return None if None in parts else f"({', '.join(map(bare, parts))})"
    l = split_(s)
    signs = [k for k in ("<", "+", "-", "*", "/", "%", "^") if k in l]
    if signs:
        k = l.index(signs[0]) if signs[0] == "<" else len(l) - 1 - l[::-1].index(signs[0])
        if not l[:k] or not l[k + 1:] or signs[0] == "-": return None      # a - b on a Nat stops at 0, and math has no short sign for that
        a, b = in_math(" ".join(l[:k])), in_math(" ".join(l[k + 1:]))
        if None in (a, b) or l[k] == "^" and not b.isdigit(): return None
        return a + b.translate(SMALL) if l[k] == "^" else f"⌊{bare(a)} / {b}⌋" if l[k] == "/" else f"{a} {dict(zip('*%', ['·', 'mod'])).get(l[k], l[k])} {b}"
    if not re.fullmatch(r"[\w.'?!]+", l[0]): return None
    args = [in_math(x) for x in l[1:] if x not in proofs]
    if None in args: return None
    return f"{l[0]}({', '.join(map(bare, args))})" if args else l[0]
types = {n for x in ours.values() if x["kind"] in ("inductive", "structure") and x["module"].startswith("Tests.") for n in [x["name"].removeprefix("Tests.")]}      # the tests' own types of data
PLAIN = set("Nat Int Bool Char String List Array Option Unit UInt8 UInt16 UInt32 UInt64 USize Word Address Buf Heap Pool Holder 64".split())
def claim_in_math(shown):
    """The claim that `compile_def` proves, in math. It takes the words that the design has for each kind of claim.
    Each condition has to be in there. So if there's one that this doesn't know, there's no math, and the page only shows the Lean."""
    s = re.sub(r"✝", "", " ".join(shown.split()))
    l = split_(s)
    if ":" not in l: return None
    k = l.index(":")
    says = l[k + 1:]
    if len(says) < 4 or not re.fullmatch(r"(?:X86\.linux|Arm\.bare|Arm\.linux)", says[1]) or not says[2].endswith(".code"): return None
    kind, code = says[0], says[2]
    given, where, stand, proofs = [], [], [], []
    for b in l[1:k]:
        m = re.fullmatch(r"\(([\w' ]+) : (.*)\)", b)
        if not m: return None
        name, type_ = m.groups()
        at_, fine = re.fullmatch(r"At leanLayout ([\w']+)", type_), re.fullmatch(r"Fine leanCounts desk \(P\.bytes 64\)\.out (.*)", type_)
        if at_: where.append(f"{name} is where {at_[1]} lies in memory")
        elif fine:
            holders = [h.strip() for h in bare(fine[1]).split("::")]
            if holders.pop() != "others": return None
            for h in holders:
                v = re.fullmatch(r"Holder\.value ([\w']+) \(made ([\w']+)\)", h)
                if not v: return None
                stand.append(f"{v[1]} stands for {v[2]}")
            proofs.append(name)
        elif " < " in type_:
            x = in_math(type_)
            if not x: return None
            given.append(x); proofs.append(name)
        elif not all(w in PLAIN or w in types for w in re.findall(r"[\w.']+", type_)) or re.search(r"[^\w.'\s×()]", type_): return None
    if re.search(r"[+*/%^<]", " ".join(says[3:7] if kind == "Makes" else says[3:5])): return None      # numbers in there may be words, and those start over at 2^64
    lent = re.findall(r"\{ value := ([\w.']+) \}", says[3])
    where += [f"{x} is only lent, so nothing in it changes" for x in lent]
    if kind in ("Returns", "Runs"):
        x, y = in_math(says[3], proofs), in_math(says[4], proofs)
        if None in (x, y): return None
        rest = says[5:]
        if kind == "Runs": heap, rest = in_math(rest[0]), rest[1:]
        stack = in_math(bare(rest[0])) if rest else "0"
        if stack is None or kind == "Runs" and heap is None: return None
        needs = "" if stack == "0" else f", with {stack} boxes of stack"
        out = f"{code}{x if x[0] == '(' else f'({x})'} = {bare(y)}{needs}" if kind == "Returns" else \
              f"there are r and {heap}′ such that {bare(y)} can come to r and turn {heap} into {heap}′, and {code}({x}, {heap}) = (r, {heap}′){needs}. No box of memory gets lost"
        return "\n".join(filter(None, [("if " + " and ".join(given) + ", then") if given else "", out + "."] + ["Here " + w + "." for w in where]))
    if kind == "Makes" and says[3:5] == ["leanCounts", "desk"] and len(says) in (10, 11) and says[7:9] == ["others", "P"] and says[5].endswith(", P)"):
        x, y, room, stack = in_math(says[5][:-4] + ")"), in_math(says[6], proofs), in_math(says[9], proofs), in_math(bare(says[10])) if len(says) == 11 else "0"
        if None in (x, y, room, stack): return None
        return (f"let P be a pool where everything is right, {''.join(f'where {w}, ' for w in stand)}and where the others hold whatever they hold. " + (f"If {' and '.join(given)}, then the" if given else "Then the")
            + f" code always comes back from {x}, in {stack} boxes of stack, with a word that stands for {bare(y)}, or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than {bare(room)} boxes that nobody had ever used."
            + "".join(f" Here {w}." for w in where))
    return None
costs = {l[0]: l[1:] for l in (r.split(" | ") for r in read("costs.txt").split("\n")) if len(l) == 4 and l[1].isdigit()}
plain = lambda n: ".".join(x for x in n.split(".") if x != "arm")      # the same name on both kinds of chip
made = {(plain(r["name"]), r["arm"]): r for r in links["code"]}
short = lambda n: n.removeprefix("LeanLean.").removeprefix("Tests.").removeprefix("X86.").removeprefix("Arm.")
def compiled():
    """The functions to show: each one that has a claim, and the parts that the compiler made for it."""
    out = {}
    for i, x in ours.items():
        if not x["made"] or not x["name"].endswith(".compiled"): continue
        f = x["name"].removesuffix(".compiled")
        if {"other", "otherArm", "tiny", "tinyArm"} & set(f.split(".")): continue      # computers that only the tests know
        arm = "arm" in f.split(".")
        f = plain(f)
        out.setdefault(f, {})["arm" if arm else "x86"] = i
    return out
functions, slugs = [], {}
def explore(f, claims_):
    any_ = f.endswith(".any")
    source = f.removesuffix(".any")
    i = next((k for k in (source, *(j for j in ours if ours[j]["name"] == source)) if k in ours and ours[k]["line"]), None)
    if not i: return
    w = words(i)
    chips, steps = {}, {}
    for chip, c in sorted(claims_.items(), reverse=True):      # x86-64 first
        arm = chip == "arm"
        # The code of a function that makes values is the code of the version that takes care of memory.
        first = next((n for n in (f, f + ".making", source + ".making") if (n, arm) in made), None)
        if not first: continue
        parts, todo = [], [first]
        while todo:
            n = todo.pop(0)
            if n in [p["name"] for p in parts] or (n, arm) not in made: continue
            r = made[n, arm]
            calls = [plain(k) for k in r["calls"]]
            # Every function that it needs is somewhere behind it. A jump to the start of one is a call of that one.
            starts = dict(zip(r["starts"], calls))
            lines = [l[:4] + ([starts[l[4]] if l[4] in starts else l[4]] if len(l) > 4 else []) for l in r["lines"]]
            parts.append(dict(name=n, calls=calls, own=r["own"], args=r["args"], lines=lines, steps=[[a, re.sub(r"(?<=call )\S+", lambda m: plain(m[0]), b), c, [place(i, at) for at in l]] for a, b, c, l in r["steps"]]))
            todo += [k for k in calls if made.get((k, arm), {}).get("for") == made[first, arm]["for"] and k not in tops]
        cost = costs.get(f + (".arm" if arm else ""))
        shown = (ours[c].get("shown") or "").replace("LeanLean.", "").replace("Tests.", "")
        chips[chip] = dict(bytes=made[first, arm]["bytes"], stack=cost and cost[1], claim="theorem " + shown, math=claim_in_math(shown), needs=rests_on(c), axioms=mask(ours[c]["axioms"]), parts=parts)
    if not chips: return
    # Most of the time the steps are the same for both kinds of chip, and then they're only there once.
    both = list(chips.values())
    if len(both) == 2 and [p["steps"] for p in both[0]["parts"]] == [p["steps"] for p in both[1]["parts"]] and [p["name"] for p in both[0]["parts"]] == [p["name"] for p in both[1]["parts"]]:
        for p in both[1]["parts"]: del p["steps"]
    # What people wrote about this code: theorems that say it in their own words, with the math.
    by_hand = []
    for t in said.get(f, []):
        t_ = words(t)
        if t_["math"] and t_["english"]: by_hand.append(dict(name=short(ours[t]["name"]), chip="arm" if ".Arm." in ours[t]["module"] else "x86" if ".X86." in ours[t]["module"] else None, **{k: t_[k] for k in ("code", "math", "english", "file", "line")}))
    name = short(source)
    s = re.sub(r"[^A-Za-z0-9]+", "-", name).strip("-") + ("-any" if any_ else "")
    slugs[s] = slugs.get(s, 0) + 1
    if slugs[s] > 1: s += f"-{slugs[s]}"
    files = {ours[i]["module"].replace(".", "/") + ".lean"} | {ours[c]["module"].replace(".", "/") + ".lean" for c in claims_.values()}
    # The parts of the map that it belongs to: the ones that name it or its file as what they were tried with, and else the command that compiled it.
    line = f"Tests/{ours[i]['module'].removeprefix('Tests.').replace('.', '/')}.lean | def {name}"
    for_ = [x["id"] for x in hand["ideas"] if line in x.get("tried", [])]
    for_ += [x["id"] for x in hand["ideas"] if files & set(x.get("tried", [])) and x["id"] not in for_]
    if not for_: for_ = ["compile-def"]
    functions.append(dict(key=s, name=name + (" at any size" if any_ else ""), full=source, ideas=for_, **{c: chips[c]["bytes"] for c in chips}))
    # The math in a chapter stands for all of its example, so mostly for the claim. Here the math next to a function has to be about the function itself.
    if "**Math:**" not in (w["doc"] or ""): w.update(math=None, english=first_words(w["doc"]))
    return s, dict({k: v for k, v in w.items() if k != "doc" and v is not None}, name=functions[-1]["name"], full=source.removeprefix("LeanLean.") if source.startswith("LeanLean.") else None, ideas=for_, chips=chips, hand=by_hand[:6])
tops = compiled()
said = {}
for i in says:
    if theorem(i) and not ours[i]["made"] and ours[i]["line"]:
        for j in uses[i] + says[i]:
            if j in ours and ours[j]["made"] and ours[j]["name"].endswith(".compiled"): said.setdefault(plain(ours[j]["name"].removesuffix(".compiled")), []).append(i)
pages = dict(filter(None, (explore(f, c) for f, c in tops.items())))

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
    y = {k: v for k, v in x.items() if k not in ("defs", "more", "tried", "marks", "unless", "rests", "proof")}
    place_of = lambda l: [number[same[called[d]][0]] for d in l if d in called]
    def step(s): return {k: v for k, v in dict(s, by=place_of(s["by"]), inner=list(map(step, s.get("inner", [])))).items() if v and k != "labels"}
    if x.get("proof"): y["proof"] = [dict({k: v for k, v in p.items() if k != "words"}, of=place_of([p["of"]]), steps=list(map(step, p["steps"]))) for p in x["proof"] if "steps" in p]
    # The theorem that a walkthrough is about belongs to the idea, also if it isn't among its definitions.
    more = [number[same[d][0]] for d in x.get("more", []) if d in says] + [n for p in y.get("proof", []) for n in p["of"]]
    if more: y["more"] = list(dict.fromkeys(more))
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
found = {i: needs(i) for i in pieces}
def under(i): return {j for k in found[i][0] for j in {k} | under(k)}
life = []
for i, d in pieces.items():
    n, (got, rests) = about(i, d), found[i]
    got = [j for j in got if not any(j in under(k) for k in got)]      # what another one brings along doesn't need a link of its own
    if d.get("code") and d["code"] not in read(n["file"]): bad.append(f"Game of Life: '{d['code']}' isn't in {n['file']}")
    life.append(dict({k: v for k, v in n.items() if v is not None}, id=d["id"], where=d["where"].split(), needs=[pieces[j]["id"] for j in got], ideas=rests if d.get("stands") else []))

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

proofs = json.load(open(os.path.join(checked, "checked.json"))) if checked else dict(commit=git("rev-parse", "HEAD"), reader=hashlib.sha256(open(os.path.join(clone, "scripts", "Links.lean"), "rb").read()).hexdigest())
at = lambda form: git("log", "-1", "--format=" + form, proofs["commit"])
all_ = [i for i in says if ours[i]["module"].startswith("LeanLean")]
data = dict(
    checked=dict(commit=proofs["commit"], date=at("%cI"), subject=at("%s"), lean=read("lean-toolchain").strip().split(":v")[-1]),
    repo="https://github.com/colsephiroth/leanlean",
    numbers=dict(nodes=len(nodes), links=sum(len(n.get("says", [])) + len(n.get("uses", [])) for n in nodes), library=len(library), all=len(says)),
    names=hand.get("names", {}), goal=hand.get("goal"), ideas=show, trusted=trust, lean=nodes, library=library, functions=functions)
text = "{\n" + ",\n".join(f'"{k}": ' + ("[\n" + ",\n".join(json.dumps(x, ensure_ascii=False, separators=(",", ":")) for x in v) + "\n]" if isinstance(v, list) else json.dumps(v, ensure_ascii=False)) for k, v in data.items()) + "\n}\n"
os.makedirs(folder, exist_ok=True)
with open(os.path.join(folder, "graph.json"), "w", encoding="utf-8") as f: f.write(text)
with open(os.path.join(folder, "life.json"), "w", encoding="utf-8") as f: json.dump(dict(repo=data["repo"], checked=drawn, pieces=life), f, ensure_ascii=False, separators=(",", ":"))
os.makedirs(os.path.join(folder, "code"), exist_ok=True)
for k, p in pages.items():
    with open(os.path.join(folder, "code", k + ".json"), "w", encoding="utf-8") as f: json.dump(p, f, ensure_ascii=False, separators=(",", ":"))
# What the notes show when they're wide. Without CHECKED, the proof explorer reads it out of the build. With it, this takes what's there from the last time, because then nothing is built. NOTES is a folder from an earlier run of the
# explorer, to save time while trying things.
wide = checked and os.path.join(checked, "notes.json.xz")
if checked: told_ = notes.load(wide) if os.path.exists(wide) else None
else: told_ = dict(commit=proofs["commit"], items=notes.small(notes.read(os.environ["NOTES"]) if os.environ.get("NOTES") else notes.explore(clone)))
if told_:
    boxes = {ours[k]["name"]: number[i] for i in order for k in same[i] if ours[k]["name"] in told_["items"]}
    n_, size = notes.write(folder, told_["commit"], told_["items"], boxes, {f["full"]: f for f in reversed(functions)},
                           {x["id"]: [f.partition(" | ")[0] for f in x.get("on", []) + x.get("tried", [])] for x in hand["ideas"]})
    notes.keep(os.path.join(folder, "notes.json.xz"), told_["commit"], told_["items"])
    print(f"Notes: {n_} things, {len(boxes)} of them with a box, {size // 1024} KB, from {told_['commit'][:7]}")
else: print("No notes from the proof explorer yet, so a wide note only has the machine code. site/put.py makes them.")
# ---- the board on the first page: what has to be built before Lean itself compiles. road.json is written by hand, and road-count.json comes from the count. This puts the numbers into the words, and says which notes can start.
def road():
    r, c = (json.load(open(os.path.join(here, f), encoding="utf-8")) for f in ("road.json", "road-count.json"))
    later = {p["id"] for p in r["later"]["pieces"]}      # nothing on the way needs these, so they belong to no flag
    stops, notes_ = [s["id"] for s in r["stops"]], {p["id"]: p for p in r["pieces"] + r["later"]["pieces"]}
    wrong = lambda what: bad.append("On the first page's board (site/road.json), " + what)
    newest = {x["id"] for x in json.load(open(os.path.join(here, "ideas.json"), encoding="utf-8"))["ideas"]}
    for i, name in r["today"]:
        if i not in newest: wrong(f"'{name}' goes to {i}, and that's not in ideas.json")
    r["today"] = [[i if i in ideas else None, name] for i, name in r["today"]]
    if len(notes_) < len(r["pieces"]) + len(r["later"]["pieces"]): wrong("two notes have the same id")
    for i, p in notes_.items():
        if p.get("state") not in (None, "doing", "held"): wrong(f"{i} says '{p['state']}'. It's 'doing' or 'held', or nothing. When it's built, take the note out, and its name out of the other notes' 'needs'")
        if i in later:
            if "stop" in p or "step" in p: wrong(f"{i} is for later, so it can't have a stop or a step")
        elif p["stop"] not in stops or not 0 <= p["step"] < len(r["steps"]): wrong(f"{i} has no such stop or step"); continue
        for n in p.get("needs", []):
            if not (n[5:] in stops if n.startswith("STOP:") else n in notes_): wrong(f"{i} needs {n}, and there's no such note. If that's built, take it out")
            elif i in later: pass
            elif n in later: wrong(f"{i} needs {n}, and that's only for later. If it's needed on the way, give it a stop and a step")
            elif stops.index(n[5:] if n.startswith("STOP:") else notes_[n]["stop"]) > stops.index(p["stop"]): wrong(f"{i} needs {n}, which only comes after a later flag")
        p.setdefault("state", "later" if i in later else "waits" if p.get("needs") else "ready")
        counted = p.pop("counted", i)
        p.update(c["notes"].get(counted, {}))
        for k in ("what", "found"):
            for w in re.findall(r"\{(\w+)\}", p.get(k, "")):
                if w not in c["words"]: wrong(f"{i} asks for the number '{w}', and road-count.json doesn't have it")
                else: p[k] = p[k].replace("{" + w + "}", f"{c['words'][w]:,}")
    def before(i, seen=()):
        if i in seen: return True
        return any(before(n, (*seen, i)) for n in notes_[i].get("needs", []) if n in notes_)
    if any(map(before, notes_)): wrong("some notes wait for each other in a circle")
    for w in claimable.wrong(): wrong(w)
    # Who works on what stands on GitHub, where people claim a piece. A note with parts is started when one of them is.
    taken = claimable.held_now()
    for i, p in notes_.items():
        if p["state"] != "waits" and taken & {q["id"] for q in p.pop("parts", None) or [p]}: p["state"] = "doing"
    return dict(r, count=c["count"])
# ---- the page since the first day: since.json has the pieces that got built, and how much of Lean compiled at a few moments. What's left comes from the board, so the two always fit together.
def since(board):
    d = json.load(open(os.path.join(here, "since.json"), encoding="utf-8"))
    wrong = lambda what: bad.append("On the page since the first day (site/since.json), " + what)
    for k, what in ("pieces", "a piece"), ("counts", "a count"):
        when = [x["at"] for x in d[k]]
        if not all(re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", t) for t in when): wrong(f"{what} has a time that doesn't look like 2026-12-25T09:05:04Z")
        if when != sorted(when): wrong(f"{what} stands before an older one")
    names = [p["name"] for p in d["pieces"]]
    for n in names:
        if names.count(n) > 1: wrong(f"'{n}' is there twice")
    for p in board["pieces"]:
        if p["name"] in names: wrong(f"'{p['name']}' is built, and it's still on the board")
    for p in d["pieces"]:
        if not p.get("prs") and not p.get("commits"): wrong(f"'{p['name']}' doesn't say which pull request it was")
    c, new = board["count"], d["counts"][-1]
    if c["commit"] != new["commit"] or round(new["n"], -2) != c["compile"]: wrong(f"the newest count is from {new['commit']}, with {new['n']}. The board has one from {c['commit']}, with {c['compile']}")
    return dict(d, functions=c["functions"], stops=[{k: s[k] for k in ("id", "name")} for s in board["stops"]], left=[{k: p[k] for k in ("name", "stop", "state")} for p in board["pieces"]])
board = road()
for f, what in ("road.json", board), ("since.json", since(board)):
    with open(os.path.join(folder, f), "w", encoding="utf-8") as out: json.dump(what, out, ensure_ascii=False, separators=(",", ":"))
for f in ("index.html", "since.js", "map.js", "explorer.js", "wide.js", "colors.js", "drawing.js", "card.png", "film.txt.gz"): shutil.copy(os.path.join(here, f), folder)
# How Cloudflare serves the folder. The site only answers at leanlean.fillinger.xyz, because the workers.dev address would skip that domain's protections.
with open(os.path.join(folder, "wrangler.json"), "w", encoding="utf-8") as f:
    json.dump(dict(name="leanlean", compatibility_date="2026-12-17", workers_dev=False, preview_urls=False, observability=dict(enabled=True), assets=dict(directory=".")), f, indent=1)
with open(os.path.join(folder, ".assetsignore"), "w", encoding="utf-8") as f: f.write("notes.json.xz\nproofs.json.xz\nwrangler.json\n.assetsignore\n.wrangler\n.git\n.gitignore\nnode_modules\n")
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
# For checked.py, the next time. Without CHECKED, nobody has said that the proofs hold, so put.py makes sure of that before it puts this online.
list_ = kept or os.path.join(folder, "proofs.json.xz")
if not os.path.exists(list_):
    with lzma.open(list_, "wb") as f: f.write(json.dumps(dict(proofs, links=links), ensure_ascii=False, separators=(",", ":")).encode())
if kept: shutil.copy(kept, folder)
# On GitHub, a line like this shows up as an error on the run's page.
mark = "::error title=site/ideas.json doesn't fit the code::" if os.environ.get("GITHUB_ACTIONS") else "WRONG "
for x in dict.fromkeys(bad): print(mark + x)
if outdated: print("The README or a chapter in Snippets shows other Lean than the code for these, so their math and English from there are left out:", ", ".join(sorted(outdated)))
print("Everything fits." if not bad else "Look at these, and change site/ideas.json, site/road.json or site/since.json.")
sys.exit(1 if bad else 0)
