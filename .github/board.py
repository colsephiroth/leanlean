"""The board: what's still to build, one GitHub issue for each piece. The pieces themselves are files on main, in board/, and the issues are only copies of them that people can claim. board/README.md says what's in there.

    python3 -I .github/board.py list          every piece, and who has it if GitHub answers
    python3 -I .github/board.py show trees    one piece, whole
    python3 -I .github/board.py check         do the files fit together?

board.yml calls the other three, `issues`, `answer` and `quiet`: they make the issues, answer `/claim` and `/release`, and free a piece that nobody works on any more. CONTRIBUTING.md says how claiming goes.

Whoever comments on an issue is a stranger until we know better. So this takes nothing from a comment but the two commands, and who has a piece stands in a mark in our own answers. Nobody else's words count, and editing an old
comment changes nothing.
"""
import datetime, json, os, re, sys, urllib.error, urllib.parse, urllib.request
here = os.path.dirname(os.path.abspath(__file__))
top = os.path.dirname(here)
REPO = os.environ.get("GITHUB_REPOSITORY", "colsephiroth/leanlean")
BOT = "github-actions[bot]"
# Who says when it's time for a piece, and gives back anybody's: the name for our answers, and GitHub's number for the account. The number is what counts, because a name can go to somebody else. GitHub calls nobody the owner of a
# repository that belongs to an organization.
OWNER, OWNER_ID = "colsephiroth", 5067255
QUIET = 3        # days without a word before a piece is free again
MOST = 2         # pieces that one person can have at a time. The owner has no such limit, because all of our own tasks go by one name
COLORS = {"piece": "5319e7", "free": "0e8a16", "taken": "fbca04", "in review": "1d76db", "waits": "c5c5c5", "on hold": "e99695", "later": "bfdadc"}
SAYS = {"piece": "A piece on the board. Only our own check gives this one out", "free": "Nobody has it, and it can start", "taken": "Somebody works on it", "in review": "There's a pull request for it",
        "waits": "Another piece has to come first", "on hold": "Started by us. Ask before you take it", "later": "Nothing on the way to Lean itself needs it, so it isn't its turn yet"}
STATES = [k for k in COLORS if k != "piece"]

# ---- the pieces
def read(name):
    with open(os.path.join(top, "board", name), encoding="utf-8") as f: return json.load(f)
def pieces():
    """Every piece, in the order of the board. A note on the site can have `parts`: each of them is a piece of its own, and the note itself is none."""
    r, words = read("road.json"), read("road-count.json")["words"]
    fill = lambda s: re.sub(r"\{(\w+)\}", lambda m: f"{words[m[1]]:,}" if m[1] in words else m[0], s)
    stops = {s["id"]: s["name"] for s in r["stops"]}
    later = r["later"]["pieces"]              # these are on the way to no flag, and nobody starts one before its time
    names = {p["id"]: p.get("full", p["name"]) for p in r["pieces"] + later}
    out = []
    for p in sorted(r["pieces"], key=lambda p: p["step"]) + later:
        if p.get("state") == "doing": continue   # we're on it, or it never ends, like the daily reviews. So nobody can claim it
        for q in p.get("parts") or [p]:
            waits = [stops[n[5:]] if n.startswith("STOP:") else names.get(n, n) for n in p.get("needs", [])]
            out.append(dict(id=q["id"], name=q.get("full", q["name"]), what=fill(q["what"]), found=fill(q.get("found", "")), code=q.get("code"), math=q.get("math"), size=q.get("size", p["size"]), first=bool(q.get("first")),
                            stop=stops.get(p.get("stop")), later=p in later, waits=waits, held=p.get("state") == "held", part=p["name"] if q is not p else None))
    return out

def text(p):
    try:
        with open(os.path.join(top, "board", p["id"] + ".md"), encoding="utf-8") as f: return f.read().strip()
    except FileNotFoundError: return None

def whole(p):
    """The piece as one text. The issue has the same."""
    says = [p["what"]] + ([p["found"]] if p["found"] else [])
    if p["code"]: says.append(f"```lean\n{p['code']}\n```")
    if p["math"]: says.append(f"**Math:** {p['math']}" if "\n" not in p["math"] else f"**Math:**\n\n{p['math']}")
    facts = [f"- **Size:** {p['size']}", "- **For later:** nothing on the way to Lean itself needs this, so it isn't its turn yet" if p["later"] else f"- **On the way to:** {p['stop']}"]
    if p["part"]: facts.append(f"- **Part of:** {p['part']}")
    if p["waits"]: facts.append("- **Waits for:** " + ", ".join(p["waits"]))
    return "\n\n".join(says + ["\n".join(facts), text(p) or ""]).strip()

def wrong():
    """What doesn't fit, one sentence for each. The site reads these files as they are, so what's wrong has to be found here."""
    ps, bad = pieces(), []
    ids = [p["id"] for p in ps]
    for i in {i for i in ids if ids.count(i) > 1}: bad.append(f"two pieces have the id {i}")
    for p in ps:
        t = text(p)
        if not re.fullmatch(r"[a-z0-9-]+", p["id"]): bad.append(f"{p['id']} isn't an id: only small letters, numbers and -")
        if t is None: bad.append(f"board/{p['id']}.md isn't there. Every piece needs one, for somebody who has never seen this project")
        else:
            for h in ("## Where to start", "## Done when"):
                if h not in t: bad.append(f"board/{p['id']}.md has no part called '{h[3:]}'")
    there = {f[:-3] for f in os.listdir(os.path.join(top, "board")) if f.endswith(".md") and f != "README.md"}
    for i in sorted(there - set(ids)): bad.append(f"board/{i}.md is about no piece. If it's built, take the file out")
    return bad + wrong_road() + wrong_since()

def wrong_road():
    """The same for the notes in road.json, and what each one needs first."""
    r, c, bad = read("road.json"), read("road-count.json"), []
    later = {p["id"] for p in r["later"]["pieces"]}      # nothing on the way needs these, so they belong to no flag
    stops, notes = [s["id"] for s in r["stops"]], {p["id"]: p for p in r["pieces"] + r["later"]["pieces"]}
    if len(notes) < len(r["pieces"]) + len(r["later"]["pieces"]): bad.append("two notes have the same id")
    for i, p in notes.items():
        if p.get("state") not in (None, "doing", "held"): bad.append(f"{i} says '{p['state']}'. It's 'doing' or 'held', or nothing. When it's built, take the note out, and its name out of the other notes' 'needs'")
        if i in later:
            if "stop" in p or "step" in p: bad.append(f"{i} is for later, so it can't have a stop or a step")
        elif p.get("stop") not in stops or not 0 <= p.get("step", -1) < len(r["steps"]): bad.append(f"{i} has no such stop or step"); continue
        for n in p.get("needs", []):
            if not (n[5:] in stops if n.startswith("STOP:") else n in notes): bad.append(f"{i} needs {n}, and there's no such note. If that's built, take it out")
            elif i in later: pass
            elif n in later: bad.append(f"{i} needs {n}, and that's only for later. If it's needed on the way, give it a stop and a step")
            elif notes.get(n, {"stop": n[5:]}).get("stop") in stops and stops.index(n[5:] if n.startswith("STOP:") else notes[n]["stop"]) > stops.index(p["stop"]): bad.append(f"{i} needs {n}, which only comes after a later flag")
        for w in re.findall(r"\{(\w+)\}", p.get("what", "") + p.get("found", "")):
            if w not in c["words"]: bad.append(f"{i} asks for the number '{w}', and road-count.json doesn't have it")
    def before(i, seen=()):
        if i in seen: return True
        return any(before(n, (*seen, i)) for n in notes[i].get("needs", []) if n in notes)
    if any(map(before, notes)): bad.append("some notes wait for each other in a circle")
    return bad

def wrong_since():
    """And for since.json: the pieces that got built, and how much of Lean compiled at a few moments."""
    d, r, c, bad = read("since.json"), read("road.json"), read("road-count.json")["count"], []
    for k, what in ("pieces", "a piece"), ("counts", "a count"):
        when = [x["at"] for x in d[k]]
        if not all(re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", t) for t in when): bad.append(f"since.json: {what} has a time that doesn't look like 2026-12-25T09:05:04Z")
        if when != sorted(when): bad.append(f"since.json: {what} stands before an older one")
    names = [p["name"] for p in d["pieces"]]
    for n in sorted({n for n in names if names.count(n) > 1}): bad.append(f"since.json: '{n}' is there twice")
    for p in r["pieces"]:
        if p["name"] in names: bad.append(f"'{p['name']}' is built, and it's still on the board")
    for p in d["pieces"]:
        if not p.get("prs") and not p.get("commits"): bad.append(f"since.json: '{p['name']}' doesn't say which pull request it was")
    new = d["counts"][-1]
    if c["commit"] != new["commit"] or round(new["n"], -2) != c["compile"]: bad.append(f"since.json: the newest count is from {new['commit']}, with {new['n']}. road-count.json has one from {c['commit']}, with {c['compile']}")
    return bad

# ---- GitHub
class GitHub:
    def __init__(self): self.root, self.token = os.environ.get("GITHUB_API_URL", "https://api.github.com"), os.environ.get("GH_TOKEN")
    def ask(self, how, path, send=None):
        head = {"Accept": "application/vnd.github+json"} | ({"Authorization": f"Bearer {self.token}"} if self.token else {})
        q = urllib.request.Request(f"{self.root}/repos/{REPO}/{path}", method=how, data=None if send is None else json.dumps(send).encode(), headers=head)
        with urllib.request.urlopen(q, timeout=30) as a: return json.loads(a.read() or "null")
    def all(self, path):
        out, n = [], 1
        while True:
            some = self.ask("GET", f"{path}{'&' if '?' in path else '?'}per_page=100&page={n}")
            out += some; n += 1
            if len(some) < 100: return out

ours = lambda x: x["user"]["login"] == BOT and x["user"]["type"] == "Bot"
marked = lambda i: (re.match(r"<!-- piece: ([a-z0-9-]+) -->", i["body"] or "") or [None, None])[1]
labels = lambda i: {l["name"] for l in i["labels"]}
def issues(gh, state="open"): return {marked(i): i for i in gh.all(f"issues?state={state}&labels=piece") if "pull_request" not in i and ours(i) and marked(i)}

def holder(comments):
    """Who has the piece: (person, branch, since), and how far the comments are answered. Our own newest mark says it."""
    for c in reversed(comments):
        m = ours(c) and re.search(r"<!-- board: (?:(\S+) (\S+) (\S+)|free) upto (\d+) -->", c["body"])
        if m: return (m[1], m[2], m[3]) if m[1] else None, int(m[4])
    return None, 0
mark = lambda who, upto: f"<!-- board: {' '.join(who) if who else 'free'} upto {upto} -->"

def pull(gh, n, who, open_=None):
    """The open pull request for issue `n` from whoever has it, if there's one."""
    for p in gh.all("pulls?state=open") if open_ is None else open_:
        if p["user"]["login"].lower() == who[0].lower() and (re.search(rf"#{n}\b", (p["body"] or "") + " " + p["title"]) or p["head"]["ref"] == who[1]): return p

def set_state(gh, i, p, who, open_=None):
    """The label that fits, and the name of whoever has it."""
    now = "later" if p["later"] else "waits" if p["waits"] else "on hold" if p["held"] else "free"
    if who: now = "in review" if (pr := pull(gh, i["number"], who, open_)) and not pr["draft"] else "taken"
    want = {"piece", now} | ({"good first issue"} if p["first"] else set())
    have = labels(i)
    if want != have & (set(COLORS) | {"good first issue"}): gh.ask("PUT", f"issues/{i['number']}/labels", {"labels": sorted(want | (have - set(COLORS) - {"good first issue"}))})
    names = [a["login"] for a in i.get("assignees", [])]
    if gone := [a for a in names if not who or a.lower() != who[0].lower()]: gh.ask("DELETE", f"issues/{i['number']}/assignees", {"assignees": gone})
    if who and who[0].lower() not in [a.lower() for a in names]: gh.ask("POST", f"issues/{i['number']}/assignees", {"assignees": [who[0]]})

def builders(gh, k):
    """Who built piece `k`, for a piece that nobody claimed: whoever wrote the commit on main that took its file out of board/, and everybody that commit thanks with a `Co-authored-by`. A file that only got another name is a piece that isn't built, so that's nobody."""
    path = f"board/{k}.md"
    for c in gh.ask("GET", f"commits?path={path}&per_page=1"):
        if any(f["filename"] == path and f["status"] == "removed" for f in gh.ask("GET", f"commits/{c['sha']}")["files"]):
            return list(dict.fromkeys([a["login"] for a in [c["author"]] if a and a["type"] == "User"] + re.findall(r"(?im)^co-authored-by:.*<(?:\d+\+)?([a-z\d-]+)@users\.noreply\.github\.com>", c["commit"]["message"])))
    return []

def make(gh):
    """One issue for each piece, with the words from main."""
    # Somebody may have made a label by hand already. It keeps its color and its words. To GitHub, `Piece` and `piece` are the same label, so one that's written another way gets our name.
    have = {l["name"].lower(): l["name"] for l in gh.all("labels")}
    for l, c in COLORS.items():
        if l not in have: gh.ask("POST", "labels", {"name": l, "color": c, "description": SAYS[l]})
        elif have[l] != l: gh.ask("PATCH", "labels/" + urllib.parse.quote(have[l]), {"new_name": l})
    there, ps, open_ = issues(gh, "all"), pieces(), gh.all("pulls?state=open")
    for p in ps:
        turn = "**It isn't this one's turn yet.** Pieces with the label `free` can start now. When it's time for this one, " if p["later"] else "**To take it,** "
        body = (f"<!-- piece: {p['id']} -->\n{whole(p)}\n\n---\n{turn}write a comment with `/claim` and the name of your branch, like `/claim {p['id']}`, and start once the answer names you and that branch. "
                f"[CONTRIBUTING.md](https://github.com/{REPO}/blob/main/CONTRIBUTING.md) says the rest.\n\nThis text is a copy. The piece itself is on main, and this shows it: `python3 -I .github/board.py show {p['id']}`. A change here gets written over.")
        i = there.get(p["id"])
        if i is None: i = gh.ask("POST", "issues", {"title": p["name"], "body": body, "labels": ["piece"]}); print("new:", p["id"], i["number"])
        elif (i["title"], i["body"].replace("\r\n", "\n"), i["state"]) != (p["name"], body, "open"): i = gh.ask("PATCH", f"issues/{i['number']}", {"title": p["name"], "body": body, "state": "open"}); print("changed:", p["id"])
        set_state(gh, i, p, holder(gh.all(f"issues/{i['number']}/comments"))[0], open_)
    for k, i in there.items():
        if k not in {p["id"] for p in ps} and i["state"] == "open":
            # The name of whoever claimed it stays. This comes before the rest, so if GitHub doesn't answer, the next run does all of it.
            who = [] if i.get("assignees") else builders(gh, k)
            if who: gh.ask("POST", f"issues/{i['number']}/assignees", {"assignees": who}); print("built by:", k, *who)
            # GitHub leaves out a name without a word if that person may not have an issue here. So the comment has all of them, and without an @, so that nobody gets a message.
            by = f" Nobody had claimed it, and it was built by {' and '.join(who)}." if who else ""
            gh.ask("POST", f"issues/{i['number']}/comments", {"body": f"It's off the board now, because it's built, or because it isn't needed any more.{by} Thank you to whoever worked on it!"})
            gh.ask("PUT", f"issues/{i['number']}/labels", {"labels": sorted(labels(i) - set(STATES))})
            gh.ask("PATCH", f"issues/{i['number']}", {"state": "closed", "state_reason": "completed"}); print("off the board:", k)

def answer(gh, n):
    """Answer each `/claim` and `/release` on issue `n` that has no answer yet, the oldest first. So it doesn't matter who gets here first, or how often this runs."""
    i = gh.ask("GET", f"issues/{n}")
    p = next((p for p in pieces() if p["id"] == marked(i)), None)
    if not ours(i) or p is None or "piece" not in labels(i) or i["state"] != "open": return print("This is no piece of the board.")
    comments = sorted(gh.all(f"issues/{n}/comments"), key=lambda c: c["id"])
    who, upto = holder(comments)
    owner = lambda c: c["user"]["id"] == OWNER_ID
    for c in comments:
        m = re.match(r"/(claim|release)(?:[ \t]+(\S+))?[ \t]*(?:\r?\n|$)", c["body"])
        if c["id"] <= upto or c["user"]["type"] == "Bot" or not m: continue
        me, branch = c["user"]["login"], m[2] or ""
        if m[1] == "release":
            if who and (me.lower() == who[0].lower() or owner(c) or c["author_association"] == "COLLABORATOR"): who, say = None, "It's free again."
            else: say = "Nobody has it." if not who else f"@{who[0]} has it, so only they can give it back, or @{OWNER}."
        elif not re.fullmatch(r"[A-Za-z0-9][\w./-]{0,79}", branch): say = f"Please name your branch too, like `/claim {p['id']}`. The branch says which of your tasks has the piece."
        elif who and (me.lower(), branch) == (who[0].lower(), who[1]): say = f"It's yours, @{me}, on the branch `{branch}`."
        elif who: say = f"Not free: @{who[0]} has it, on the branch `{who[1]}`, since {who[2][:10]}. Please take another one."
        elif p["later"] and not owner(c): say = f"This one is for later, because nothing on the way to Lean itself needs it. @{OWNER} says when it's time. The pieces with the label `free` can start now."
        elif p["waits"]: say = "It can't start yet. First comes: " + ", ".join(p["waits"]) + "."
        elif p["held"] and not owner(c): say = f"We've started this one ourselves, and it's on hold. @{OWNER} can say if somebody else should take it."
        elif not owner(c) and sum(me.lower() in [a["login"].lower() for a in j.get("assignees", [])] for j in issues(gh).values() if j["number"] != n) >= MOST: say = f"You have {MOST} pieces already, @{me}. Finish one or give it back with `/release` first."
        else:
            who = (me, branch, c["created_at"])
            say = f"It's yours, @{me}, on the branch `{branch}`. Write a line here now and then, and open a pull request with `Part of #{n}` in it when there's something to see. After {QUIET} days without either, it's free again."
        upto = c["id"]
        gh.ask("POST", f"issues/{n}/comments", {"body": f"{say}\n{mark(who, upto)}"}); print(me, m[1], "->", say)
    set_state(gh, i, p, who)

def quiet(gh, now=None):
    """Free what nobody works on any more. An open pull request counts as work, however long it waits."""
    now, open_, ps = now or datetime.datetime.now(datetime.timezone.utc), gh.all("pulls?state=open"), {p["id"]: p for p in pieces()}
    when = lambda s: datetime.datetime.fromisoformat(s.replace("Z", "+00:00"))
    for k, i in issues(gh).items():
        if k not in ps: continue
        comments = sorted(gh.all(f"issues/{i['number']}/comments"), key=lambda c: c["id"])
        who, upto = holder(comments)
        if who and not pull(gh, i["number"], who, open_):
            last = max([when(who[2])] + [when(c["created_at"]) for c in comments if c["user"]["login"].lower() == who[0].lower()])
            if now - last > datetime.timedelta(days=QUIET):
                gh.ask("POST", f"issues/{i['number']}/comments", {"body": f"Nothing for {QUIET} days, so it's free again, @{who[0]}. If you're still on it, claim it once more. Work that you've done can go in a draft pull request, so that nobody has to do it twice.\n{mark(None, upto)}"})
                print("quiet:", k, who); who = None
        set_state(gh, i, ps[k], who, open_)

if __name__ == "__main__":
    how, args = (sys.argv[1:2] or ["list"])[0], sys.argv[2:]
    if how == "check":
        bad = wrong()
        for b in bad: print("WRONG", b)
        print(f"{len(pieces())} pieces." + ("" if bad else " Everything fits.")); sys.exit(bool(bad))
    elif how == "show":
        p = next((p for p in pieces() if p["id"] in args), None)
        if p is None: sys.exit("There's no such piece. `list` has them all.")
        print(f"# {p['name']}\n\n{whole(p)}")
    elif how == "list":
        try: there = issues(GitHub())
        except (OSError, ValueError, KeyError, TypeError): there = {}; print("GitHub doesn't answer here, so this can't say who has what. Look at the issues with the label `piece`.\n")
        for p in pieces():
            i = there.get(p["id"])
            state = next((l for l in STATES if l in labels(i)), "?") if i else "later" if p["later"] else "waits" if p["waits"] else "on hold" if p["held"] else "can start"
            print(f"{state:10} {p['id']:18} {'#' + str(i['number']) if i else '':6} {p['size']:7} {'*' if p['first'] else ' '} {p['name']}")
        print("\n* is a good one to start with.")
    elif how == "issues": make(GitHub())
    elif how == "answer": answer(GitHub(), int(os.environ["ISSUE"]))
    elif how == "quiet": quiet(GitHub())
    else: sys.exit(__doc__)
