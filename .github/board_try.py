"""Plays through what can happen on the board, with a stand-in for GitHub: two claims at the same moment, a stranger who writes our answers, a claim that goes quiet, a piece that gets built. rules.yml runs this.

    python3 -I .github/board_try.py
"""
import datetime, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import board
board.REPO = "an-organization/board"   # so its name is nobody's
T0 = datetime.datetime(2027, 1, 1, tzinfo=datetime.timezone.utc)
at = lambda d: (T0 + datetime.timedelta(days=d)).strftime("%Y-%m-%dT%H:%M:%SZ")
PIECES = [dict(id=i, name=n, what="w", found="", code=None, math=None, size="small", first=i == "a", stop="s", waits=w, held=h, later=l, part=None) for i, n, w, h, l in (("a", "A", [], False, False), ("b", "B", [], False, False), ("c", "C", ["A"], False, False), ("d", "D", [], True, False), ("e", "E", [], False, False), ("f", "F", [], False, True), ("g", "G", ["F"], False, True))]
board.pieces = lambda: PIECES
board.text = lambda p: "## Where to start\n\n## Done when"

class Fake:
    """Enough of GitHub for this: issues, comments, labels, names and pull requests."""
    def __init__(s): s.i, s.c, s.l, s.p, s.day, s.n, s.g = {}, {}, [], [], 0, 0, {}
    def user(s, u): return {"login": u, "id": board.OWNER_ID if u == "own" else sum(map(ord, u)), "type": "Bot" if u == board.BOT else "User"}
    def say(s, n, u, body, how="NONE"):
        s.n += 1; s.c[n].append(dict(id=s.n, user=s.user(u), body=body, created_at=at(s.day), author_association=how))
    def all(s, path): return s.ask("GET", path)
    def ask(s, how, path, send=None):
        w = path.split("?")[0].split("/")
        if w[0] == "pulls": return list(s.p)
        if w[0] == "commits":   # the newest commit for a file, and then that commit with its files
            return s.g[w[1]] if len(w) == 2 else [c for c in s.g.values() if path.split("path=")[1].split("&")[0] in [n for f in c["files"] for n in (f["filename"], f.get("previous_filename"))]]
        if w == ["labels"]:
            if how == "POST":
                if send["name"].lower() in [l["name"].lower() for l in s.l]: sys.exit(f"WRONG GitHub says no to a second label {send['name']}")
                s.l.append(send)
            return s.l
        if w[0] == "labels":
            next(l for l in s.l if l["name"].replace(" ", "%20") == w[1])["name"] = send["new_name"]; return
        if w == ["issues"]:
            if how == "GET": return [x for x in reversed(s.i.values()) if "state=all" in path or x["state"] == "open"]
            n = len(s.i) + 1; s.c[n] = []
            s.i[n] = dict(number=n, title=send["title"], body=send["body"], state="open", labels=[{"name": l} for l in send["labels"]], assignees=[], user=s.user(send.get("user", board.BOT)))
            return s.i[n]
        x = s.i[int(w[1])]
        if len(w) == 2:
            if how == "PATCH": x.update(send)
            return x
        if w[2] == "comments":
            if how == "POST": s.say(x["number"], board.BOT, send["body"])
            return list(s.c[x["number"]])
        if w[2] == "labels": x["labels"] = [{"name": l} for l in send["labels"]]
        if w[2] == "assignees":
            keep = [a for a in x["assignees"] if a["login"] not in send["assignees"]]
            x["assignees"] = keep + ([{"login": a} for a in send["assignees"]] if how == "POST" else [])

def state(gh, n): return " ".join(sorted(board.labels(gh.i[n]) - {"piece", "good first issue"})), [a["login"] for a in gh.i[n]["assignees"]]
def same(got, want, what):
    if got != want: sys.exit(f"WRONG {what}: {got}, and it should be {want}")
gh = Fake(); gh.l = [{"name": "piece", "color": "ffffff", "description": None}, {"name": "On Hold", "color": "000000"}, {"name": "bug", "color": "d73a4a"}]   # two were made by hand, with other colors
board.make(gh)
same((sorted(l["name"] for l in gh.l), gh.l[0]["color"]), (sorted(["bug", *board.COLORS]), "ffffff"), "labels that were there already")
board.make(gh); same((len(gh.l), len(gh.i)), (len(board.COLORS) + 1, 7), "making them again makes nothing twice")
same([state(gh, n)[0] for n in range(1, 8)], ["free", "free", "waits", "on hold", "free", "later", "later"], "the first labels")
same("good first issue" in board.labels(gh.i[1]), True, "a good one to start with")
def answer(n): board.answer(gh, n)
# Two at the same moment, and only one run gets to look: the first comment wins, and both get an answer.
gh.say(1, "ann", "/claim trees"); gh.say(1, "bob", "/claim my-trees"); answer(1)
same(state(gh, 1), ("taken", ["ann"]), "two claims at once"); same("Not free: @ann" in gh.c[1][-1]["body"], True, "the answer to the second")
k = len(gh.c[1]); answer(1); same(len(gh.c[1]), k, "running again says nothing twice")
# Another task of the same person isn't the one that has it.
gh.say(1, "ann", "/claim other"); answer(1); same("Not free: @ann has it, on the branch `trees`" in gh.c[1][-1]["body"], True, "another task of the same person")
# A stranger can write what we write, and nobody believes it. Nor can they give back what isn't theirs.
gh.say(1, "eve", board.mark(("eve", "x", at(0)), 999)); gh.say(1, "eve", "/release"); answer(1); same(state(gh, 1), ("taken", ["ann"]), "a stranger's mark")
gh.say(1, "eve", "/claim `$(x)`"); answer(1); same("name your branch" in gh.c[1][-1]["body"], True, "a branch that's no name")
# What can't start.
gh.say(3, "bob", "/claim c"); answer(3); same(state(gh, 3), ("waits", []), "a piece that waits")
gh.say(4, "bob", "/claim d"); answer(4); same(state(gh, 4), ("on hold", []), "a piece on hold")
gh.say(4, "own", "/claim d", "MEMBER"); answer(4); same(state(gh, 4), ("taken", ["own"]), "the owner takes the one on hold")
gh.say(6, "bob", "/claim f"); answer(6); same((state(gh, 6), "for later" in gh.c[6][-1]["body"]), (("later", []), True), "a piece for later")
gh.say(7, "own", "/claim g", "MEMBER"); answer(7); same((state(gh, 7), "First comes: F" in gh.c[7][-1]["body"]), (("later", []), True), "a piece for later that waits for another one")
# It's the account that counts. Neither what GitHub calls somebody nor the owner's name makes anybody else the owner.
for u, how in ("bob", "OWNER"), ("bob", "MEMBER"), (board.OWNER, "OWNER"):
    gh.say(6, u, "/claim f", how); answer(6); same((state(gh, 6), f"@{board.OWNER} says when" in gh.c[6][-1]["body"]), (("later", []), True), f"{u} as {how}")
gh.say(6, "own", "/claim f"); answer(6); same(state(gh, 6), ("taken", ["own"]), "the owner says that it's time")
# An issue that somebody else opens is no piece, whatever it says.
gh.ask("POST", "issues", dict(title="x", body="<!-- piece: b -->", labels=["piece"], user="eve")); gh.say(8, "eve", "/claim b"); answer(8); same(gh.i[8]["assignees"], [], "a made-up piece")
# Two at most for one person.
gh.say(2, "ann", "/claim b"); answer(2); gh.say(5, "ann", "/claim e"); answer(5); same((state(gh, 2)[1], state(gh, 5)[1]), (["ann"], []), "a third piece")
# A word keeps it, a pull request keeps it, and nothing for three days frees it.
now = lambda d: T0 + datetime.timedelta(days=d)
gh.day = 2; gh.say(1, "ann", "still at it"); gh.p.append(dict(user=gh.user("ann"), body="Part of #2", title="B", draft=False, head={"ref": "b"}))
board.quiet(gh, now(4)); same((state(gh, 1), state(gh, 2)), (("taken", ["ann"]), ("in review", ["ann"])), "a word, and a pull request")
board.quiet(gh, now(5.1)); same((state(gh, 1), state(gh, 2)), (("free", []), ("in review", ["ann"])), "quiet for too long")
gh.day = 6; gh.say(1, "bob", "/claim mine"); answer(1); same(state(gh, 1), ("taken", ["bob"]), "free again for the next one")
gh.say(1, "bob", "/release"); answer(1); same(state(gh, 1), ("free", []), "given back")
gh.say(1, "bob", "/claim mine"); gh.say(1, "eve", "/release", "MEMBER"); answer(1); same((state(gh, 1), f"@bob has it, so only they can give it back, or @{board.OWNER}." in gh.c[1][-1]["body"]), (("taken", ["bob"]), True), "somebody else can't give it back")
gh.say(1, "own", "/release"); answer(1); same(state(gh, 1), ("free", []), "the owner gives it back")
# A piece gets built: its issue closes, and what waited for it can start.
PIECES.pop(0); PIECES[1]["waits"] = []; board.make(gh); same((gh.i[1]["state"], state(gh, 1)[0], state(gh, 3)[0]), ("closed", "", "free"), "a piece that's built")
same(gh.i[4]["state"] + state(gh, 4)[0], "openon hold", "quiet too, so it's on hold as before")
# Whoever claimed a built piece keeps it. One that nobody claimed gets the name of whoever built it, also of a friend whose work we finished, and one that only got another name gets none.
def built(k, says="", how="removed", **more): gh.g[k] = dict(sha=k, author=gh.user("own"), commit=dict(message="Build it\n\n" + says), files=[dict(filename=f"board/{k}.md", status=how) | more])
built("b"); built("c", "Co-authored-by: Bob B <12+bob@users.noreply.github.com>\nCo-Authored-By: Claude <noreply@anthropic.com>"); built("d"); built("e", how="renamed", filename="board/h.md", previous_filename="board/e.md")
PIECES[:] = [p for p in PIECES if p["id"] not in "bcde"]; board.make(gh)
same([(gh.i[n]["state"], state(gh, n)[1]) for n in (2, 3, 4, 5)], [("closed", ["ann"]), ("closed", ["own", "bob"]), ("closed", ["own"]), ("closed", [])], "who built what")
same("built by own and bob." in gh.c[3][-1]["body"] and "@" not in gh.c[3][-1]["body"], True, "the names in the comment")
print("All of it went as it should.")
