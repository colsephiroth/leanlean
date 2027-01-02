"""Tries demo.py and due.py on a small repository of its own, with a stand-in for GitHub's answers. rules.yml runs this for a pull request that changes something in here, once it gets a label.

    python3 -I .github/try.py
"""
import datetime, http.server, json, os, subprocess, sys, tempfile, threading
here = os.path.dirname(os.path.abspath(__file__))
runs, started = {}, []   # what the stand-in answers, and what it was asked to start

class GitHub(http.server.BaseHTTPRequestHandler):
    def answer(self, code, what=None):
        self.send_response(code); self.end_headers()
        if what is not None: self.wfile.write(json.dumps(what).encode())
    def do_GET(self):
        file, _, asked = self.path.partition("/workflows/")[2].partition("/runs?")
        if runs.get(file) is None: return self.answer(500)
        ask = dict(a.split("=") for a in asked.split("&"))
        self.answer(200, {"workflow_runs": [r for r in runs[file] if ask.get("status") in (None, r["conclusion"]) and ask.get("event") in (None, r["event"])]})
    def do_POST(self):
        self.rfile.read(int(self.headers["Content-Length"]))
        started.append(self.path.partition("/workflows/")[2].partition("/")[0]); self.answer(204)
    def log_message(self, *a): pass

server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), GitHub)
threading.Thread(target=server.serve_forever, daemon=True).start()
repo = tempfile.mkdtemp()
env = {**os.environ, "GITHUB_API_URL": f"http://127.0.0.1:{server.server_port}", "GITHUB_REPOSITORY": "o/r", "GITHUB_REF_NAME": "main", "GH_TOKEN": "none", "GITHUB_OUTPUT": repo + "/.git/out",
       "GITHUB_WORKFLOW_REF": "o/r/.github/workflows/check.yml@refs/heads/main", "GIT_AUTHOR_NAME": "a", "GIT_AUTHOR_EMAIL": "a", "GIT_COMMITTER_NAME": "a", "GIT_COMMITTER_EMAIL": "a"}
def git(*a): return subprocess.run(["git", *a], cwd=repo, env=env, check=True, capture_output=True, text=True).stdout.strip()
def merge(file, text):
    os.makedirs(os.path.dirname(f"{repo}/{file}"), exist_ok=True)
    with open(f"{repo}/{file}", "w") as f: f.write(text)
    git("add", "-A"); git("commit", "-qm", file)
    return git("rev-parse", "HEAD")
def script(name, *a, **more):
    p = subprocess.run([sys.executable, "-I", f"{here}/{name}", *a], cwd=repo, env={**env, **more}, capture_output=True, text=True)
    if p.returncode: sys.exit(p.stdout + p.stderr)
def demo(event="push"):
    open(env["GITHUB_OUTPUT"], "w").close(); script("demo.py", GITHUB_EVENT_NAME=event)
    return open(env["GITHUB_OUTPUT"]).read().strip()
def run(commit, conclusion, hours=0, event="push"):
    at = datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(hours=hours)
    return dict(head_sha=commit, conclusion=conclusion, status="completed" if conclusion else "in_progress", event=event, created_at=at.strftime("%Y-%m-%dT%H:%M:%SZ"))
wrong = 0
def expect(what, got, want):
    global wrong
    wrong += got != want
    print("ok   " if got == want else "WRONG", what, "" if got == want else f"(it says {got!r}, not {want!r})")
yes, no = "changed=yes", "changed=no"

git("init", "-qb", "main")
merge("Demo/Life.lean", "good"); good = merge("LeanLean/A.lean", "1")
check = runs["check.yml"] = [run(good, "success")]
merge("LeanLean/A.lean", "2"); expect("a merge that leaves the demo alone skips it", demo(), no)
bad = merge("Demo/Life.lean", "bad"); expect("a merge that changes the demo runs it", demo(), yes)
check.insert(0, run(bad, "failure"))
merge("LeanLean/A.lean", "3"); expect("the merge after a failed demo runs it again", demo(), yes)
check.insert(0, run(git("rev-parse", "HEAD"), "failure"))
merge("LeanLean/A.lean", "4"); expect("and so does the one after that", demo(), yes)
merge("Demo/Life.lean", "good"); expect("taking the change back runs it too", demo(), yes)
check.insert(0, run(git("rev-parse", "HEAD"), "success"))
merge("LeanLean/A.lean", "5"); expect("once it has passed, the next merge skips it", demo(), no)
runs["check.yml"] = [run(bad, "failure")]; expect("if nothing has passed yet, it runs", demo(), yes)
runs["check.yml"] = None; expect("if GitHub doesn't answer, it runs", demo(), yes)
merge("LeanLean/A.lean", "6"); runs["check.yml"] = [run(git("rev-parse", "HEAD~1"), "success", event="workflow_dispatch")]
expect("a check of main that somebody started counts too", demo("workflow_dispatch"), no)
runs["check.yml"][0]["event"] = "pull_request"; expect("and the one of a pull request doesn't", demo("workflow_dispatch"), yes)
expect("a pull request that leaves the demo alone skips it", demo("pull_request"), no)
merge("Demo/film.txt.gz", "new"); expect("a pull request with a new recording runs it", demo("pull_request"), yes)

def due(what, daily, want, *a):
    started.clear(); runs["demo.yml"] = runs["snippets.yml"] = runs["corpus.yml"] = daily
    script("due.py", *a); expect(what, started, want)
every, now = ["demo.yml", "snippets.yml", "corpus.yml"], git("rev-parse", "HEAD")
due("checks that never ran start", [], every)
due("a pull request starts nothing", [], [], "try")
due("a day after they passed, all of them start if a proof has changed", [run(good, "success", 21)], every)
due("but not on the same day", [run(good, "success", 19)], [])
due("and not if nothing has changed", [run(now, "success", 30)], [])
due("a check that failed starts again the day after, also if nothing has changed", [run(now, "failure", 21), run(now, "success", 50)], every)
due("one that runs right now doesn't start twice", [run(good, None, 21)], [])
due("a run of a pull request and one that was called off don't count", [run(now, "success", 1, "pull_request"), run(now, "cancelled", 1), run(good, "success", 21)], every)
merge("README.md", "new")
due("new text is only for the snippets", [run(now, "success", 21)], ["snippets.yml"])
now = git("rev-parse", "HEAD")
merge("Corpus/count.jsonl", "new")
due("a new count is only for the ordinary programs", [run(now, "success", 21)], ["corpus.yml"])
sys.exit(f"{wrong} went wrong" if wrong else 0)
