"""Starts the checks that run once a day, if it's time for them: of the demo (demo.yml), of the Lean that README.md and the chapters show (snippets.yml), and of ordinary programs (corpus.yml).

    python3 -I .github/due.py          starts them
    python3 -I .github/due.py try      only says which ones it would start

daily.yml calls this many times a day. A check starts when the last one on main is 20 hours old and something has changed since, or when the last one failed. So it's about one a day, and none when there's
nothing to find out. A day that's skipped gets no run at all: it would count as one that passed, and hide one that failed.
"""
import datetime, json, os, subprocess, sys, urllib.request
env = os.environ
LEAN = ["*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
CHECKS = {"demo.yml": LEAN + ["site/film.txt.gz", "site/life.json"],   # what each one looks at
          "snippets.yml": LEAN + ["README.md", "Snippets"],
          "corpus.yml": LEAN + ["Corpus", "scripts/corpus/corpus.py", "scripts/corpus/corpus.c"]}

def api(path, send=None):
    ask = urllib.request.Request(f"{env['GITHUB_API_URL']}/repos/{env['GITHUB_REPOSITORY']}/actions/workflows/{path}", data=send and json.dumps(send).encode(),
                                 headers={"Authorization": f"Bearer {env['GH_TOKEN']}", "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(ask, timeout=30) as answer: return json.loads(answer.read() or "null")

def why_not(check, looks_at):
    """The reason not to start this check now, if there is one."""
    runs = [r for r in api(f"{check}/runs?branch=main&per_page=100")["workflow_runs"] if r["event"] != "pull_request" and r["conclusion"] not in ("cancelled", "skipped")]
    if not runs: return None
    last = max(runs, key=lambda r: r["created_at"])
    if last["status"] != "completed": return "it's running"
    age = datetime.datetime.now(datetime.timezone.utc) - datetime.datetime.fromisoformat(last["created_at"].replace("Z", "+00:00"))
    if age < datetime.timedelta(hours=20): return f"the last one is from {last['created_at']}"
    if last["conclusion"] == "success" and subprocess.run(["git", "diff", "--quiet", last["head_sha"], "HEAD", "--", *looks_at], capture_output=True).returncode == 0:
        return "nothing has changed since it passed"

for check, looks_at in CHECKS.items():
    reason = why_not(check, looks_at)
    if reason is None and sys.argv[1:] != ["try"]: api(f"{check}/dispatches", {"ref": "main"})
    print(f"{check}:", f"not now, because {reason}" if reason else "starts")
