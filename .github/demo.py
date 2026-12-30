"""Does the demo, Game of Life, have to be checked and run this time? check.yml leaves it out if not.

    python3 -I .github/demo.py

It has to when one of its own files changed. On main, that means in any merge since the last version whose check passed, all of it: the proofs, and the run on the chip. So once the demo has failed on main,
every check does it again until it passes, also when a later merge has nothing to do with it, or takes the change back. What main has put into GitHub's cache doesn't count for this,
because it gets there as soon as the proofs hold, and the program on the chip can fail after that.
"""
import json, os, subprocess, urllib.request
FILES = ["Demo", "DemoChecks.lean", "site/film.txt.gz", "site/life.json"]
env = os.environ
def git(*a): return subprocess.run(["git", *a], check=True, capture_output=True, text=True).stdout.split()

def passed():
    """The versions of this branch whose check passed. GitHub calls a check passed only when none of its jobs failed."""
    file = env["GITHUB_WORKFLOW_REF"].split("@")[0].rsplit("/", 1)[1]
    ask = urllib.request.Request(f"{env['GITHUB_API_URL']}/repos/{env['GITHUB_REPOSITORY']}/actions/workflows/{file}/runs?branch={env['GITHUB_REF_NAME']}&status=success&per_page=100",
                                 headers={"Authorization": f"Bearer {env['GH_TOKEN']}", "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(ask, timeout=30) as answer: return {r["head_sha"] for r in json.load(answer)["workflow_runs"] if r["conclusion"] == "success" and r["event"] != "pull_request"}

if env["GITHUB_EVENT_NAME"] != "pull_request":
    try:
        good = passed()
        last = next((c for c in git("rev-list", "HEAD")[1:] if c in good), None)
    except Exception as e:   # when in doubt, the demo runs
        print("GitHub didn't say what passed:", e)
        last = None
    # Every merge in between counts, and not just what's different in the end. A change that failed and got taken back leaves no difference.
    touched = git("rev-list", "--full-history", f"{last}..HEAD", "--", *FILES) if last else ["everything"]
else:
    last = "main without the pull request"
    touched = git("diff", "--name-only", "HEAD^1", "HEAD", "--", *FILES)
print("Compared with:", last or "nothing")
print("The demo runs, because of:" if touched else "The demo doesn't have to run.", *touched)
with open(env["GITHUB_OUTPUT"], "a") as out: print("changed=" + ("yes" if touched else "no"), file=out)
