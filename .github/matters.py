"""Can a pull request make a difference to a proof or to the compiled code? check.yml and arm.yml skip everything else if not.

    git diff --name-only --no-renames -z HEAD^1 HEAD | python3 -I .github/matters.py

With --no-renames, a file that moves counts at both places. Below is a short list of what's safe to skip for, and anything that isn't on it gets everything.
"""
import os, sys
changed = [f for f in sys.stdin.buffer.read().split(b"\0") if f]
def safe(f):
    if f.startswith(b"board/") or f in (b"CONTRIBUTING.md", b".github/pull_request_template.md", b".github/board.py", b".github/board_try.py", b".github/workflows/board.yml"): return True   # the pieces to build, and who has them
    if f.startswith(b"explorer/") or f in (b"explorer.json", b"explained.txt"): return True   # a package of its own. Checks.lean leaves it out, and it has no proofs
    if f.lower().endswith(b".lean"): return False   # the build wants to know every Lean file, wherever it is
    if f in (b"site/film.txt.gz", b"site/life.json"): return False   # these come from the demo, and are compared with it
    return f.startswith((b"site/", b"log/", b".memory-graph/", b"Snippets/", b"Corpus/")) or f in (b"LICENSE", b"README.md", b"TRUST.md", b"scripts/README.md", b".github/workflows/site.yml", b".github/workflows/snippets.yml", b".github/workflows/corpus.yml", b"scripts/corpus/corpus.py", b"scripts/corpus/corpus.c")
other = [f for f in changed if not safe(f)]
skip = bool(changed) and not other
print(f"{len(changed)} files changed.", "None of them matters here, so the rest is skipped." if skip else f"Everything runs, because of {other[:10]}.")
with open(os.environ["GITHUB_OUTPUT"], "a") as out: print("skip=" + ("yes" if skip else "no"), file=out)
