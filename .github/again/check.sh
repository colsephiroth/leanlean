#!/bin/bash
# Goes over every proof that another computer has built, and believes nothing else that comes from there. action.yml says why.
#
#     .github/again/check.sh [demo]
#
# It runs in a fresh copy of the repository, with what was built in .lake and a fresh Lean. It never calls Lake: that would build a file again if it looked out of date, and then the file could do
# something here. Checks.lean imports only Lean itself and ConLeche.lean, which imports only Lean too, and both only read what was built.
set -euo pipefail
strange=$(find .lake ! -type f ! -type d -print -quit)
if [ -n "$strange" ]; then echo "$strange is neither a file nor a folder, so it could lead out of here."; exit 1; fi
# What the build says about its own proofs doesn't count: the lists of the ones that were accepted, the con-leche that it used, and anything it made of the files that do the checking. Checks.lean gets con-leche anew.
rm -rf .lake/con-leche .lake/build/{accepted,accepted-tests}.txt .lake/build/lib/lean/{Checks,TestChecks,DemoChecks}{,.*}
# Without these, Lean finds only its own files. Checks.lean says itself where ours are.
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
own=$(mktemp -d)
# Checks.lean gets the ConLeche.lean of this copy, and not what the build made of it. That one gets checked like all the others.
lean -o "$own/ConLeche.olean" ConLeche.lean
# The library first, and then the rest. The second one goes by the list that the first one has just made, and there's no other.
for file in Checks TestChecks; do
  LEAN_PATH=$own lean -o "$own/$file.olean" $file.lean | tee "$own/said"
  if ! grep -q "con-leche went through all of them" "$own/said"; then echo "That wasn't every file."; exit 1; fi
done
# The demo's check uses the first one. Lean's own files come before ours here too.
if [ "${1:-}" = demo ]; then LEAN_PATH=$own:$(lean --print-prefix)/lib/lean:.lake/build/lib/lean lean DemoChecks.lean; fi
