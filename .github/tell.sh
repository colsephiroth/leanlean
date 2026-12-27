#!/bin/bash
# After a check of main: opens an issue if it didn't pass, and closes it again once it passes. check.yml and arm.yml each have an issue of their own, so one that passes never closes the other's.
# PASSED is true or not, JOBS are the names of the jobs that count, RUN is where to read more, and TITLE is what the issue is called.
set -e
open=$(gh api "repos/$GH_REPO/issues?state=open&creator=github-actions%5Bbot%5D&per_page=100" --jq '.[] | select(.title == env.TITLE) | .number')
if [ "$PASSED" = true ]; then
  for n in $open; do
    gh api "repos/$GH_REPO/issues/$n/comments" -f body="Main passes again, as of $GITHUB_SHA: $RUN" --silent
    gh api -X PATCH "repos/$GH_REPO/issues/$n" -f state=closed --silent
  done
  exit
fi
failed=$(gh api "repos/$GH_REPO/actions/runs/$GITHUB_RUN_ID/jobs?per_page=100" --jq '[.jobs[] | select(.name | IN(env.JOBS | split(", ")[])) | select(.status == "completed" and .conclusion != "success") | "`\(.name)`"] | join(", ")') || failed=
body="${failed:-The check} didn't pass on main, as of $GITHUB_SHA. $RUN says why.

Until this is fixed, the newest main may have something in it that doesn't hold. leanlean.fillinger.xyz shows only proofs from the last version that passed. This closes by itself once main passes again."
# If it's open already, it says what the newest check found.
if [ -n "$open" ]; then
  for n in $open; do gh api -X PATCH "repos/$GH_REPO/issues/$n" -f body="$body" --silent; done
else
  gh api "repos/$GH_REPO/issues" -f title="$TITLE" -f body="$body" --silent
fi
