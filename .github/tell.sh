#!/bin/bash
# After a check of main: opens an issue if it didn't pass, and closes it again once it passes. check.yml, arm.yml, demo.yml, snippets.yml and corpus.yml each have an issue of their own, so one that passes never closes another's.
# PASSED is true or not, JOBS are the names of the jobs that count, RUN is where to read more, and TITLE is what the issue is called. MEANS can say what it means, if it isn't about the proofs.
set -e
# Two checks of main can run at the same time, and the older one can end last. What it found doesn't count any more then, whether it's good or bad. If GitHub doesn't answer this, it counts.
newer=$(gh api "repos/$GH_REPO/compare/$GITHUB_SHA...main?per_page=100" --jq '.commits[].sha') || newer=
workflow=$(gh api "repos/$GH_REPO/actions/runs/$GITHUB_RUN_ID" --jq .workflow_id) || newer=
if [ -n "$newer" ]; then
  runs=$(gh api "repos/$GH_REPO/actions/workflows/$workflow/runs?branch=main&per_page=100" --jq '.workflow_runs[] | select(.event != "pull_request") | "\(.id) \(.head_sha) \(.status) \(.conclusion)"') || runs=
  while read -r id commit status conclusion; do
    if ! grep -qx "$commit" <<< "$newer"; then continue; fi
    # In a run that's still going, the job that runs this script may have begun, and then everything it tells about is done.
    if [ "$status" != completed ] && gh api "repos/$GH_REPO/actions/runs/$id/jobs?per_page=100" --jq '.jobs[] | select(.name | startswith("say if")) | .status' | grep -qx "in_progress\|completed"; then conclusion=known; fi
    if [[ "$conclusion" =~ ^(success|failure|timed_out|known)$ ]]; then echo "A newer version of main has its answer already, so this one doesn't count: run $id"; exit; fi
  done <<< "$runs"
fi
open=$(gh api "repos/$GH_REPO/issues?state=open&creator=github-actions%5Bbot%5D&per_page=100" --jq '.[] | select(.title == env.TITLE) | .number')
if [ "$PASSED" = true ]; then
  for n in $open; do
    gh api "repos/$GH_REPO/issues/$n/comments" -f body="This passes again on main, as of $GITHUB_SHA: $RUN" --silent
    gh api -X PATCH "repos/$GH_REPO/issues/$n" -f state=closed --silent
  done
  exit
fi
failed=$(gh api "repos/$GH_REPO/actions/runs/$GITHUB_RUN_ID/jobs?per_page=100" --jq '[.jobs[] | select(.name | IN(env.JOBS | split(", ")[])) | select(.status == "completed" and .conclusion != "success") | "`\(.name)`"] | join(", ")') || failed=
means=$MEANS
if [ -z "$means" ]; then means="Until this is fixed, the newest main may have something in it that doesn't hold. leanlean.fillinger.xyz shows only proofs from the last version that passed."; fi
body="${failed:-The check} didn't pass on main, as of $GITHUB_SHA. $RUN says why.

$means This closes by itself once it passes again."
# If it's open already, it says what the newest check found.
if [ -n "$open" ]; then
  for n in $open; do gh api -X PATCH "repos/$GH_REPO/issues/$n" -f body="$body" --silent; done
else
  gh api "repos/$GH_REPO/issues" -f title="$TITLE" -f body="$body" --silent
fi
