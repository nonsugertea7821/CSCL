#!/bin/bash
# Pre-push on newly cloned CSCL working trees. Fail closed on API errors.
set -eu
while read -r local_ref local_sha remote_ref remote_sha; do
    case "$remote_ref" in
        refs/heads/main) echo "Use a PR for main." >&2; exit 1 ;;
        refs/heads/*) branch=${remote_ref#refs/heads/} ;;
        *) continue ;;
    esac
    state=$(gh api -X GET repos/nonsugertea7821/CSCL/pulls -f state=all \
        -f "head=nonsugertea7821:$branch" -f sort=created -f direction=desc \
        -f per_page=1 --jq '.[0].state // "new"')
    case "$state" in
        open|new) ;;
        *) echo "Closed PR: create a branch from origin/main and cherry-pick your commits." >&2; exit 1 ;;
    esac
done
