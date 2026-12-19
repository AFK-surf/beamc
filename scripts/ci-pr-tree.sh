#!/usr/bin/env bash
# A landing can fast-forward main during checkout, including past this PR in a batch.
# Keep full history for the path filters and benchmark base lookup. Only MachEv is shallow.
set -euo pipefail
head_sha="$GITHUB_PR_HEAD_SHA"
if ! git cat-file -e "${head_sha}^{commit}" 2>/dev/null; then
  timeout 10 git fetch --no-tags --depth=1 --filter=blob:none origin "$head_sha" || exit 0
fi
if [[ "${PR_OPEN:-}" == true ]]; then
  depth=()
  shallow=$(git rev-parse --is-shallow-repository) || exit 0
  if [[ "$shallow" == true ]]; then depth=(--depth=32); fi
  if timeout 10 git fetch --no-tags "${depth[@]}" origin refs/heads/main &&
     git merge-base --is-ancestor "$head_sha" FETCH_HEAD; then
    echo "PR head $head_sha is already on main; skipping duplicate pull_request run"
    echo "skip=true" >> "$GITHUB_OUTPUT"
    exit 0
  fi
fi

# Only a checkout that will proceed to the existing gates can earn the reuse marker.
tree=$(git rev-parse HEAD^{tree})
head_tree=$(git rev-parse "${head_sha}^{tree}")
if [[ "$tree" == "$head_tree" ]]; then
  echo "matches=true" >> "$GITHUB_OUTPUT"
fi
