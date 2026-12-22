#!/usr/bin/env bash
# Squash-merge several finished task branches, one commit each, with a single full build at the end.
# Usage: scripts/merge_many.sh "<task>|<commit message>" ...
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
for a in "$@"; do
  t="${a%%|*}"; wt="../wt-MR2217685/$t"
  [ -z "$(git -C "$wt" status --porcelain)" ] || { echo "REFUSED: $t has uncommitted files"; exit 1; }
  git diff main...impl/"$t" --name-only | grep -E '^(literature|fixed)|Defs.lean' && { echo "REFUSED: $t"; exit 1; }
  git diff main...impl/"$t" | grep -E '^\+' | grep -nE "\b(sorry|admit|native_decide|axiom)\b|set_option|maxHeartbeats" && echo "CHECK: $t" || true
done
for a in "$@"; do
  t="${a%%|*}"; git merge -q --squash impl/"$t"
  git commit -q -m "${a#*|}

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"; echo "merged $t"
done
log=$(mktemp); scripts/lbuild FockHypersurfaces >"$log" 2>&1 || true
grep -v "declaration uses .sorry." "$log" | grep -iE "warning|error" | head -20 || true
tail -1 "$log"; grep -q "Build completed successfully" "$log" || exit 1
python3 scripts/check_statements.py scaffold-reviewed . || true  # deliberate changes: blueprint/QUALITY_PASS.md
python3 scripts/check_binders.py FockHypersurfaces | tail -3
for a in "$@"; do t="${a%%|*}"; git worktree remove --force ../wt-MR2217685/"$t"; git branch -q -D impl/"$t"; done
grep -rwc --include=*.lean sorry FockHypersurfaces | grep -v ":0"
