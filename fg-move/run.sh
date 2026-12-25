#!/usr/bin/env bash
# run.sh <worktree> <data directory> <prepare|move|compare|all>
# Moves the finality-gadget proofs into ProtocolBlocks/Lemmas/FG on whatever commit the worktree has checked out.
# The worktree must be clean. See README.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; W="$(cd "$1" && pwd)"; mkdir -p "$2"; D="$(cd "$2" && pwd)"; step="$3"
export PYTHONDONTWRITEBYTECODE=1 LAKE_RESTORE_ARTIFACTS=true
cd "$W"
libs=(ConsensusLean ConsensusLeanTest Solution)
prepare() {  # on the base: build, list which declaration uses which, dump every constant
  [[ -z "$(git status --porcelain)" ]] || { echo "the worktree is not clean"; exit 1; }
  lake build --wfail "${libs[@]}" const-dump
  lake env lean --run "$here/uses.lean" all "$D/edges.tsv"
  lake env lean --run "$here/uses.lean" types "$D/tedges.tsv"
  python3 "$here/names.py" - "$D/edges.tsv" "$D/map.tsv"
  lake exe const-dump --map "$D/map.tsv" "$D/base.raw" "${libs[@]}"
  python3 "$here/norm.py" "$D/base.raw" "$D/base.norm" && awk '!s[$0]++' "$D/base.norm" >"$D/base.tsv"
}
move() {  # rewrite the files; needs edges.tsv and tedges.tsv of this base
  python3 "$here/move.py" "$W" run "$D" | tee "$D/move.log"
  scripts/mk-roots.sh >/dev/null
  python3 -I scripts/check-boundaries.py
}
compare() {  # build the moved tree and compare every constant with the base
  lake build --wfail --iofail "${libs[@]}" const-dump
  lake exe const-dump "$D/new.raw" "${libs[@]}"
  python3 "$here/norm.py" "$D/new.raw" "$D/new.norm" && awk '!s[$0]++' "$D/new.norm" >"$D/new.tsv"
  python3 -I scripts/const-diff.py "$D/base.tsv" "$D/new.tsv" | tee "$D/diff.log"
}
case "$step" in all) prepare; move; compare ;; prepare|move|compare) "$step" ;; *) echo "unknown step $step"; exit 1 ;; esac
