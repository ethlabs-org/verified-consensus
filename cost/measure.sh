#!/usr/bin/env bash
# measure.sh before|after [change...]: how many library proofs break when one ePBS rule changes.
# Builds the clean base once, then for each change a census (census.py: build, replace each failing proof by sorry,
# build again until clean) on a copy of the base build. The shared cache serves only the base build.
# Copy rule: only files without any write permission stay hard-linked; every other file is a private copy, so no variant can
# write into the base or the cache. Checksums of the base build and a listing of the package tree are compared after each census.
# Exit: 0 every census complete; 3 HOLD (disk, cold Mathlib); 4 a census failed or is incomplete; 10-19 staging or safety check failed.
set -uo pipefail
I=$(cd "$(dirname "$0")" && pwd); W=$(git -C "$I" rev-parse --show-toplevel); DRV=$I/census.py
PK=${PK:?set PK to an unpacked .lake/packages directory of this toolchain}; : ${RUN_DIR:?} ${JOB_SCRATCH:?}
TREE=${PK%/.lake/packages}
# Write isolation: the whole script runs with the tree that holds the linked packages mounted read-only (bwrap).
if [[ -z ${ISOLATED:-} && $1 != selftest ]]; then exec bwrap --dev-bind / / --ro-bind $TREE $TREE --die-with-parent --setenv ISOLATED 1 "$0" "$@"; fi
WHEN=$1; shift; CH=${*:-payload own tie vote}; O=$RUN_DIR/out; mkdir -p $O; unset CI; export LEAN_NUM_THREADS=8
say(){ echo "$(date -u +%T) $*" | tee -a $O/status.txt; }
die(){ local c=$1; shift; say "STOP($c): $*"; exit $c; }
free(){ echo $(( $(df -B1 --output=avail "$JOB_SCRATCH" | tail -1 | tr -dc 0-9) / 1048576 )); }  # MiB, rounded down
watch(){ # watch LOGDIR CMD...: stop the command below 285 GiB free or on a cold Mathlib
  local d=$1; shift; "$@" & local p=$!
  while kill -0 $p 2>/dev/null; do
    if (( $(free) < 285*1024 )); then say "HOLD: less than 285 GiB free"; touch $O/HOLD
    elif grep -qsE '(Building|Built) Mathlib\.' $d/*.log; then say "HOLD: Mathlib cold"; touch $O/HOLD; fi
    [[ -e $O/HOLD ]] && { kill -TERM $p; break; }; sleep 5; done
  wait $p; }
stage(){ # stage SRC DST: copy a build directory; read-only files as hard links, all others as private copies
  mkdir -p $2 && (cd $1 && find . -type d -print0) | (cd $2 && xargs -0 mkdir -p) &&
  (cd $1 && find . -type f ! -perm /222 -print0 | xargs -0 -r cp -l --parents -t $2) &&
  (cd $1 && find . \( -type f -perm /222 -o -type l \) -print0 | xargs -0 -r cp -a --parents -t $2) || return 1
  [[ $(cd $1 && find . ! -type d | wc -l) == $(cd $2 && find . ! -type d | wc -l) ]] || return 1
  [[ -z $(find $2 -type f -perm /222 -links +1 -print -quit) ]]; }
sums(){ (cd $1 && find . -type f -print0 | sort -z | xargs -0 -P 4 -n 200 sha256sum | sort -k2 | sha256sum); }
pkgs(){ find -H $PK -type f -printf '%P %s %T@ %m\n' 2>/dev/null | sort | sha256sum; }
if [[ $WHEN != selftest ]]; then
  if touch $PK/.probe 2>/dev/null || touch $PK/mathlib/.probe 2>/dev/null; then die 18 "the package tree is writable"; fi
  touch $JOB_SCRATCH/.probe || die 14 "scratch not writable"; say "package tree is read-only: confirmed"
fi
if [[ $WHEN == isotest ]]; then say "$(findmnt -no OPTIONS -T $PK | cut -d, -f1)"; exit 0; fi
if [[ $WHEN == selftest ]]; then return 0 2>/dev/null || exit 0; fi
(( $(free) >= (291 + ${GROWTH_GIB:-0})*1024 )) || die 13 "only $(free) MiB free before start, 291 GiB + ${GROWTH_GIB:-0} GiB for other work needed"
B=$(awk -v w=$WHEN '$1==w{print $3;exit}' $I/commits.txt); [[ $B ]] || die 12 "no base for $WHEN"
S=$JOB_SCRATCH/base; mkdir -p $S/.lake $O/base || die 14 "no scratch"
git -C $W archive $B | tar x -C $S && ln -s $PK $S/.lake/packages && cd $S || die 14 "staging the base failed"
P0=$(pkgs); say "base $WHEN $B, free $(free) MiB"
base(){ LAKE_RESTORE_ARTIFACTS=true lake build --wfail ConsensusLean > $O/base/build.log 2>&1; }
watch $O/base base; r=$?; [[ -e $O/HOLD ]] && exit 3; (( r )) && die 10 "base build failed: $(tail -1 $O/base/build.log)"
LAKE_ARTIFACT_CACHE=false lake build --no-build ConsensusLean > $O/base/nobuild.log 2>&1 || die 11 "base not reusable without the cache"
S0=$(sums $S/.lake/build); [[ $(pkgs) == "$P0" ]] || die 15 "the base build changed the package tree"
say "base clean; $(grep -c '\] Built ' $O/base/build.log) modules built; free $(free) MiB"
bad=0
for k in $CH; do c=$(awk -v w=$WHEN -v k=$k '$1==w&&$2==k{print $4}' $I/commits.txt); D=$O/$k; T=$JOB_SCRATCH/$k
  [[ $c && $(git -C $W rev-parse $c^) == $B ]] || die 12 "$k: change missing or wrong parent"
  mkdir -p $D/src $T/.lake && git -C $W archive $c | tar x -C $T && git -C $W archive $c ConsensusLean | tar x -C $D/src &&
    stage $S/.lake/build $T/.lake/build && ln -s $PK $T/.lake/packages && cd $T || die 14 "$k: staging failed"
  say "$k: census of $c"
  LAKE_ARTIFACT_CACHE=false watch $D python3 -u $DRV $D ConsensusLean 25 1500 > $D/run.log 2>&1; r=$?
  [[ -e $O/HOLD ]] && { say "$k: INCOMPLETE (hold)"; exit 3; }
  [[ $(sums $S/.lake/build) == "$S0" ]] || die 16 "$k: the base build changed"
  [[ $(pkgs) == "$P0" ]] || die 17 "$k: the package tree changed"
  diff -ru $D/src/ConsensusLean $T/ConsensusLean > $D/sorried.diff
  if (( r == 0 )) && grep -q 'final build exit 0' $D/summary.txt && ! grep -q 'NOT CLEAN' $D/summary.txt; then st=COMPLETE; else st=INCOMPLETE; bad=1; fi
  say "$k: $st, driver exit $r; $(grep '^total' $D/summary.txt 2>/dev/null); stuck $(grep -c '^STUCK' $D/summary.txt 2>/dev/null); proof lines replaced $(grep -c '^-[^-]' $D/sorried.diff); free $(free) MiB"
done
(( bad )) && { say "finished with INCOMPLETE censuses"; exit 4; }; say "finished, every census complete"
