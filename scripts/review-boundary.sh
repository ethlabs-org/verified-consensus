#!/usr/bin/env bash
# Review boundary (a step of ci.yml's `check` job and of push-main.sh): a record of trusted-surface changes, not an
# approval gate. Run in the repository, on the commit to check (HEAD):
#   scripts/review-boundary.sh [--require-base] [<base>]   check HEAD; <base> is the commit the change starts from
#                                         (a PR's base, the commit a push to main replaced), if any
#   scripts/review-boundary.sh --self-test   the verdicts on throwaway repositories (fixtures below)
# The trusted paths are `[checks] trusted_paths` of scripts/boundaries.toml at HEAD and at <base> (united, so a change
# cannot drop a path from the record by editing the list); literal paths only.
#   - <base> not usable (absent, all-zero, not a commit, or not an ancestor of HEAD): nothing to compare. It prints
#     `SKIP review-boundary: no base (<why>)` and passes (a workflow_dispatch run has no base), unless
#     --require-base is given (push-main.sh, which checks origin/main..HEAD): then it fails.
#   - The change <base>..HEAD touches no trusted path: pass.
#   - Otherwise it prints the trusted files changed, and every commit of <base>..HEAD that touches a trusted path
#     must carry a trailer line `Trusted-surface: <what changes and why>` (fail if one does not), so that
#     `git log --grep='^Trusted-surface:'` lists every such change. A non-merge commit touches a path if its diff
#     against its parent does. A merge commit touches it only by a merge-only edit: content that is in none of its
#     parents (a conflict resolved to new text, or an edit made in the merge; `git diff-tree --cc`). What a merge takes
#     from a parent was checked on the commits that made it, so a clean merge needs no line; a merge-only edit needs
#     the lines on the merge commit itself, whatever its parents carry.
#   - The statement and spec files are those under `[checks] readback_paths` (a subset of trusted_paths: the files
#     that define what is proved), again at HEAD and at <base>, united. Every commit of <base>..HEAD that changes one
#     (by the same rule) must also carry a line that is exactly `Fidelity read-back: PASS`, or that continues it with
#     a space or `(` and an explanation (`Fidelity read-back: PASS (each claim checked ...)`); `PASSED`, `PASSING`,
#     `PASS:` do not count (fail if there is none). A trusted change outside them (toolchain, manifest,
#     comparator.json, the review pins, Init, Core, ToMathlib) needs only the label.
# With GITHUB_STEP_SUMMARY set (GitHub Actions), it also appends the per-commit record to the run's summary: for each
# commit of <base>..HEAD that touches a trusted path, the paths it touches, the protected-surface snapshots it changes
# (scripts/instance-spec-snapshot/<surface>.txt), its Trusted-surface line and whether it needs and carries the
# read-back line, then the verdict. So the `check` run of every push and pull request shows which trusted paths each
# commit changed.
# Exit 0 = pass, 1 = fail.
set -euo pipefail
export GIT_LITERAL_PATHSPECS=1
# A reader that stops early (`grep -q`, awk's `exit`) reads a here-string, never a pipe: a writer still writing would die
# of SIGPIPE, and with pipefail a match would count as a miss.

paths_at() {  # paths_at <rev> [<key>]: the [checks] list <key> (default trusted_paths) in <rev>'s boundaries.toml,
  # one per line (nothing if absent)
  git show "$1:scripts/boundaries.toml" 2>/dev/null | python3 -I -c 'import sys, tomllib
print("\n".join(tomllib.loads(sys.stdin.read()).get("checks", {}).get(sys.argv[1], [])))' "${2:-trusted_paths}" \
    2>/dev/null || true
}
readback_of() {  # readback_of <commit>: whether its message has the line `Fidelity read-back: PASS`, alone or
  # followed by a space or `(` and an explanation
  grep -qE '^Fidelity read-back: PASS([ (].*)?$' <<<"$(git log -1 --format=%B "$1")"
}
own_files() {  # own_files <commit> <path...>: the files under the paths that the commit changes itself: a non-merge
  # commit against its parent, a merge only where its content is in none of its parents (the dense combined diff)
  if [[ -n "$(git rev-list --no-walk --merges "$1")" ]]; then
    git diff-tree --cc -r --no-commit-id "$1" -- "${@:2}" | sed -n 's/^diff --cc //p'
  else
    git show --format= --name-only "$1" -- "${@:2}"
  fi
}
err() { echo "::error::$*"; }
summary() { [[ -z "${GITHUB_STEP_SUMMARY:-}" ]] || printf '%s\n' "$@" >>"$GITHUB_STEP_SUMMARY"; }
cell() { sed 's/|/\\|/g' <<<"$1"; }  # a Markdown table cell
label_of() {  # label_of <commit>: the text of its Trusted-surface line (the line the check requires), or nothing
  git log -1 --format=%B "$1" | grep -m1 -E '^Trusted-surface: *[^ ]' | sed -E 's/^Trusted-surface: *//' || true
}
label_text_of() {  # label_text_of <commit>: that line with its continuation lines (up to a blank line or the next
  # `Key: value` line, such as `Fidelity read-back: PASS`), joined by spaces: the text the summary shows
  awk '
    !on && /^Trusted-surface: *[^ ]/ {on = 1; sub(/^Trusted-surface: */, ""); t = $0; next}
    on && (/^[[:space:]]*$/ || /^[A-Z][A-Za-z -]*: /) {exit}
    on {sub(/^[[:space:]]+/, ""); t = t " " $0}
    END {print t}' <<<"$(git log -1 --format=%B "$1")"
}
record() {  # record <commit...>: the summary table, one row per commit touching a trusted path; its protected
  # surfaces are the snapshots scripts/instance-spec-snapshot/<surface>.txt it changes (check.sh step 4)
  local c paths label surfaces rb
  summary "| Commit | Subject | Trusted paths touched | Protected surfaces (snapshots changed) | Trusted-surface line | Read-back line |" \
    "| --- | --- | --- | --- | --- | --- |"
  for c in "$@"; do
    if ((${#statement[@]} == 0)) || [[ -z "$(own_files "$c" "${statement[@]}")" ]]; then
      rb="not needed"
    elif readback_of "$c"; then rb="PASS"
    else rb="**missing**"; fi
    paths="$(own_files "$c" "${protected[@]}" | sed 's/.*/`&`/' | paste -sd ' ' -)"
    surfaces="$(own_files "$c" scripts/instance-spec-snapshot |
      sed -n 's|^scripts/instance-spec-snapshot/\(.*\)\.txt$|\1|p' | paste -sd ' ' -)"
    label="$(label_text_of "$c")"
    summary "| \`$(git rev-parse --short "$c")\` | $(cell "$(git log -1 --format=%s "$c")") | $paths | ${surfaces:-none} | $(cell "${label:-(none)}") | $rb |"
  done
}

check() {  # check <require_base: 0|1> [<base>]
  local require="$1" base="${2:-}" nobase="" p c protected=() statement=() unlabeled=() touching=() unread=() files
  if [[ -z "$base" ]]; then nobase="absent"
  elif [[ "$base" =~ ^0+$ ]]; then nobase="all-zero"
  elif ! git cat-file -e "$base^{commit}" 2>/dev/null; then nobase="$base is not a commit"
  elif ! git merge-base --is-ancestor "$base" HEAD 2>/dev/null; then nobase="$base is not an ancestor of HEAD"
  fi
  local use_base=$((${#nobase} == 0))
  if [[ -z "$(paths_at HEAD)" ]]; then
    err "scripts/boundaries.toml at HEAD has no [checks] trusted_paths"; return 1
  fi
  mapfile -t protected < <({ paths_at HEAD; ((!use_base)) || paths_at "$base"; } | awk NF | LC_ALL=C sort -u)
  for p in "${protected[@]}"; do
    [[ "$p" =~ ^[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*$ && "/$p/" != */../* ]] ||
      { err "trusted_paths entry '$p' is not a plain relative path"; return 1; }
  done
  mapfile -t statement < <({ paths_at HEAD readback_paths; ((!use_base)) || paths_at "$base" readback_paths; } |
    awk NF | LC_ALL=C sort -u)
  local listed; listed="$(printf '%s\n' "${protected[@]}")"
  for p in "${statement[@]}"; do
    grep -qxF -- "$p" <<<"$listed" ||
      { err "readback_paths entry '$p' is not a trusted_paths entry"; return 1; }
  done
  echo "trusted paths: ${protected[*]}"
  echo "statement and spec paths (read-back required): ${statement[*]:-(none)}"
  summary "### Trusted surface (review boundary)" ""
  if ((!use_base)); then
    if ((require)); then
      err "review-boundary: no base ($nobase), and --require-base is given: nothing to compare (fail)"
      summary "**FAIL:** no base ($nobase) with --require-base."; return 1
    fi
    echo "SKIP review-boundary: no base ($nobase): nothing compared (pass)"
    summary "SKIP review-boundary: no base ($nobase): nothing compared (pass)."; return 0
  fi
  local range
  range="$(git rev-parse --short "$base")..$(git rev-parse --short HEAD)"
  # Every commit of the range that changes a trusted path itself (a merge: only by a merge-only edit; own_files).
  for c in $(git rev-list --reverse "$base..HEAD"); do
    [[ -z "$(own_files "$c" "${protected[@]}")" ]] || touching+=("$c")
  done
  if ((${#touching[@]} == 0)) && git diff --quiet "$base" HEAD -- "${protected[@]}"; then
    echo "the change $range touches no trusted path: pass"
    summary "The change \`$range\` touches no trusted path (pass)."; return 0
  fi
  echo "the change $range touches trusted paths (recorded, not gated):"
  git diff --stat "$base" HEAD -- "${protected[@]}"
  for c in "${touching[@]}"; do
    [[ -n "$(label_of "$c")" ]] || unlabeled+=("$c")
    if ((${#statement[@]})) && ! readback_of "$c" &&
       [[ -n "$(own_files "$c" "${statement[@]}")" ]]; then
      unread+=("$c")
    fi
  done
  summary "The change \`$range\` touches trusted paths in ${#touching[@]} commit(s):" ""
  record "${touching[@]}"
  summary ""
  merge_note() {  # merge_note <commit>: for a merge, why it counts (its own edit, not a parent's)
    [[ -z "$(git rev-list --no-walk --merges "$1")" ]] || echo " (a merge-only edit: content in none of its parents)"
  }
  for c in "${unlabeled[@]}"; do
    err "commit $(git log -1 --format='%h %s' "$c") touches the trusted surface without a 'Trusted-surface: <what and why>' line in its message$(merge_note "$c")"
  done
  for c in "${unread[@]}"; do
    files="$(own_files "$c" "${statement[@]}" | paste -sd ' ' -)"
    err "commit $(git log -1 --format='%h %s' "$c") changes statement or spec files ($files) without a 'Fidelity read-back: PASS' line in its message (AGENTS.md, \"Trusted surface\")$(merge_note "$c")"
  done
  ((${#unlabeled[@]} == 0)) || summary "**FAIL:** ${#unlabeled[@]} commit(s) without a Trusted-surface line."
  ((${#unread[@]} == 0)) || summary "**FAIL:** ${#unread[@]} commit(s) change statement or spec files without a Fidelity read-back: PASS line."
  ((${#unlabeled[@]} + ${#unread[@]} == 0)) || return 1
  echo "every commit touching it carries a Trusted-surface line, and every statement change a read-back line: pass"
  summary "Every commit touching it carries a Trusted-surface line, and every statement or spec change a read-back line (pass)."
}

# --- self-test: verdicts on throwaway repositories ------------------------------------------------
self_test() {
  local script tmp fails=0
  script="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")"
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' RETURN
  cd "$tmp"
  git init -q -b main . && git config user.email t@t && git config user.name t && git config commit.gpgsign false
  toml() { mkdir -p scripts; printf '[checks]\ntrusted_paths = [%s]\n' "$1" >scripts/boundaries.toml; }
  commit() { git add -A && git commit -q -m "$1" && git rev-parse HEAD; }
  expect() {  # expect <pass|fail> <label> <head> [<arguments>]: <arguments> is <base> or "--require-base [<base>]"
    local want="$1" label="$2" head="$3" base="${4:-}" rc=0 out
    git checkout -q --detach "$head"
    out="$(GITHUB_STEP_SUMMARY='' bash "$script" $base 2>&1)" || rc=$?
    if { [[ "$want" == pass ]] && ((rc == 0)); } || { [[ "$want" == fail ]] && ((rc == 1)); }; then
      echo "  ok ($want): $label"
    else
      echo "  WRONG (expected $want, exit $rc): $label"; sed 's/^/    /' <<<"$out"; fails=1
    fi
  }
  local L=$'\n\nTrusted-surface: test change'
  toml '"Spec", "Challenge.lean"'; mkdir -p Spec Proofs; echo a >Spec/A.lean; echo p >Proofs/P.lean; echo c >Challenge.lean
  local m0 other spec spec_l file_l two mixed drop drop_l glob nolist merged
  m0="$(commit main0)"
  echo p2 >Proofs/P.lean; other="$(commit 'proofs only')"
  expect pass "a change outside the trusted paths" "$other" "$m0"
  git checkout -q --detach "$m0"; echo a2 >Spec/A.lean; spec="$(commit 'Spec, unlabeled')"
  expect fail "an unlabeled Spec change" "$spec" "$m0"
  expect pass "an unlabeled Spec change, no base" "$spec"
  expect pass "an unlabeled Spec change, all-zero base (new branch push)" "$spec" "0000000000000000000000000000000000000000"
  git checkout -q --detach "$m0"; echo a3 >Spec/A.lean; spec_l="$(commit "Spec, labeled$L")"
  expect pass "a labeled Spec change" "$spec_l" "$m0"
  git checkout -q --detach "$m0"; echo c2 >Challenge.lean; file_l="$(commit "Challenge.lean, labeled$L")"
  expect pass "a labeled change of a trusted file (not a directory)" "$file_l" "$m0"
  git checkout -q --detach "$m0"; echo c3 >Challenge.lean; commit 'Challenge.lean, unlabeled' >/dev/null
  expect fail "an unlabeled change of a trusted file" HEAD "$m0"
  git checkout -q --detach "$spec_l"; echo p3 >Proofs/P.lean; mixed="$(commit 'proofs on top, unlabeled')"
  expect pass "a labeled trusted commit followed by an unlabeled untrusted one" "$mixed" "$m0"
  git checkout -q --detach "$spec_l"; echo a4 >Spec/A.lean; two="$(commit 'Spec again, unlabeled')"
  expect fail "two trusted commits, the second unlabeled" "$two" "$m0"
  git checkout -q --detach "$m0"; echo trailer >Spec/A.lean; commit $'Spec\n\nnot a trailer: Trusted-surface: x' >/dev/null
  expect fail "a Trusted-surface mention that is not its own line" HEAD "$m0"
  git checkout -q --detach "$m0"; toml '"Challenge.lean"'; echo a5 >Spec/A.lean; drop="$(commit 'drops Spec from the list, edits it')"
  expect fail "an unlabeled change that drops a path from trusted_paths and edits it" "$drop" "$m0"
  git checkout -q --detach "$m0"; toml '"Challenge.lean"'; echo a6 >Spec/A.lean; drop_l="$(commit "drops Spec, labeled$L")"
  expect pass "the same change, labeled" "$drop_l" "$m0"
  git checkout -q --detach "$drop_l"; echo a7 >Spec/A.lean; commit 'Spec after it left the list, unlabeled' >/dev/null
  expect pass "an unlabeled change of a path that an earlier commit dropped from trusted_paths" HEAD "$drop_l"
  git checkout -q --detach "$drop_l"; echo c4 >Challenge.lean; commit 'Challenge.lean, still listed, unlabeled' >/dev/null
  expect fail "the control: an unlabeled change of a path still in trusted_paths" HEAD "$drop_l"
  git checkout -q --detach "$m0"; toml '"Spec/*"'; glob="$(commit 'glob entry')"
  expect fail "a glob in trusted_paths" "$glob" "$m0"
  git checkout -q --detach "$m0"; rm scripts/boundaries.toml; nolist="$(commit 'no list')"
  expect fail "no trusted_paths at HEAD" "$nolist" "$m0"
  git checkout -q --detach "$other"; git merge -q --no-ff --no-edit "$spec_l"; merged="$(git rev-parse HEAD)"
  expect pass "a merge (unlabeled merge commit) of a labeled trusted commit" "$merged" "$other"
  git checkout -q --detach "$other"; git merge -q --no-ff --no-edit "$spec"
  expect fail "a merge of an unlabeled trusted commit" HEAD "$other"
  expect pass "a base that is not an ancestor of HEAD: nothing to compare" "$spec" "$other"
  # The run summary (GITHUB_STEP_SUMMARY): one row per commit that touches a trusted path, with the paths it touches
  # and its Trusted-surface text; "!text" must be absent.
  expect_summary() {  # expect_summary <label> <head> <base> <text...>
    local label="$1" head="$2" base="$3" t ok=1 out
    shift 3
    out="$(mktemp)"  # outside the throwaway repository, so no commit picks it up
    git checkout -q --detach "$head"
    GITHUB_STEP_SUMMARY="$out" bash "$script" "$base" >/dev/null 2>&1 || true
    for t in "$@"; do
      if [[ "$t" == '!'* ]]; then ! grep -qF -- "${t#!}" "$out" || ok=0
      else grep -qF -- "$t" "$out" || ok=0; fi
    done
    if ((ok)); then echo "  ok (summary): $label"
    else echo "  WRONG (summary): $label"; sed 's/^/    /' "$out"; fails=1; fi
    rm -f "$out"
  }
  local both
  short() { git rev-parse --short "$1"; }
  expect_summary "a labeled Spec change: its row, its paths, its label, pass" "$spec_l" "$m0" \
    "| \`$(short "$spec_l")\` | Spec, labeled | \`Spec/A.lean\` | none | test change |" "1 commit(s)" "(pass)"
  expect_summary "an unlabeled Spec change: its row says (none), and the verdict fails" "$spec" "$m0" \
    "| \`$(short "$spec")\` | Spec, unlabeled | \`Spec/A.lean\` | none | (none) |" "**FAIL:** 1 commit(s)" "!(pass)"
  expect_summary "an untrusted commit on top of a labeled one gets no row" "$mixed" "$m0" \
    "| \`$(short "$spec_l")\` |" "!$(short "$mixed")\` |" "1 commit(s)"
  expect_summary "a change outside the trusted paths: no table" "$other" "$m0" "touches no trusted path (pass)" "!| Commit |"
  git checkout -q --detach "$m0"; echo a8 >Spec/A.lean; echo c5 >Challenge.lean
  both="$(commit "Spec | Challenge$L")"
  git checkout -q --detach "$m0"; echo a9 >Spec/A.lean
  local multi
  multi="$(commit $'Spec, a long label\n\nTrusted-surface: first line of the label,\n  continued here\nand here.\nFidelity read-back: PASS')"
  expect pass "a labeled change whose Trusted-surface line continues on the next lines" "$multi" "$m0"
  expect_summary "a multi-line Trusted-surface line: the row shows all of it, up to the next trailer" "$multi" "$m0" \
    "| first line of the label, continued here and here. |" "!Fidelity read-back"
  expect_summary "a commit touching two trusted paths lists both; a | in the subject is escaped" "$both" "$m0" \
    "| Spec \\| Challenge | \`Challenge.lean\` \`Spec/A.lean\` | none | test change |"
  local snaps
  git checkout -q --detach "$m0"; echo a10 >Spec/A.lean; mkdir -p scripts/instance-spec-snapshot
  echo g >scripts/instance-spec-snapshot/gold.txt; echo e >scripts/instance-spec-snapshot/epbs.txt
  snaps="$(commit "Spec and two surface snapshots$L")"
  expect_summary "a commit that changes two surface snapshots names both surfaces" "$snaps" "$m0" \
    "| \`Spec/A.lean\` | epbs gold | test change |"
  # Both edits must remain recorded even when the final tree equals the base.
  local restored restored_l
  git checkout -q --detach "$spec"; echo a >Spec/A.lean
  restored="$(commit "restore Spec$L")"
  expect fail "an unlabeled edit followed by a labeled restoration, zero net diff" "$restored" "$m0"
  expect_summary "zero net diff still records both commits and the missing label" "$restored" "$m0" \
    "| \`$(short "$spec")\` |" "| \`$(short "$restored")\` |" "2 commit(s)" "**FAIL:** 1 commit(s)"
  git checkout -q --detach "$spec_l"; echo a >Spec/A.lean
  restored_l="$(commit "restore labeled Spec$L")"
  expect pass "a labeled edit and labeled restoration, zero net diff" "$restored_l" "$m0"
  expect_summary "zero net diff with both labels still has two rows" "$restored_l" "$m0" \
    "| \`$(short "$spec_l")\` |" "| \`$(short "$restored_l")\` |" "2 commit(s)" "(pass)"
  git checkout -q --detach "$spec_l"; echo a >Spec/A.lean
  commit 'restore Spec without label' >/dev/null
  expect fail "a labeled edit followed by an unlabeled restoration, zero net diff" HEAD "$m0"
  # The repository's own list (docs/decisions.md §"Trusted surface and Challenge scope"): a Shape example and a Goldilocks milestone statement
  # (the Milestones layers) are not on the trusted surface; the Goldilocks instance Spec and the headline statement are.
  local real ex gold ms acc
  local G=ConsensusLean/Instances/Goldilocks
  git checkout -q --detach "$m0"; cp "$(dirname "$script")/boundaries.toml" scripts/boundaries.toml
  mkdir -p ConsensusLean/Examples/Shape $G/Spec $G/Milestones/Statements $G/Statements
  echo e >ConsensusLean/Examples/Shape/Streamlet.lean; echo g >$G/Spec/Frame.lean
  echo m >$G/Milestones/Statements/FGSafety.lean; echo a >$G/Statements/Correct.lean
  real="$(commit "the repository's trusted_paths$L")"
  echo e2 >ConsensusLean/Examples/Shape/Streamlet.lean; ex="$(commit 'Shape example, unlabeled')"
  expect pass "repository list: an unlabeled change of a Shape example (Examples/Shape/Streamlet.lean)" "$ex" "$real"
  git checkout -q --detach "$real"; echo m2 >$G/Milestones/Statements/FGSafety.lean
  ms="$(commit 'Goldilocks milestone statement, unlabeled')"
  expect pass "repository list: an unlabeled change of a milestone statement (Milestones/Statements/FGSafety.lean)" \
    "$ms" "$real"
  git checkout -q --detach "$real"; echo g2 >$G/Spec/Frame.lean
  gold="$(commit 'Goldilocks Spec, unlabeled')"
  expect fail "repository list: an unlabeled change of the Goldilocks instance Spec" "$gold" "$real"
  git checkout -q --detach "$real"; echo a2 >$G/Statements/Correct.lean
  acc="$(commit 'Goldilocks headline statement, unlabeled')"
  expect fail "repository list: an unlabeled change of the headline statement (Statements/Correct)" \
    "$acc" "$real"
  git checkout -q --detach "$real"; echo g3 >$G/Spec/Frame.lean; commit "Goldilocks Spec, labeled$L" >/dev/null
  expect fail "repository list: a labeled Goldilocks Spec change without a read-back line" HEAD "$real"
  git checkout -q --detach "$real"; echo t >lean-toolchain; commit "toolchain, labeled$L" >/dev/null
  expect pass "repository list: a labeled toolchain bump without a read-back line" HEAD "$real"
  # readback_paths: a commit changing a statement or spec file also carries `Fidelity read-back: PASS`.
  local R=$'\nFidelity read-back: PASS' r0 st st_r tc ax un rbdrop
  git checkout -q --detach "$m0"; mkdir -p ConsensusLeanTest; echo t >lean-toolchain; echo x >ConsensusLeanTest/ReviewAxioms.lean
  printf '[checks]\ntrusted_paths = ["Spec", "Challenge.lean", "lean-toolchain", "ConsensusLeanTest/ReviewAxioms.lean"]\nreadback_paths = ["Spec", "Challenge.lean"]\n' \
    >scripts/boundaries.toml
  r0="$(commit "readback_paths$L")"
  echo s1 >Spec/A.lean; st="$(commit "Spec, labeled, no read-back$L")"
  expect fail "a labeled statement change without a read-back line" "$st" "$r0"
  local out
  out="$(GITHUB_STEP_SUMMARY='' bash "$script" "$r0" 2>&1 || true)"
  if grep -qF "commit $(short "$st") Spec, labeled, no read-back changes statement or spec files (Spec/A.lean) without a 'Fidelity read-back: PASS' line" <<<"$out"
  then echo "  ok (message): the failure names the commit and its statement files"
  else echo "  WRONG (message): the failure names the commit and its statement files"; sed 's/^/    /' <<<"$out"; fails=1; fi
  expect_summary "a statement change without a read-back line: its row says missing, the verdict fails" "$st" "$r0" \
    "| \`$(short "$st")\` | Spec, labeled, no read-back | \`Spec/A.lean\` | none | test change | **missing** |" \
    "**FAIL:** 1 commit(s) change statement or spec files" "!(pass)"
  git checkout -q --detach "$r0"; echo s2 >Spec/A.lean; st_r="$(commit "Spec, labeled, read back$L$R")"
  expect pass "the same statement change with a read-back line" "$st_r" "$r0"
  expect_summary "a statement change with a read-back line: its row says PASS" "$st_r" "$r0" \
    "| test change | PASS |" "(pass)"
  git checkout -q --detach "$r0"; echo c6 >Challenge.lean; commit "Challenge.lean, labeled, no read-back$L" >/dev/null
  expect fail "a labeled change of Challenge.lean (a statement file) without a read-back line" HEAD "$r0"
  git checkout -q --detach "$r0"; echo t2 >lean-toolchain; tc="$(commit "toolchain, labeled$L")"
  expect pass "a labeled trusted non-statement change (lean-toolchain) without a read-back line" "$tc" "$r0"
  expect_summary "a trusted non-statement change: its row says not needed" "$tc" "$r0" \
    "| \`lean-toolchain\` | none | test change | not needed |" "(pass)"
  git checkout -q --detach "$r0"; echo x2 >ConsensusLeanTest/ReviewAxioms.lean; ax="$(commit "ReviewAxioms, labeled$L")"
  expect pass "a labeled trusted non-statement change (ReviewAxioms) without a read-back line" "$ax" "$r0"
  git checkout -q --detach "$r0"; echo x3 >ConsensusLeanTest/ReviewAxioms.lean; commit 'ReviewAxioms, unlabeled' >/dev/null
  expect fail "the control: an unlabeled trusted non-statement change still fails" HEAD "$r0"
  git checkout -q --detach "$r0"; echo p4 >Proofs/P.lean; un="$(commit 'proofs only, no lines')"
  expect pass "a change outside the trusted paths, with neither line" "$un" "$r0"
  git checkout -q --detach "$st_r"; echo p5 >Proofs/P.lean; commit 'proofs on top, no lines' >/dev/null
  expect pass "a read-back statement commit followed by an untrusted one" HEAD "$r0"
  git checkout -q --detach "$st_r"; echo s3 >Spec/A.lean; commit "Spec again, labeled, no read-back$L" >/dev/null
  expect fail "two statement commits, the second without a read-back line" HEAD "$r0"
  git checkout -q --detach "$r0"; echo s4 >Spec/A.lean; commit $'Spec\n\nTrusted-surface: x\nnot a trailer: Fidelity read-back: PASS' >/dev/null
  expect fail "a read-back mention that is not its own line" HEAD "$r0"
  git checkout -q --detach "$r0"; echo s5 >Spec/A.lean; commit "Spec, labeled, read-back FAIL$L"$'\nFidelity read-back: FAIL' >/dev/null
  expect fail "a read-back line that does not say PASS" HEAD "$r0"
  git checkout -q --detach "$r0"; sed -i 's/^readback_paths = .*/readback_paths = ["Challenge.lean"]/' scripts/boundaries.toml
  echo s6 >Spec/A.lean; rbdrop="$(commit "drops Spec from readback_paths, edits it$L")"
  expect fail "a statement change that drops its path from readback_paths (united with the base)" "$rbdrop" "$r0"
  git checkout -q --detach "$r0"; sed -i 's/^readback_paths = .*/readback_paths = ["Spec", "Proofs"]/' scripts/boundaries.toml
  commit "readback_paths entry outside trusted_paths$L" >/dev/null
  expect fail "a readback_paths entry that is not a trusted_paths entry" HEAD "$r0"
  git checkout -q --detach "$other"; git merge -q --no-ff --no-edit "$st_r"
  expect pass "a merge (no read-back line on the merge commit) of a read-back statement commit" HEAD "$other"
  # The read-back line is `Fidelity read-back: PASS`, alone or followed by a space or `(` and an explanation.
  local v
  for v in 'PASSED' 'PASSING' 'PASS:' 'PASS: each claim checked' 'PASSx' 'PASS-ish' 'PASS, each claim checked' 'pass' \
    ' PASS'; do
    git checkout -q --detach "$r0"; echo "s-$v" >Spec/A.lean; commit "Spec, read-back '$v'$L"$'\n'"Fidelity read-back: $v" >/dev/null
    expect fail "a read-back line 'Fidelity read-back: $v'" HEAD "$r0"
  done
  for v in 'PASS (each claim checked against the reference)' 'PASS(each claim checked)'; do
    git checkout -q --detach "$r0"; echo "s-$v" >Spec/A.lean; commit "Spec, read-back '$v'$L"$'\n'"Fidelity read-back: $v" >/dev/null
    expect pass "a read-back line 'Fidelity read-back: $v'" HEAD "$r0"
  done
  # A match at the start of a text larger than a pipe's buffer (64 KiB) is found.
  local long
  long="$(printf '"Z/%0100d", ' {1..2000})"
  git checkout -q --detach "$r0"; printf '[checks]\ntrusted_paths = ["Challenge.lean", %s]\nreadback_paths = ["Challenge.lean"]\n' \
    "${long%, }" >scripts/boundaries.toml
  echo c7 >Challenge.lean; commit "a long trusted_paths list$L$R" >/dev/null
  expect pass "a readback_paths entry at the start of a long trusted_paths list" HEAD "$r0"
  git checkout -q --detach "$r0"; echo s7 >Spec/A.lean  # the message on stdin: too long for an argument
  git commit -q -a -F - <<<"Spec, read back$L$R"$'\n\n'"${long//, /$'\n'}"
  expect pass "a read-back line at the start of a long commit message" HEAD "$r0"
  # No usable base: SKIP and pass (a workflow_dispatch run), unless --require-base (push-main.sh's origin/main..HEAD).
  out="$(git checkout -q --detach "$st"; GITHUB_STEP_SUMMARY='' bash "$script" "" 2>&1 || echo "exit $?")"
  if grep -qxF "SKIP review-boundary: no base (absent): nothing compared (pass)" <<<"$out" && ! grep -q '^exit' <<<"$out"
  then echo "  ok (message): no base prints the SKIP line and passes"
  else echo "  WRONG (message): no base prints the SKIP line and passes"; sed 's/^/    /' <<<"$out"; fails=1; fi
  expect fail "--require-base without a base (push-main path)" "$st_r" "--require-base"
  expect fail "--require-base with an all-zero base" "$st_r" "--require-base 0000000000000000000000000000000000000000"
  expect fail "--require-base with a base that is not a commit" "$st_r" "--require-base deadbeef"
  expect fail "--require-base with a base that is not an ancestor of HEAD" "$st_r" "--require-base $other"
  expect pass "--require-base with a usable base: a read-back statement change" "$st_r" "--require-base $r0"
  expect fail "--require-base with a usable base: a statement change without a read-back line" "$st" "--require-base $r0"
  # Merges: what a merge takes from a parent was checked on that parent's commits; a merge-only edit (content in
  # none of its parents) needs the lines on the merge commit itself, whatever its parents carry.
  local px mo b0 b1 b2
  git checkout -q --detach "$r0"; echo p6 >Proofs/P.lean; px="$(commit 'proofs only, other side')"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$px" >/dev/null 2>&1; echo s8 >Spec/A.lean
  mo="$(commit 'merge with an edit of Spec, unlabeled')"
  expect fail "a merge-only edit of a statement file, unlabeled merge (unlabeled parents)" "$mo" "$r0"
  expect_summary "a merge-only edit: the merge commit's row lists the file" "$mo" "$r0" \
    "| \`$(short "$mo")\` | merge with an edit of Spec, unlabeled | \`Spec/A.lean\` | none | (none) | **missing** |"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$px" >/dev/null 2>&1; echo s9 >Spec/A.lean
  commit "merge with an edit of Spec, labeled, no read-back$L" >/dev/null
  expect fail "a merge-only edit of a statement file, merge labeled without a read-back line" HEAD "$r0"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$px" >/dev/null 2>&1; echo s10 >Spec/A.lean
  commit "merge with an edit of Spec, labeled, read back$L$R" >/dev/null
  expect pass "a merge-only edit of a statement file, merge carrying both lines" HEAD "$r0"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$st_r" >/dev/null 2>&1; echo s11 >Spec/A.lean
  commit 'merge of a read-back statement commit, edits Spec again, unlabeled' >/dev/null
  expect fail "a merge-only edit, unlabeled merge whose parent carries both lines" HEAD "$r0"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$px" >/dev/null 2>&1; echo t3 >lean-toolchain
  commit 'merge with a toolchain edit, unlabeled' >/dev/null
  expect fail "a merge-only edit of a trusted non-statement file, unlabeled merge" HEAD "$r0"
  git checkout -q --detach "$r0"; git merge -q --no-ff --no-commit "$px" >/dev/null 2>&1; echo t4 >lean-toolchain
  commit "merge with a toolchain edit, labeled$L" >/dev/null
  expect pass "a merge-only edit of a trusted non-statement file, labeled merge without a read-back line" HEAD "$r0"
  git checkout -q --detach "$r0"; printf '1\n2\n3\n4\n5\n6\n7\n8\n9\n' >Spec/B.lean; b0="$(commit "Spec/B$L$R")"
  sed -i 's/^1$/1b/' Spec/B.lean; b1="$(commit "Spec/B line 1$L$R")"
  git checkout -q --detach "$b0"; sed -i 's/^9$/9b/' Spec/B.lean; b2="$(commit "Spec/B line 9$L$R")"
  git merge -q --no-ff --no-edit "$b1" >/dev/null
  expect pass "a clean merge of two read-back edits of one statement file (no merge-only edit), unlabeled merge" HEAD "$r0"
  git checkout -q --detach "$b2"; sed -i 's/^1$/1c/' Spec/B.lean; commit "Spec/B line 1 again$L$R" >/dev/null
  git merge -q --no-ff --no-edit -X theirs "$b1" >/dev/null 2>&1
  expect pass "a conflict resolved to one parent's content, unlabeled merge of read-back commits" HEAD "$r0"
  return "$fails"
}

if [[ "${1:-}" == --self-test ]]; then
  self_test && echo "review-boundary self-test: all verdicts as expected" || { echo "review-boundary self-test: FAILED"; exit 1; }
elif [[ "${1:-}" == --require-base ]]; then
  check 1 "${2:-}"
else
  check 0 "${1:-}"
fi
