# The checks

What `scripts/check.sh` checks, step by step; its modes; what CI runs; how to run the checks locally; and the
check tools with their limits. `TRUST.md` summarises what these checks guarantee; this file has the detail.

## The steps of `scripts/check.sh`

Everything outside the trusted files is checked by Lean; `scripts/check.sh` checks the boundary:

0. **Pins:** exact toolchain, manifest, clean dependency checkouts and Lake's resolved search path match `scripts/pins.toml`.
1. **Build:** compile `ConsensusLean` (the default target), `ConsensusLeanTest` (what `lake test` builds), `Solution`, the layered model `ConsensusLeanLayers`, the challenge, check-decls and axiom-audit with `lake build --wfail --iofail` (any warning or info message fails, also one Lake replays from a built module; `warn.sorry = false` in the lakefile keeps `sorry` silent), and the deliberately bad fixtures without; `--no-build` still checks Lake freshness.
2. **Boundaries:** enforce the layer matrix, the Init chain, root coverage, library inventory and pinned-base names with `scripts/check-boundaries.py` (source-level, no build). It covers the separate witness library too, which no step of `check.sh` builds ("Witness library" below). The static reuse API (`[[reuse]]`) names, per area, the exact static modules the dynasty proofs may import beyond their `allow` rows and the module prefixes (dynasty directories or exact modules) that may import them, in place of per-module exceptions; an unused, redundant, trusted or protected entry or consumer fails as config. The two sides come from the `[[independence]]` excludes (no second list): a consumer prefix that lies under no exclude prefix of any entry (a static module taking reuse) or a listed module under one (a dynasty module offered as static) fails as config; the "a third of a directory's modules" rule for choosing consumer directories is a convention, not checked. Static independence is its own rule, independent of the matrix, the exceptions and the static reuse API: each `[[independence]]` entry fails (`FAIL[independence]`, with the import path) if the import closure of its roots reaches an excluded prefix. The entry "static" names the dynasty families once, in its `exclude` list; every other module of `ConsensusLean` (`outside = true`), both static surfaces and the trusted layers reach none of them. `Solution` is no root: it proves the certified statements of both kinds. A new directory is therefore checked without an entry, and one that imports a family fails until it is listed as a family. A second entry keeps the static Goldilocks surface and the trusted layers off `Instances.EpbsGoldilocks`. A family that meets no module fails as config.
2b. **Linarith front end:** every module of the checked libraries that calls plain `linarith`/`nlinarith` (no `only`, no `!`, no configuration such as `(config := c)`, `(preprocessors := ps)` or `-flag`: the only forms the front end changes) and may import the `Lemmas` layer imports `ConsensusLean.Lemmas.Tactic.Linarith` (directly, or through the root `ConsensusLean`; an import command may span lines), except the modules in the `EXEMPT` table of `scripts/linarith-imports.py`, each with the measured reason the front end shows no gain there; an exemption that no longer applies fails. The scan is lexical (source-level, no build): outside comments and strings, the word `linarith` counts as a call unless one of those forms follows, so a declaration named `linarith` would count while `«linarith»` does not. Without `--check` the script adds the missing imports. It guards build time, not trust: the front end changes only how `linarith` searches, and the kernel checks every certificate either way.
2c. **Imports of the layers:** `layers/imports.py` checks that the generic layer imports nothing else of the project, and that Simplex and the longest chain import only the generic layer (source-level, no build).
3. **Declarations:** EthLib check-decls runs once per library scope (`ConsensusLean`, `ConsensusLeanTest`, `Solution`), checking every module for extra axioms, unfinished proofs, opaque/unsafe/partial declarations, extern/implemented_by/csimp and opaque reachability; empty scopes fail. A `sorry` fails, wherever it is (no layer of `scripts/boundaries.toml` sets `sorry = true`).
3b. **Axiom audit:** leanprover-community/axiom-audit over every declaration of `ConsensusLean`, `Solution`, `ConsensusLeanTest` and `ConsensusLeanLayers`: each uses only `propext`, `Classical.choice` and `Quot.sound`, so a `sorry` (also through an import), `native_decide` or a declared axiom fails, whether or not `Solution` imports it. An unfinished proof therefore stays on its work branch. Step 7 refuses proof `example`s, which never enter the environment, so every test is a named declaration. "Certified" still means a passed full tier on a named commit (`docs/roadmap.md`), not a passed audit.
3c. **Sorry inventory (report only):** see "Step 3c" below.
4. **Spec surface:** check persisted extensions, diff the complete readable/structural snapshot (including pins/options), enforce theorem hygiene and constant-free parents; the `reach` report (which Spec definitions the review statements reach; not a gate) runs in `--full`, in `--changed` when step 4 runs, and in `--fast` with `--reach`. The protected-surface snapshot diffs the same snapshot of every default-library module that `trusted_paths` covers outside the trusted layers (the instance `Spec` and `Statements`) against one file per protected surface, `scripts/instance-spec-snapshot/<surface>.txt` (`[checks] protected_surfaces`: `goldilocks`, `epbs`, `dynasties`, `epbs-dynasties`; a module's surface is its layer's `surface`); like the Spec snapshot it fails until regenerated with `--update-snapshot` and committed. The extension and theorem policies apply to the trusted layers only.
5. **Kernel replay:** run leanchecker on every leaf module of the checked libraries and every module of the layered model, one module per process after checking it has no descendants, two processes at a time (`REPLAY_JOBS`); parent modules own no constants.
6. **Review pins:** require the tests root to import the compiled alpha-equality guards and exact axiom pins.
7. **Backstop:** scan every library file for `sorry`/`admit` as a term or tactic (comments and strings ignored), proof `example`s (only a bare `example := @Name` or ``` example := ``Name ``` reference is allowed), native proofs, kernel bypasses and `debug.` options, Spec metacommands and unsafe lakefile options.
8. **Vendored:** verify all vendored EthLib copies against `scripts/vendor.sha256`.
9. **Comparator config:** pin the challenge and solution modules and exactly the three standard axioms. `Challenge.lean` holds one theorem per closed statement of the `milestone_statements_modules` and nothing else, imports only those modules, and names no theorem after another protocol; `comparator.json` lists exactly its names. Each of these theorems in `Solution` has exactly its statement as its type (`spec-surface solution`; fixtures `CheckFixtures.SolType`). The comparator (11) compares the full exports, in the full tier only.
9b. **Review manifest (report only):** `spec-surface manifest` lists, for each statements module of the comparator roots, the `ConsensusLean` declarations its statements reach (a definition's or instance's type and body, a theorem's or `Prop`-typed definition's type only, a reached structure's non-`Prop` field defaults; auxiliary constants folded into their owner; theorems listed only in the trusted and protected modules), with per-root totals (declarations, files, lines, import-closure modules, external constants) and the modules each root reaches, and prints the totals and its time as NOTEs. Nothing is gated; its self-test (`CheckFixtures.Manifest`) shows that a new dependency through an abbreviation body, a field default or an instance body changes the manifest and a proof-only edit does not.
10. **Lake check (needs bubblewrap; skipped and listed as CI-only where `bwrap` is missing):** sandboxed build, export and kernel replay of the default targets, rejecting extra axioms. It rejects `sorryAx` too. Its fixtures always run.
11. **Lake comparator (needs bubblewrap, likewise):** statement/axiom matching, sandboxed replay and agreement of reachable constants between challenge and solution exports.
12. **Docs:** require the marked file list of [`docs/definition.md`](definition.md#reading-order-the-trusted-files) to equal every file of the trusted layers exactly, and every `Consensus.…` name cited in `docs/roadmap.md`, `docs/goldilocks-mapping.md` and `docs/epbs-goldilocks-mapping.md` to be listed in `ConsensusLeanTest/Index.lean`, whose build checks that it exists. Every Lean name in the papers `specs/**/*.tex` (each `\texttt{…}`, and outside math each word with a capital after a lowercase letter) must be an end, at a dot, of a name listed there, and every path a path of the repository.
13. **Metrics (report):** depth, downstream cones, `@[expose]` and import counts (`scripts/metrics-baseline.py`, about 2 s, no build).
14. **Rebuild canary (report; `--full`, or `--canary`, which CI passes when the build configuration changed):** a fixed proof-only edit of one module (`canary_*` in `scripts/boundaries.toml`) must leave its `.olean.hash` unchanged and every default target up to date; a regression is reported (a CI warning). Its control, a statement edit, must make the default targets stale, else the step fails.

Checks with fixtures exercise the same code paths on positive and negative controls.
The Goldilocks restart specification is covered by the protected-surface snapshot (step 4), and the
restart regression theorems build and are axiom-audited with `ConsensusLeanTest` (steps 1 and 3b).
Spec drift is guarded by the snapshot diffs (the Spec and the protected surface), committed with each change;
dependency drift by pins; proof validity by replay, check-decls and the CI comparator.

## Modes

`scripts/check.sh` has three modes; every step it does not run prints `SKIP  <step> (<reason>)`:

| Mode | Runs | Where |
|---|---|---|
| `--fast` (default) | steps 0–4, 6–9, 12, 13: pins, build (`--wfail`), imports, linarith front end, check-decls, axiom audit, Spec surface + snapshot diff, review pins, grep, vendored hashes, comparator config, docs, metrics; self-tests only with `--selftests`, step 4's `reach` report only with `--reach`, the rebuild canary (14) only with `--canary` | `check` on every pull request (its merge commit) and push to main, with `--selftests` when a script, a fixture or the build configuration changed (not for the project data listed in `scripts/data-files.txt`: `boundaries.toml`, `rule-contracts.toml` and the snapshots), `--reach` when the trusted surface or `scripts/` changed, `--canary` when the build configuration changed; review-boundary and its self-test also run |
| `--full` | everything: the fast steps, every self-test, leanchecker replay (5), `lake check` (10), `lake comparator --paranoid` (11), the rebuild canary (14) | `full` nightly at 03:17 UTC, on demand and on `milestone*`/`release*` tags; clean project build, split into `lake check` and the rest, with no skipped steps |
| `--changed [<base>]` | the fast steps restricted to what changed since `<base>` (default: merge-base with `origin/main`, uncommitted and untracked files included): build of the changed modules' downstream cone, check-decls on the affected libraries, the library and `Solution` axiom gates if the downstream cone reaches either root, and the test gate if it reaches the test root, Spec surface and comparator config only if a Spec module (or the challenge, `comparator.json`, the solution's imports) changed (otherwise only noconst of step 4), grep on the changed files, the deferred syntax lint on the edited files and on those importers restored from the artifact cache whose inputs never passed it (hashes in `.git/lint-clean`); pins, imports, the linarith front end, review pins, vendored hashes, docs and metrics in full (cheap). A change of `scripts/` or of the build configuration falls back to `--fast` (with self-tests when a script or fixture changed, as above); with `--selftests` it runs `--fast --selftests` | locally, `scripts/check-changed.sh [<base>]` |

Only an unsplit `--full` ends with `check.sh: ALL CHECKS PASSED`; a `--split` part ends with `check.sh: PART PASSED (split <part>; ...)`, the other modes with `check.sh: PASSED (<mode> mode; ...)`.

## CI

CI is GitHub Actions. A green CI result means the GitHub check of the commit: `check`
(`.github/workflows/ci.yml`: the fast tier and the review boundary) on every pull request and every push to
`main`, and `full` (`.github/workflows/full.yml`: the full tier, in two parallel parts) nightly at 03:17 UTC, on
`milestone*`/`release*` tags and on demand. `full` also builds the witness library in a job of its own. `tex` (`.github/workflows/tex.yml`) compiles every TeX document under
`specs/` on its own when `specs/**` changes. `check` runs fast mode (no replay, `lake check` or comparator;
check-decls, axiom audit, snapshot diff and review pins included) on every pull request (its merge commit) and every
push to `main`, with docs-only changes in `--changed` mode, plus review-boundary and its self-test. Review-boundary
accepts a read-back line only as `Fidelity read-back: PASS` alone or followed by a space or `(` and an explanation,
and requires the same lines of a merge commit whose own edit (content in none of its parents) touches a trusted
path; without a usable base it prints `SKIP review-boundary: no base` and passes (a dispatched run), while
`push-main.sh` runs it with `--require-base`, where a missing base fails. A head's scripts
are code a collaborator wrote: it runs on a fresh GitHub-hosted runner, on the `pull_request` event (never
`pull_request_target`), with a read-only token and no secrets, so it can change nothing but its own check result.
`check` also checks every new commit's author, committer and `Co-authored-by:` addresses against the public
allowlist `scripts/commit-emails.toml` (`scripts/check-commit-emails.py`; `push-main.sh` runs it before the push; a
privacy check, not a trust check). Each run's summary shows the check's result and SKIP lines; its log is an
artifact, and on main the step 3c sorry inventory too.

`full` runs full mode from a clean project build: a proof change merged after a green fast run is replayed by the
kernel at the latest the next night. `lake check` and `lake comparator --paranoid` run inside bubblewrap, which the
workflow installs (and smoke-tests: the job fails if user namespaces are blocked). The kernels are the toolchain's
own, pinned by `lean-toolchain` (leanchecker, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron). Full CI
rejects any skipped step and a dirty tree; part main may defer only step 10 (`lake check`), which part lake-check
must pass. Without bubblewrap a standalone check skips these steps and lists them as CI-only, which is not a passing
full CI result. "Certified" is reserved for a full-tier certification: a passing `full` run of a named main commit
(the status legend of `docs/roadmap.md`).

Caching: `check` restores the Lake packages (with Mathlib's oleans from `lake exe cache get`) and the project build
of this PR's previous push or of main's latest, and Lake rebuilds changed modules and dependents. The full tier
builds the project from scratch; only the packages are cached. After a passing push to `main`, the job `prune-build-cache` deletes all but main's two
newest project-build caches: only the newest is ever restored, and the old ones filled the repository's 10 GB cache.

Memory report (not a gate): on a pull request or a push to `main`, `check` elaborates each `ConsensusLean` and
`ConsensusLeanTest` module the change adds or edits once more on its own (`scripts/time-modules.py --warn-gib 4`), puts
the peak memory of each in the run summary and annotates every module above 4 GiB, since `check.sh` builds four
modules at once on the runner. The step never fails the check.

`gh workflow run ci.yml --ref <branch>` runs `check` on an unmerged branch (fast mode with the self-tests, since a
dispatch has no base): a pre-commit check on a free runner when the local machine is busy (`AGENTS.md`).

## Running the checks locally

1. Iterate on one file with `lake env lean <file>` (after building its imports), or on one declaration with
   `turbo-lean check <file> --decl <name>` (a single declaration only; `lake build` stays the gate).
   `lake build` builds `ConsensusLean` by default; `lake test` builds `ConsensusLeanTest`.
2. Before committing, check what changed: `RUN_DIR="$(mktemp -d)" scripts/check-changed.sh [<base>]`.
3. Land with `scripts/push-main.sh` (it rebases on `origin/main`, reruns step 2 against it and pushes only if it
   passes; a trusted-surface change needs a `Trusted-surface:` line in each commit, and a commit that changes a
   statement or spec file (`[checks] readback_paths`) also a `Fidelity read-back: PASS` line). The `check` workflow then runs
   on the new main head; verify its result (`gh run list --workflow ci.yml --commit <sha>`). Before a milestone or a
   toolchain/Mathlib bump, run the full tier on the exact commit: `gh workflow run full.yml --ref <branch or tag>`,
   and verify it passed.

`check.sh` refuses to run without `RUN_DIR` or `CI`: `RUN_DIR="$(mktemp -d)" scripts/check.sh --fast`, or
`CI=1 scripts/check.sh --full`.

`lake test` checks every cited name (`ConsensusLeanTest/Index.lean`) and compiles the review
type/axiom pins (`ConsensusLeanTest/ReviewAxioms.lean`). Step 12 checks, without a build, that every name
that the pages of `doc_name_files` (`scripts/boundaries.toml`) cite is in that index (as FLT's `checkdecls`
checks its blueprint), and so is every name in the papers of `specs/`, which leave out namespaces (`scripts/check-docs.py`). `--no-build` skips compilation but still
uses Lake's freshness gate, so stale artifacts fail. Snapshot/extension updates fail deliberately so
their diff is reviewed; CI refuses update flags and `--no-build`, and checks that the tree stays clean.

`lake check` and `lake comparator` need bubblewrap (`bwrap`). Where it is missing, `--full` skips
them and lists them as **CI-only**; the `full` workflow installs bubblewrap and always runs them, with their
fixtures and a guard that fails on any skipped or deferred step. The comparator runs with `--paranoid`: the review
statements' closure is replayed by Lean's kernel and by every external kernel bundled with Lean
(leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron), about 3 minutes in CI. leanchecker replays every leaf
module of the checked libraries, one module per process (`REPLAY_JOBS` at a time; 2 in `full`); never invoke it on a
root or prefix with descendants.

## Witness library

`ConsensusLeanWitness` (root `ConsensusLeanWitness.lean`, modules under `ConsensusLeanWitness/`) holds witness runs
whose kernel check needs much memory. The one there is, the Healthy kit's run HK (horizon 18), needs about 11 GiB.
It may import `ConsensusLean` and `ConsensusLeanTest`, and nothing imports it. It is a `separate` library in
`scripts/boundaries.toml` (layer `Witness`, like the tests, no `sorry`): `lake build` and `lake test` never build it,
it is no default target, and `scripts/check.sh` never builds it, in any mode (steps 1, 3, 3b, 4, 5 and 10 and the
`--changed` cone leave it out). The source-level steps cover it: step 2 (layer matrix, Init chain, generated root,
and `FAIL[separate]` for an import of it from another library), step 2b and step 7 (no `sorry`/`admit`, no proof
`example`). Regenerate its root with `lake exe mk_all --lib ConsensusLeanWitness --module` (the directory must exist).

`scripts/check-witness.sh` builds it with `lake build --wfail --iofail` and gates it as step 3b gates the tests: every
declaration of the library, in the closure of its root, uses only `propext`, `Classical.choice` and `Quot.sound`
(axiom-audit; a library with no module but its root has nothing to audit). It prints the build's wall time and peak
memory.

**In CI,** the `witness` job of the `full` workflow runs this script, one module at a time so that it fits in the 16 GB of a
hosted runner. So it runs nightly, on `milestone*`/`release*` tags and on demand, after both parts of `check.sh --full` have
passed. `check` doesn't run it: a push or a pull request that breaks a witness stays green until the next `full` run.

**When a change needs it.** A change needs a passing witness build before it lands if it alters any file that
`ConsensusLeanWitness` imports, directly or indirectly, or the toolchain, the build configuration or this check itself.
That is about a quarter of the modules: most trusted definitions, the rules of both protocols, and the ePBS and shared
lemmas that the witness runs use. Run this in the root of a checkout with the change committed and `origin/main` fetched.
It prints the files that make the build necessary, and nothing if it is not needed. A deleted file is not printed, but
the files that imported it had to change and are:

```bash
git diff --name-only --no-renames origin/main...HEAD | while read -r f; do
  case $f in
    ConsensusLeanWitness*|lakefile.toml|lake-manifest.json|lean-toolchain|scripts/check-witness.sh|scripts/AxiomAudit*)
      echo "$f" ;;
    ConsensusLean/*.lean|ConsensusLeanTest/*.lean) [[ -f $f ]] || continue; m=${f%.lean}
      python3 -I scripts/module-cones.py cone "${m//\//.}" | grep '^ *ConsensusLeanWitness' >/dev/null && echo "$f" ;;
  esac
done
```

**How to run it.** A `full` run on the branch does it (`gh workflow run full.yml --ref <branch>`; look for a green
`Witness library` job on the exact commit). By hand, on a machine with 16 GB:

```bash
WITNESS_NO_JOB=1 LEAN_NUM_THREADS=1 scripts/check-witness.sh
```

`LEAN_NUM_THREADS=1` makes Lake build one module at a time. With more memory a higher number is faster.

The last line must be `check-witness: PASSED (ConsensusLeanWitness)`; with `RUN_DIR` set it is also written, with the
commit, to `$RUN_DIR/witness-result`. The landing report records it for the exact commit, next to the `full` run. Like `check.sh`,
the script restores modules from Lake's artifact cache, so the kernel checks again only what was not built before with
the same inputs. That is enough for a landing. For a full recheck of the witness modules, build the library and the
tests first, remove the witness modules from `.lake/build`, and add `WITNESS_FRESH=1`, which turns the cache off for
the whole build. Without `WITNESS_NO_JOB=1`, on a machine
with the `job` command, the script starts a job of its own (`WITNESS_MEM`, by default 28 GB, which can be too little).

## The layered model

The certified theorems are proved from `layers/`, a library of the root package that `Solution` imports. Step 1 builds all of
its modules, also those that no certified proof uses. Step 2c checks its import rules, and 3b the axioms of every
declaration. With `--changed`, a change that reaches one layer module builds and audits the whole library
([`DESIGN.md`](../layers/DESIGN.md#on-main)).

## The statement pins and the comparator

`Solution.lean` proves the seven statements of `Challenge.lean`: the closed `Prop` definitions of the
`milestone_statements_modules` in `scripts/boundaries.toml`. They are the headlines of Goldilocks and of ePBS with a fixed
validator set, their regimes, `CutShort`, and the headlines of both protocols while the validator set changes.
`Solution.lean` also proves each review statement by its source theorem; those are pinned by the tests and are not
comparator roots. The milestones are ordinary proved lemmas:
the statements of the milestones are in the untrusted `Instances/Goldilocks/Milestones/` layers,
`ConsensusLeanTest/MilestoneAxioms.lean` states and pins each one, and check.sh step 3b audits them with the whole library. Which claims node each statement states, and where its mapping rows are:
`docs/goldilocks-mapping.md` §"Review path".
`ConsensusLeanTest/ReviewAxioms.lean`, using `ConsensusLeanTest/ReviewGuard.lean`, compiles
alpha-equality guards (including binder kinds) and `#guard_msgs` pins of the exact axiom lists
for both the review and source theorems. `ReviewGuard.checkComplete` requires every non-proof,
non-matcher constant declared in the statements module to have a review pair, including private
constants and declarations in other namespaces. The module must contain statements only.

In CI, `lake comparator --config comparator.json` compares `Challenge.lean`
(the Spec statements with placeholder proofs) with `Solution.lean`:
matching statements, permitted axioms, sandboxed kernel replay, and identical reachable constants
in both exports to resist build-time tampering. This checks the proofs against Spec built alone;
Spec drift is checked by the snapshot diff, committed with each change.

## What each check guarantees

- **Spec drift:** snapshot every Spec-owned constant (readable text plus structural hashes), diff
  against `scripts/spec-snapshot.txt`; the regenerated snapshot diff is committed with every change, and the
  change is recorded by a `Trusted-surface:` commit line.
  Proof values are omitted by proof irrelevance; non-proof auxiliary constants are included. So are the
  auxiliary proofs of a definition (`d._proof_N`: their statements are part of what the body means); an auxiliary
  proof generated for a theorem's proof (unranged, `Prop`-typed, owned by the theorem and not named in its
  statement, such as `omega`'s `_proof_1_1`) is omitted with that proof; one its statement names is kept. Known
  limit: a proof-only edit that adds a non-`Prop` auxiliary inside a theorem's proof (a `match_N` definition) still
  changes the snapshot.
- **Protected-surface drift:** the same generator and verdict over the **protected surface**, against one file per
  surface, `scripts/instance-spec-snapshot/<surface>.txt`: `goldilocks` (the static Goldilocks instance), `epbs`
  (`Instances/EpbsGoldilocks`) and
  `dynasties` (`Spec/Dynamic/**` and `Instances/Goldilocks/{TableRule,DynastyRule}/**`) and `epbs-dynasties`
  (`Instances/EpbsGoldilocks/{TableHost,DynastyCorrect}.lean`), so a reviewer of one surface reads only its own diff. A module's surface is the `surface` of its layer (the inventory's 7th column);
  `check-boundaries.py` requires one from `[checks] protected_surfaces` on every protected layer and on the layer of
  every module of the protected surface, none on a trusted layer, and a module for every listed surface; step 4
  fails on a committed file of no listed surface. Its modules are the inventory's 6th column (`scripts/check-boundaries.py`,
  from `scripts/boundaries.toml` alone): every module of the default library whose file `[checks] trusted_paths`
  covers and whose layer is not trusted, that is, every module of the `protected` layers
  (for Goldilocks `Spec`, `Family.lean` and `Statements/Correct`; `python3 -I scripts/check-boundaries.py
  --inventory-out <file>` lists them), which may import only trusted and protected layers (check-boundaries.py), so
  the closure of the certified statements stays inside the surface.
  The Goldilocks milestone statements, the chain shape of its node, and the instance Spec that only they reach, are in
  the untrusted `Instances/Goldilocks/Milestones/` layers, outside it.
  Common/Frame claim aliases and frame-sequence vocabulary live in non-exposed Lemmas leaves,
  outside that surface; their names and propositions are preserved and audited through the test root.
  The simulation interface and canonical trace construction (`Lemmas/Simulation/{Interface,TraceDefs}`)
  likewise live in non-exposed Lemmas leaves; they remain dependencies of Solution's proof and its axiom audit, not
  of the certified statements.
  `check-boundaries.py` fails if a `protected` layer's module is not in it or a trusted
  layer's module is. Like the Spec snapshot, it fails step 4 on any drift (a changed definition body or type, an
  added or removed constant, the pins/options header) until `--update-snapshot` regenerates it and the diff is
  committed for review; so it gates a landing at the regeneration level, and the regenerated diff is the record.
  A proof-only change does not change it, with the limit stated for the Spec snapshot above. Not covered: the
  trusted-surface files outside the default library (`ConsensusLeanTest/ReviewAxioms.lean`, `ReviewGuard.lean`:
  step 6), `Challenge.lean` (the comparator challenge, a fixture library: step 9), the persisted-extension and
  theorem policies of step 4 (they apply to the trusted layers only), and non-Lean trusted files (pins, comparator
  config). In `--changed` mode it runs when a module of the protected surface is in the downstream cone of the
  change (an upstream change can change how it elaborates), or a `.lean` file under `trusted_paths` was deleted or
  lies outside the checked libraries; such a file is outside the import graph, so it only triggers the step: no
  module of it is snapshotted (a deleted module's lines leave the snapshot, which fails the diff).
- **Dependency drift:** exact pins; the upgrade to v4.35.0 additionally used the dependency audit (below).
- **Unfinished proofs:** none on `main`. axiom-audit (step 3b, every checked head) fails any declaration of
  `ConsensusLean`, `Solution` or the tests that depends on an axiom other than the three standard ones (`sorryAx`,
  `native_decide`'s axioms, a declared axiom, also through imports). check-decls (step 3) and the source scan (step 7)
  fail a direct `sorry`. An unfinished proof stays on its work branch. **Proved in Solution = the import closure of
  `Solution`**. Step 9 and the comparator check the
  closed statements of the `milestone_statements_modules` (statements modules under `trusted_paths`). The review pins and the comparator check the axioms
  of the review and certified theorems too; `MilestoneAxioms` those of the milestones (untrusted). axiom-audit's
  shared memo can under-count inside an inductive/constructor cycle when the declaration that uses the axiom directly
  is not audited (the tests gate, whose roots exclude the library): check-decls still fails a direct `sorry`. `lake build --wfail` runs with `warn.sorry = false`, so every other warning fails the build.
  "Certified" is reserved for a full-tier certification: `check.sh --full` passed on a named main commit,
  that is, a passing `full` workflow run of the commit (the status legend of `docs/roadmap.md`).
- **Proofs:** leanchecker, one process per leaf module of the checked libraries (parents own no
  constants); `lake check` of the default targets, with what they use of the dependencies; check-decls; axiom-audit; and
  the comparator: statement matching, axiom limits, identical reachable constants across exports (tamper
  resistance) and sandboxed replay, by Lean's kernel and, with `--paranoid`, by every external kernel bundled with
  Lean. The comparator is **not a Spec-drift check**: both sides read the same source tree.

## Step 3c: the sorry inventory (report only)

Step 3c is **report only**, not a trust gate. `scripts/sorry-inventory.py` reads `scripts/sorry-inventory.toml`
(or the file given with `--config`): `modules` and `roots`, and the table `mapped` from each sorry owner to its
paper argument or OPEN (empty while the closure has no owner). Names must be fully qualified. A missing or
malformed config, empty/missing roots, stale artifacts, nonexistent mapped names and unmapped direct
`sorryAx` owners report incomplete; no generic `ShapeObligations` result substitutes for an absent
instance assembly. `SpecSurface dependencies` loads private declarations without extension
initializers and exports type/body edges. Cycle-safe reverse reachability lists every
sorry-dependent ancestor **within the configured declaration closure**, not the whole import
closure. One entry represents a direct owning declaration, not each source `sorry` occurrence.
Files are logical paths relative to the owning module's package source root. JSON schema 2
is saved at the printed `check.*/sorry-inventory.json` path under the run directory.
`mapped` means every owner has a `mapped` entry with argument text or OPEN, not that the paper argument is
valid or the proof is finished. Its regression fixtures are gates for the tool's behavior;
inventory findings and runtime errors do not change existing check verdicts.

## The check tools and the vendored copies

EthLib check-decls is CC0-1.0 and SHA-256-pinned by `scripts/vendor.sha256`. Every vendored file is
byte-identical to [ethereum/EthLib](https://github.com/ethereum/EthLib) at
`6390c73ef040311e807b9047d99dca6b1be1c42f`, except three local patches to `scripts/CheckDecls.lean`:

- **Performance:** it computes the in-scope module indices once instead of rebuilding
  `EnvironmentHeader.moduleNames` (an array of every imported module) for each of ~450k constants. Same findings,
  counts and exit codes on every library and on `test_check_decls.sh`; step 3 about 25× faster.
- **The reaches-opaque frontier:** a definition that check-decls does not check (one in a module with a `Proofs` or
  `Exports` component, a `Repr`/`ToString` formatting definition, an `initialize` function) no longer counts as
  having reported the opaque constants it reaches; they are reported at the checked definition that unfolds it.
  Without it, the single `ConsensusLean` scope let a definition in `Main` or an instance reach an opaque unreported
  through such a definition (self-test fixture `CheckFixtures.HiddenOpaque`).
- **`--sorry-ok PREFIX`** (repeatable): a `sorry` finding at a declaration of a module under such a prefix is listed
  (`allowed sorry ...`) instead of failing; every other finding kind is unchanged. check.sh passes the prefixes of
  the `sorry = true` layers; without the option the tool behaves as before.

Hashes: upstream copy `0032a6629a73ac37f49ca52b9bd665f2c6755b6014d629f8775c6f850f273bb2`; with the performance
patch `69b9fe48f5d913031348aa33895155e96236819ba7d86c9e36675a793c1241d6`; with the performance and frontier patches
`03ed87d6cecae9a145ed47e56788978ffbe67a70055c3326f933a6d397edb10a`; with all three
`b941e9baa619e80d954e2cdaf32ba7d5f48a8b29e4c888d3b97a91cee42aa367`; the vendored file, whose comments name the
patches by what they do: `43c1701aa493f339eb590376709b47f65a948bdd6edb430efd86fa87173f1784`.
`scripts/test_check_decls.sh`:
`591a1d993df5dc1a01a9cf645f71cbeffdb7da9fdff9e3ca8f5179f60ead9f25`. `vendor.sha256` also pins fixtures/licence.
check-decls runs imported modules' initializers: a defence against mistakes, not an adversarial checker.

[leanprover-community/axiom-audit](https://github.com/leanprover-community/axiom-audit) v0.1.2
(`46024e005996495c65ef609368e11ab39c4222e3`, Apache-2.0; the tool lean-action's `axiom-audit` input names) is
vendored verbatim as `scripts/AxiomAudit.lean` and `scripts/AxiomAuditMain.lean` (its `Main.lean`), SHA-256-pinned
likewise. Like check-decls it loads `.olean` files with `trustLevel := 1024`: it reads which axioms each declaration
uses, not whether the proofs check, so kernel replay (steps 5, 10, 11) and the grep for `debug.` options (step 7)
cover what it trusts.

`scripts/check-boundaries.py` checks the layer matrix of `scripts/boundaries.toml` on parsed imports
(`lean --deps-json`; the inventory part started as a CC0 port of verified-consensus `check-review-boundary.rb`).
`scripts/check-pins.py` checks provenance. Our `scripts/SpecSurface.lean` loads no extension state and runs no
checked code. Its extension check is a persisted-extension policy, not a source audit: local/non-persisted commands
are visible only through their effect in the snapshot. A grep backstop adds hygiene.

### Rule-leak report

Run `python3 -I scripts/rule-leaks.py` (stdlib only, no build). Use `--json` for structured file lists,
`--list <rule>` for one rule's paths and ambiguous sites, or `--root <checkout>` to scan another revision
with the same `scripts/rule-contracts.toml`. Normal report runs do not gate findings;
`--max-dependencies N` fails when any rule exceeds N direct library dependencies or has an
ambiguous library reference.

Step 0 runs `rule-leaks.py --gate`. For a rule with a `users` list in `rule-contracts.toml`, it fails when a
library file outside the owners and the list opens the rule, and when a listed file no longer does. A new proof
should use the lemmas about the rule instead: for `recordOwn`, `NodeStep` or `LogStep` (`docs/change-a-rule.md`).
Step 0 with `--selftests` or `--full` also runs `rule-leaks.py --selftest` against exact file and gate verdicts in
`scripts/fixtures/rule-leaks/`.

The report counts modules once per column, separating `ConsensusLean` from `ConsensusLeanTest`. It
excludes the rule's defining file, contract files and configured owner files. Body use is a lexical
estimate: `unfold`/`delta` arguments and explicit `simp`/`simpa`/`simp_all`/`dsimp`/`rw`/`rwa`/`simp_rw`
list entries headed by the rule or its equation lemmas (`.eq_def`, `.eq_1`, etc.). Comments, docstrings
and string literals do not count. Simple `namespace`/`open` forms distinguish known homonyms such as
`AC.acProposal` and `Node.acProposal`; unresolved homonyms appear separately, not as definite unfolds.
This is not Lean name resolution: local shadowing, aliases and custom syntax can affect the estimate.
`show`, `change`, and other implicit reductions are not counted.

The headline is the union of modules unfolding the rule and modules directly referencing its
configured contract laws. A module using both counts once. Law references include ordinary terms,
rewrite lists and dot notation; unique lexical name matches are estimates, with the same shadowing
and alias limitations. The law list is explicit in `rule-contracts.toml`, so shared contract files
do not charge all their callers to every rule. Imports, including transitive imports, are not law
uses. The fixtures distinguish a law-only caller, an unfold-and-law caller and an import-only module,
and test the union and budget verdicts.

`Frame.construction` detects explicit `Frame.mk` and named `viableHeads` assignments. Anonymous
`⟨…⟩` constructors cannot reliably be identified as Frames without elaborating their expected type;
they are not counted. This row is a lower bound, not a complete construction census.

## Dependency pins and the v4.35 upgrade audit

The snapshot header includes lakefile `leanOptions` (printing, implicit binders, linters, synthesis depth),
toolchain and dependency revs. Tactics/elaborators run during compilation; replay checks the terms.

The v4.34.1 → v4.35.0 upgrade was audited: 2,535 project constants and their dependency closure were compared.
All 43 changed project and 24 changed dependency constants have kernel-checked equivalence probes,
including the `Decidable` representation change, generated eliminators and `protects`.
A cut-graph traversal covered all 109 one-sided dependencies through proved changed constants; no unresolved
differences remained.

Mathlib `.olean` files fetched by `lake exe cache get` are not rebuilt locally. leanchecker replays the project's
modules only; `lake check` exports the default targets with the constants they use and replays that export, which
re-checks what the project uses of them. A dependency's own lakefile in its pinned, clean checkout is trusted
as upstream content.
