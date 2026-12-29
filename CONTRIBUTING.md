# Contributing

How to add statements and proofs. To change a protocol rule, start with `docs/change-a-rule.md`; to add a
protocol or a variant, with `docs/new-protocol.md`. The working rules (branches, checks, landing, commit messages)
are in `AGENTS.md` and apply to everyone. The proofs are in two parts, the library (`ConsensusLean/`) and the layered model
(`layers/`); "Proofs" below says which part a new proof belongs to. The layout and its import rules are in `docs/layout.md` and
`scripts/boundaries.toml`; what is trusted is in `TRUST.md`; the reasons behind the design are in
`docs/decisions.md`.

## Contributing a change

- **Branch** `work/<task>` and run `RUN_DIR="$(mktemp -d)" scripts/check-changed.sh` before you commit. While you work, build
  the layers and the certified theorems too if your change can reach them: `lake build ConsensusLean ConsensusLeanLayers
  Solution`. `lake build` alone builds only the library.
- **Land** it yourself with `scripts/push-main.sh` (it runs the checks; you need the toolchain and memory for the
  build), or open a pull request into `main`: the `check` workflow (GitHub Actions) checks it, and after a green
  check on the exact head it is merged with `gh pr merge --rebase --match-head-commit <sha>`. Whoever turns
  `main` red reverts at once.
- **A statement you believe is false:** open an issue with the "Statement believed false" template and stop.

## Statements

A milestone statement is a `Prop` in `ConsensusLean/Milestones/<M>.lean` (generic) or
`ConsensusLean/Instances/<P>/Statements/<M>.lean` (instance, with one bundled parameter structure). It imports
only `Spec` (an instance's also its own `Spec`; `scripts/boundaries.toml` is authoritative), so nothing proof-side changes
how it elaborates. Only what a reader must judge is in the instance `Statements/` folders: the Challenge statements, the
definitions they use, and the headline of a protocol that is not certified yet (`docs/decisions.md` §"Trusted surface and
Challenge scope"). A statement that is only a means to a headline is in the untrusted
`ConsensusLean/Instances/<P>/Milestones/Statements/<M>.lean`, or in `ConsensusLean/ProtocolBlocks/Milestones/Statements/`
if both protocols share it, under the same import rule (plus the Milestones vocabulary). It is proved by its
`Proofs/<M>/Main.lean` and pinned by `ConsensusLeanTest/MilestoneAxioms.lean`. Write it at full strength: never a weaker version to be strengthened later.

Each statement comes with:

1. **A mapping entry** in `docs/goldilocks-mapping.md`, `docs/epbs-goldilocks-mapping.md` or the page of your protocol: reference →
   definition → milestone → Lean name, plus what the model leaves out. Write every Lean name fully qualified and
   list it in `ConsensusLeanTest/Index.lean` (``` example := ``Name ```): check.sh step 12 checks every
   `Consensus.`-prefixed token of the file, prose or code, so a rename fails the build. Only declarations can be
   cited this way: name a namespace without the prefix (the `Shape` namespace).
2. **A fidelity read-back** (before the statement lands, recorded as `Fidelity read-back: PASS` in the commit; a
   statement in a `Milestones` folder is not trusted and needs no recorded read-back):
   the Lean read back into prose (best by a reader who did not write the statement) and compared with the
   reference. Check quantifier order, strict versus non-strict bounds, and empty inputs
   (no validators, empty windows, zero thresholds).
3. **Witnesses** for a certified statement, in `ConsensusLeanTest/`, each labelled by kind: (a) the hypotheses
   are jointly satisfiable; (b) an existential reachability example (e.g. one finalizing run with an admissible
   adversary); (c) only when a threshold is claimed to be necessary, a counterexample just beyond it. One witness does not
   show progress against every adversary. A statement that is proved but not certified needs none: mark it "proved, no
   example" in the mapping.
4. **For the first slice of an instance, one finite model** that states every bound (validators, slots,
   messages, history, scheduler) and what is checked (bounded safety, reachability or bounded liveness), checked
   by exhaustive `decide`. Random testing (Plausible) is not a model check.

Statements land as labelled trusted-surface commits (a `Trusted-surface:` line; `AGENTS.md`, "Trusted surface"),
before proofs start. A commit that changes a statement and its proof together says so.

## Proofs

**Where a proof goes.** Put it in the library if it is about a rule, one step of a node, messages, or something that holds on
every run. Put it in the layered model if it is an argument over several slots, such as why the chain is safe or recovers.
There it is made on paper, once for the protocols that share the rule, and `Slots/` links it to the engine. The certified theorems
about both protocols come from there (`layers/ConsensusLeanLayers/Slots/Certified.lean`, `CertifiedOccurs.lean`,
`CertifiedDynamic.lean`). Nothing in `ConsensusLean/` may import the layers; `Solution` and the tests may.

**In the layers,** `layers/DESIGN.md` has the design and its rules. In short: a paper level is a list of rules and its claims,
and says so in its first lines. An obligation is a named proposition in its own file, and proofs import statements only.
A change of `Generic/` has to work for Goldilocks, Simplex and the longest chain. There are no `Milestones` folders and no
mapping entries: the notes `layers/{TODAY,CERTIFIED,CERTIFIED-EPBS}.md` say what stands for what.

**In the library:**

- A milestone's proofs live in `ConsensusLean/Proofs/<M>/` (or `Instances/<P>/Proofs/<M>/`) and end in
  `Main.lean`, which proves the statement. Files import downward and siblings of the same milestone; a helper
  two files share moves to `Lemmas/`.
- If milestone M needs N, M's `Main` proves `Stmt_N → Stmt_M` and imports `Statements.N`, not N's proofs.
  The top-level `Main`, or for an instance the `Main` of its last milestone, composes them. Chains inside a milestone are fine.

**In both:**

- No `sorry` and no axiom on `main`, anywhere in the library, the layers, `Solution` or the tests (check.sh step 3b). An
  unfinished proof stays on its work branch.
- Files stay under 1,500 lines (Mathlib's soft bound, `linter.style.longFile`); an exception is a
  `set_option linter.style.longFile N` with a comment giving the reason.
- Heartbeats: the defaults. Profile before raising them; a raise is a scoped `set_option maxHeartbeats N in`
  with a comment.
- Once a proof works, make it short: `simp only [...]` for intermediate steps, plain `simp` only to close a
  goal; no `unfold`/`change` through another module's definition (use its characterising lemmas, `AGENTS.md`
  "Visibility").

## Style

- **Naming and docstrings:** Mathlib's conventions: theorems in `snake_case`, named after their conclusion;
  types and `Prop`s in `UpperCamelCase`; other terms in `lowerCamelCase`. Every file starts with a module docstring
  (`/-! # Title … -/`). Every definition and statement in Spec and Statements has a docstring that says what it
  means, not how it is proved.
- **Attributes:** global attributes (`@[simp]`, `instance`, `@[ext]`, priorities) live in Spec or Lemmas. Proof files use `local`/`scoped` attributes or `simp [h]`. `attribute [simp] x in` is global: do
  not use it in proof files.
- **Typeclass assumptions:** minimal, on each declaration; no blanket section `variable`s that every declaration
  inherits.
- **Generic proofs never unfold instance definitions**; the import matrix makes this structural.
- **`ConsensusLean/ToMathlib/`**, a folder with no file yet, is for general lemmas staged for upstreaming; files there
  import only Mathlib.

## Upgrades

A toolchain or Mathlib bump changes `lean-toolchain`, the Mathlib `rev` in `lakefile.toml`,
`lake-manifest.json`, `scripts/pins.toml` and the table in `TRUST.md`, in one landing. The toolchain
and manifest are on the trusted surface, so a bump's commits carry a `Trusted-surface:` line. A bump runs the full
tier before merge (cold build, rebuild canary, replay, `lake check`, paranoid comparator):
`gh workflow run full.yml --ref <branch>` and verify that the run passed (`docs/checks.md` §"CI").

## License

Apache-2.0 (`LICENSE`), as the Verified-zkEVM Lean libraries (ArkLib, CompPoly, VCVio) and Mathlib, CSLib, FLT
and Carleson. Vendored copies keep their own licences (`scripts/LICENSE.EthLib`, `scripts/LICENSE.axiom-audit`).
