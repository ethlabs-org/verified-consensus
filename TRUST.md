# What you must trust

A proof checked by Lean is only as good as what it is checked against. This file says what you must trust to
believe the certified statements, which files state them, what the automatic checks guarantee, where those checks
stop, and what the model assumes about the world. [`docs/checks.md`](docs/checks.md) has the detail of every check.

## 1. What you trust

- **Lean v4.35.0's kernel**, which checks proofs under exactly the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- **Mathlib and its dependencies** at the exact revisions of `scripts/pins.toml`. Step 0 checks the toolchain, the
  manifest, clean checkouts and Lake's actual resolution. Approved revisions:

  | Package | Revision |
  |---|---|
  | mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
  | plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
  | LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
  | importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
  | proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
  | aesop | `4a174c490d8707121c4a9290800489f105d85e07` |
  | Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
  | batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
  | Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

- **The build.** The lakefile's `leanOptions` are part of the Spec snapshot header. Tactics and elaborators run
  during compilation; kernel replay checks the terms they produce. Mathlib's prebuilt `.olean` files are not
  rebuilt, but `lake check` replays what the project uses of them. A dependency's own lakefile, in its pinned and
  clean checkout, is trusted as upstream content.
- **The trusted files** of §2, read by a person: they state what is claimed.

The check suite itself (`scripts/**`, `.github/**`, the lakefile) is not trusted surface. A change to what a check
checks comes with fixtures that show the new verdicts; a speedup comes with evidence that every fixture verdict is
unchanged.

## 2. The trusted surface

| Part | Paths | Rule |
|---|---|---|
| Trusted layers | `ConsensusLean/{Init,Core,Spec,ToMathlib}`, each as `X.lean` and `X/**`, and `ConsensusLean/ProtocolBlocks/Spec/**` | They import only trusted layers, so their closure holds only trusted modules and the pinned base set; it cannot reach proofs, instances, the solution, tests or fixtures. The files, in reading order: [`docs/definition.md`](docs/definition.md#reading-order-the-trusted-files). |
| Protected layers | `ConsensusLean/Instances/<P>/{Spec,Statements}` (as `X.lean` and `X/**`; today Goldilocks and EpbsGoldilocks), `ConsensusLean/Instances/<P>/AsChainShape.lean`, and `ConsensusLean/Instances/Goldilocks/{NodeAsChainShape,Family}.lean`; for changing validator sets, `ConsensusLean/Spec/Dynamic/**`, `ConsensusLean/Instances/Goldilocks/{TableRule,DynastyRule}/**` and `ConsensusLean/Instances/EpbsGoldilocks/{TableHost,DynastyCorrect}.lean` | Not trusted layers, but on the surface: they import only trusted and protected layers, so the closure of the instance endpoint stays inside the surface. No static module imports one of the files for changing validator sets. |
| Files | `Challenge.lean`, `comparator.json`, `lean-toolchain`, `lake-manifest.json`, `ConsensusLeanTest/ReviewAxioms.lean`, `ConsensusLeanTest/ReviewGuard.lean` | The certified statements, how they are compared, the toolchain and dependency pins, and the statement and axiom pins. |

The list lives in `scripts/boundaries.toml` (`[checks] trusted_paths`); `check-boundaries.py` requires it to cover
every file of a trusted or protected layer. Outside it: the Shape examples (`ConsensusLean/Examples/Shape/`), which no
Challenge statement reaches; the generic statements that no Challenge statement reads (`ConsensusLean/Milestones/`,
below); the Goldilocks milestone statements other than the endpoint, and the instance Spec only
they reach (`ConsensusLean/Instances/Goldilocks/Milestones/`), which are proved lemmas, not certified statements;
the EpbsGoldilocks statements that are not certified (`ConsensusLean/Instances/EpbsGoldilocks/Milestones/`): the economics
claims, which are best effort, proved statements that use the system-level definition, and the older headline with
dynasties; and
`Lemmas/Problem/Derived.lean`, which no trusted statement reads (by a compiled type-closure walk).

Challenge certifies eight statements, the closed statements of the `milestone_statements_modules`:

- Goldilocks with a fixed validator set (`Instances/Goldilocks/Statements/Obligations.lean`): the headline
  `GoldilocksCorrect`, its regimes `GoldilocksRegimesOccur`, and the obligations endpoint `MeetsObligations`, all at every
  vote binding with the stock FG quorum rule. The endpoint includes outage resilience and sleepy safety and liveness as
  shape-claim fields.
- ePBS Goldilocks with a fixed validator set (`Instances/EpbsGoldilocks/Statements/Correct.lean`): `EpbsCorrect` and
  `EpbsRegimesOccur`, for every parameter set with the stock rule. Only the healthy guarantees need
  `3 * ep.fgSlots ≤ ep.timeout`; `2 ≤ ep.fgSlots` is the standing bound of every `EpbsParams`. Liveness is met through
  beacon blocks alone and promises nothing about payloads: it holds even if every payload is withheld. Its import closure is
  `Statements/Protocol`, `Statements/NetService`, `Spec/CallLog` and the rest of the ePBS Spec, all protected.
- `CutShort` (`Spec/Correct.lean`), for every protocol.
- Both protocols while the validator set changes by dynasties: `GoldilocksDynamicCorrect`
  (`Instances/Goldilocks/DynastyRule/Dynamic.lean`) and `EpbsDynamicCorrect`
  (`Instances/EpbsGoldilocks/DynastyCorrect.lean`). They use the generic guarantees of `Spec/Dynamic/Correct.lean`, which
  read a protocol only through the validator sets that it shows (`SetView`). Lean cannot check that a protocol shows its
  sets truthfully, so a reader checks the one view that both protocols use, `Instances/Goldilocks/TableRule/View.lean`.
  Of the ePBS statement, only the healthy guarantees and the examples of changes need `3 * ep.fgSlots ≤ ep.timeout`.

A reviewer of a fixed validator set reads none of the files for changing sets, and no static module may import them. Only
`Challenge`, which states all certified theorems, `Solution`, which proves them, and the tests import both kinds. The text
of the two statements about a changing set has been reviewed by Claude models only; the fixed-set statements also by a
model of another vendor.

An older form of the same two results, `GoldilocksDynastyCorrect` and `EpbsDynastyCorrect`, is written around a Goldilocks
node and says a few things more about blocks. It lies in the untrusted `Milestones` folders of the two instances and is
proved but not certified: check.sh step 3b gates its axioms.

**`MeetsObligations` alone does not say that Goldilocks is correct.** That a protocol meeting the obligations is correct, in
the older system-level sense of `CorrectProtocol`, is the generic statement `ObligationsSufficient`, which is proved and
pinned but not certified. `GoldilocksCorrect` states correctness directly, and the comparator checks its whole proof, so a
reader of it needs to check neither statement.

`ConsensusLean/Milestones/Review.lean` holds `ObligationsSufficient` and four more generic review statements: its form on a
class of runs `ObligationsSufficientOn` (at constant faults, the static adversary at full strength), `RegimesRealizable`,
`LogFaithful` and `HeldIffServed`. They and the definitions that only they read are not trusted surface: no snapshot holds
their text, and a change needs no read-back. `Solution` proves them, but they are not comparator roots. The module holds statements
only: `ReviewGuard.checkComplete` requires every non-proof constant (generated matchers exempt) to have a review pair, and
`ConsensusLeanTest/ReviewAxioms.lean` compiles alpha-equality, binder-kind and axiom pins.

**Reading the protected files.** The trusted layers have their order in `docs/definition.md`. For the protected
files, read each surface on its own, in this order:

1. Goldilocks (certified): `Instances/Goldilocks/Spec/{Common,FG,Frame,AC,Node,Run}`, then
   `Spec/Engine/{VoteBinding,Wire,Adapter,Node}` for who signs votes, the messages and the steps that the engine runs,
   then `Family.lean`, the protocol the headline is about,
   then `Statements/Obligations.lean`.
   The certified endpoint `MeetsObligations` also reads the compiled shape: `NodeAsChainShape.lean`, then
   `AsChainShape.lean`.
2. EpbsGoldilocks (certified; it reuses the Goldilocks node Spec of step 1, so a change there also reaches it):
   `Instances/EpbsGoldilocks/Spec/{CallLog,Ballots,AC,ForkChoice,Confirmation,Settlement,Reads,Family}`, then
   `Statements/{Protocol,NetService,Correct}`.
3. Changing validator sets (certified; skip this step if you need only a fixed set): `Spec/Dynamic/{Set,Correct}`,
   then `Instances/Goldilocks/TableRule/{Spec,Node,View,Host}` and `Instances/Goldilocks/DynastyRule/{Spec,Dynamic}`, and
   for ePBS `Instances/EpbsGoldilocks/{TableHost,DynastyCorrect}`. The Goldilocks files read, besides each other, only
   trusted files and the static files of step 1; the ePBS files also read the static files of step 2.

Each surface has its own snapshot file, `scripts/instance-spec-snapshot/<surface>.txt` (`goldilocks`, `epbs`,
`dynasties`, `epbs-dynasties`; a layer's `surface` in `scripts/boundaries.toml`), whose section headers name the module, so a reviewer of
one surface reads only its own diff; `scripts/check.sh --update-snapshot` regenerates them.

**Changes are recorded, not gated.** Every non-merge commit that touches a trusted path carries a line
`Trusted-surface: <what changes and why>`; `scripts/review-boundary.sh` (self-tested on throwaway repositories)
fails a change without it, reading the lists at HEAD and at the base as literal paths, united. So
`git log --grep='^Trusted-surface:'` lists every change. A commit that changes a statement or spec file (`[checks]
readback_paths` in `scripts/boundaries.toml`: the trusted Spec and `Challenge.lean`, each instance's
Spec, Statements and AsChainShape files) must also carry a line `Fidelity read-back: PASS`, or the review boundary
fails. In CI the review boundary also writes each such
commit's trusted paths, the protected surfaces whose snapshots it changes, and its Trusted-surface line to the
summary of the `check` run, so the check run of every
push and pull request records them. The record covers the listed files' text, not everything
they import, and it records changes; it does not approve them. Reading the snapshot diff is part of making a Spec
change; the comparator cannot replace that reading.

## 3. What the checks guarantee

| Risk | Check (step of `scripts/check.sh`) | What it guarantees |
|---|---|---|
| Spec drift | Spec snapshot diff (4) | Every Spec-owned constant (readable text and structural hashes) equals `scripts/spec-snapshot.txt`; a change fails until the snapshot is regenerated and its diff committed. |
| Protected-surface drift | protected snapshot diff (4) | The same for every protected module, against its surface's file `scripts/instance-spec-snapshot/<surface>.txt` (`goldilocks`, `epbs`, `dynasties`, `epbs-dynasties`; `check-boundaries.py --inventory-out` lists the modules and their surfaces). |
| Dependency drift | pins (0) | Exact toolchain, manifest and revisions, clean checkouts, Lake's resolution. The v4.35.0 upgrade was also audited constant by constant (`docs/checks.md`). |
| Unfinished proofs, extra axioms | check-decls (3), axiom audit (3b), grep (7) | No `sorry` and no extra axiom: every declaration of the library, of `Solution` and of the tests uses only the three standard axioms; no proof `example`s. |
| Invalid proofs | leanchecker (5), `lake check` (10), comparator (11) | Kernel replay of every leaf module; the default targets exported and replayed with what they use of the dependencies; `Solution` against `Challenge` replayed by Lean's kernel and, with `--paranoid`, by every external kernel bundled with Lean. |
| Wrong statements proved | review pins (6), comparator config (9), comparator (11) | The review statements are alpha-equal to their source theorems with exact axiom lists; `Solution` proves exactly the statements of `Challenge`, built from Spec alone, with identical reachable constants in both exports. |
| Layering | `check-boundaries.py` (2) | The import matrix of `scripts/boundaries.toml`, its exceptions and the static reuse API (`[[reuse]]`: exact untrusted, unprotected static modules, per area, and the dynasty module prefixes that may import them; every consumer prefix lies under an `[[independence]]` exclude prefix and no listed module under one); the trusted closure contains only trusted modules. |
| Static independence | `check-boundaries.py` (2) | Whatever the matrix, its exceptions and the static reuse API allow, the whole import closure of every `ConsensusLean` module outside the dynasty families and of the trusted layers holds no dynasty module (`Solution` is no library module: it collects the certified theorems of both kinds); that of the static Goldilocks surface and of the trusted layers holds no `Instances/EpbsGoldilocks` module either. The families are the `exclude` list of the entry "static" in `scripts/boundaries.toml`; a new directory needs no entry to be checked. A new module that is about dynasties but imports no listed family is not recognised as one. |
| Cited names | docs (12) | Every `Consensus.…` name in the pages of `doc_name_files` (`scripts/boundaries.toml`: the roadmap and the mapping pages) exists; the trusted-file list of `docs/definition.md` is complete. |
| Unrecorded trusted change | `review-boundary.sh` | Every non-merge commit touching a trusted path carries its `Trusted-surface:` line. |

Goldilocks restart is covered by the protected-surface snapshot and the Lean build and axiom audit of its
regression theorems. No source-migration helper is part of that assurance.

CI is GitHub Actions: `check` runs the fast mode on every pull request and every push to `main`; `full` runs
everything (kernel replay, `lake check`, the paranoid comparator) nightly, on milestone and release tags and on
demand. A pull request runs on the `pull_request` event with a read-only token and no secrets, so the scripts of a
head can change nothing but its own check result. Full CI rejects any skipped step and a dirty tree. "Certified"
means a passing `full` run of a named main commit. `check` also checks commit email addresses against a public
allowlist: a privacy check, not a trust check.

## 4. Known limits

- A proof-only edit that adds a non-`Prop` auxiliary (a `match_N` definition) inside a theorem's proof still changes
  the snapshot.
- The protected snapshot does not cover the trusted files outside the default library (`ReviewAxioms`,
  `ReviewGuard`: step 6), `Challenge.lean` (step 9), the extension and theorem policies (trusted layers only) or the
  non-Lean trusted files.
- The comparator is not a Spec-drift check: both sides read the same source tree.
- Without bubblewrap, `lake check` and the comparator are skipped and listed as CI-only; that is not a passing
  full result. A proof change merged after a green fast run is replayed by the kernel at the latest the next night.
- axiom-audit's shared memo can under-count inside an inductive cycle when the declaration that uses the axiom
  directly is not audited; check-decls still fails a direct `sorry`.
- check-decls and axiom-audit load `.olean` files at `trustLevel := 1024` and check-decls runs imported modules'
  initializers: a defence against mistakes, not an adversarial checker. Kernel replay and the grep for `debug.`
  options cover what they trust.
- `SpecSurface`'s extension check is a persisted-extension policy, not a source audit: local commands are visible
  only through their effect in the snapshot.
- Step 3c (the sorry inventory) is a report, not a gate: "mapped" means a paper argument is recorded, not that it
  is valid or the proof finished.

## 5. Assumed, not proved

Model adequacy assumes one-key-per-validator PKI, an exact check of who is selected for a role, the stated delivery
service (including forwarded adversarial objects and persistent transaction inboxes), known Δ and unit ticks,
restart/tick/delivery event order and restarts at wakes.
A node discards an arriving object if any signature in it is by a key not selected for its role (`Run.accepts`). No
statement covers a deployment in which this check can fail.
Unforgeable signatures and collision resistance are not assumed by the certified statements about single runs, those about a changing validator set included: each guarantee
names the forgery (`Run.Forgery`) or the collision (`Run.HashCollision`) that lifts it. The endpoint `MeetsObligations`
is about runs without a forged signature.

A signature covers the whole object, including everything attached to it: every delivered object whose signer is still
honest equals one that signer released earlier, with the same attachments in the same order, or it is a forgery
(`Run.Forged`). When
the network owes a delivery, one deadline covers the whole object, with no limit on its size or on what it carries
(`Obj.carried`): under partial synchrony, an honest sender's message is held strictly within `ΔAC` after the later of
the GST and the start of the service, by every honest node awake throughout (`CommLog.Delivers`, `CommLog.PSync`). Slow
messages, here the FG attestation objects, are owed only in the healthy regime, within `slowDelay·ΔAC`
(`CommLog.SlowWithin`). Both certified protocols use this. An ePBS node's votes and builder envelopes
carry nothing; its proposals carry exactly the parent's binding envelope (for a FULL binding), the objects of their
attestations, the external bid and the HEAD votes their payment evidence names (`Wire.carried` in
`EpbsGoldilocks/Spec/Family.lean`). In both protocols, the wrapper that forwards a block contains the sender's own wrapper
of the parent, and so on back to the child of genesis (`queueAccepted`). So the theorems do not cover fetching missing
ancestors or evidence, or an honest vote that arrives before what it carries.

All-knowing adversary whose set of compromised validators grows (`EnvPoint.faultyAt`, monotone): a compromise is
immediate and permanent, with the ordinary signing key (no forward-secure keys, no corruption delay); it takes
effect before every event of its time; an honest release keeps its provenance after its signer is compromised.
Every lawful trace is quantified, so adaptive scheduling and corruption are covered; no probabilistic or
computational adversary is modelled. The Goldilocks claims are certified under this growing adversary; the
constant-fault endpoint and headline are corollaries. Per instance the reviewer binds outputs to user reads,
`conflicts` to the enforced slashing rule, and numbers to the intended values, the committee size
included: each regime assumes its fault or participation bound inside every nonempty participation committee it covers,
however small, so a one-member committee is a trusted party
([`docs/definition.md`](docs/definition.md#committees-participationrole-and-signing-roles-act)).

## 6. Out of scope

Streamlet/Tendermint are Shape examples (values, not protocol
proofs, and not on the trusted surface), and Tendermint's pointwise `notReadyAtMost` is a placeholder. Arbitrary L0
`CorrectProtocol` systems trust their abstraction; only `sysOf` binds the distributed model. See
[`docs/definition.md`](docs/definition.md#scope): one GST/outage, full-participation healthy runs, equal weights,
fixed Δ, bounded latency, no adaptive/probabilistic/PoW model, non-validator readers, responsiveness, transaction
validity/fees/capacity/chain quality, public schedules or partitioned-committee premise; run-wide collision escape
and same-run accountability. Sleepy liveness is mandatory for stable, final accountability is mandatory, and no
separate network knowledge-of-equivocation service is modelled. No concrete protocol correctness follows from values
alone.
