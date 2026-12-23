# Roadmap

Milestones, their statements, the Lean names and their status: this file says what exists. Every Lean name
here is fully qualified (namespace `Consensus`) and must be listed in `ConsensusLeanTest/Index.lean`, whose build checks that it exists (check.sh step 12), so a
rename or removal fails until this file is updated.

Status: **proved in Solution** (proved; in the closure of `Solution`, so axiom-audited on every checked head and replayed
nightly: leanchecker on every leaf module, the comparator on `Solution`), **proved**, **stated** (statement written,
proof open), **planned**. **Certified** is reserved for a full-tier certification: `check.sh --full` passed on a
named main commit, that is, a passing `full` workflow run of that commit.

## Generic contract

The review statements (`ConsensusLean/Milestones/Review.lean`, pinned but not trusted surface) and the milestones that
prove them. `Solution.lean` proves each statement by the milestone theorem whose type it is.

| Milestone (`ConsensusLean/Proofs/`) | Statement | Milestone theorem | Solution | Status |
|---|---|---|---|---|
| `Behaviour` (L2 ⇒ L0: shape claims give the behaviour; composed in `ConsensusLean/Main.lean`) | `Consensus.Review.ObligationsSufficient` | `Consensus.Shape.ShapeObligations.correct` (from `Consensus.Shape.refinement`) | `Consensus.Review.obligationsSufficient` | proved in Solution |
| `Behaviour` on a class of runs, with unrestricted adequacy and realizability | `Consensus.Review.ObligationsSufficientOn` | `Consensus.Shape.ShapeObligationsOn.correct` | `Consensus.Review.obligationsSufficientOn` | proved in Solution |
| `RegimesRealizable` (active witnesses for admissible, tolerant contracts) | `Consensus.Review.RegimesRealizable` | `Consensus.Shape.regimes_realizable` | `Consensus.Review.regimesRealizable` | proved in Solution |
| `Faithful` (L1: the log is the engine's communication) | `Consensus.Review.LogFaithful` | `Consensus.Model.sysOf_log_faithful` | `Consensus.Review.logFaithful` | proved in Solution |
| `Faithful` (L1: holding is being served) | `Consensus.Review.HeldIffServed` | `Consensus.Model.Run.held_iff_served` | `Consensus.Review.heldIffServed` | proved in Solution |

Corollary outside the trusted surface: `Consensus.Shape.ShapeObligations.activeService` (proved).

## Goldilocks

Mapping from the Goldilocks references to the Lean names: `docs/goldilocks-mapping.md`.

**Growing faults.** The generic roots and the Goldilocks roots cover nondecreasing compromised sets.
The Goldilocks roots are `Consensus.Goldilocks.MeetsObligations`, proved by
`Consensus.Goldilocks.Growing.meets_obligations` and exported as `Consensus.Goldilocks.meetsObligations`, and
`Consensus.Goldilocks.GoldilocksCorrect`, proved as `Consensus.Goldilocks.goldilocksCorrect`.

The compiled Goldilocks counterexample to proposer `hold = 0` is the rejection test
`ConsensusLeanTest/Goldilocks/Regimes/ProposerHold.lean`. The hold is a parameter of the L2
progress contract. The test refutes the `sleepyLive` field of `ShapeClaimsAt` at hold `0`, and
makes no claim that `GoldilocksCorrect` fails at hold `0`. The refuting run has growing faults;
key `2`'s read on it is computed on the run's retained constant-fault run (`Model.Run.retain`),
so the test does not wait for the dynamic sleepy invariant.
The constant-fault controls reject a proposer compromised within its hold window and reduce
arbitrary holds to the original recurrence on constant faults. That `hold = 1` suffices is part of
the certified endpoint `Consensus.Goldilocks.MeetsObligations`.

| Step | Lean names | Status |
|---|---|---|
| Proposer hold-zero counterexample (`ProposerHold.lean`), the prerequisite of the swap | `Consensus.Goldilocks.Test.ProposerHold.sleepyLive_hold_zero_false`, `Consensus.Goldilocks.Test.ProposerHold.claims_hold_zero_false`, `Consensus.Goldilocks.Test.ProposerHold.obligations_hold_zero_false` | done: the three theorems refute the `sleepyLive` field of `ShapeClaimsAt` at hold `0` (no claim that `GoldilocksCorrect` fails at hold `0`), on a growing-fault run, with the read computed on its retained constant-fault run; the control `run_not_prog_hold_one` shows the run fails the hold-`1` recurrence |
| Dynamic certification swap: the growing-fault endpoint and headline are the Challenge roots | `Consensus.Goldilocks.meetsObligations`, `Consensus.Goldilocks.goldilocksCorrect` | done; certified (full tier PASSED on main 921ff811a4a475ff614e14adace3907540d6e981); commits after it are not covered |
| Pre-foundation baseline: pinned numbers and the properties sheet | — | archived ([`archive/consensus-lean-baseline`](https://github.com/ethlabs-org/verified-consensus/tree/79cdddc8e8e4c981211076da0ab1e7ee0bac1a25/archive/consensus-lean-baseline) at `79cdddc8`); no live statement depends on it |
| First slice: Goldilocks Spec, `AsChainShape.lean`, `Statements/<M₁>`, witnesses, finite model; then a proof pilot | — | done: the Spec, `AsChainShape.lean`, the milestone statements and their witnesses exist, and the milestones are proved (the obligations endpoint in Solution, the others as lemmas: `docs/decisions.md` §"Trusted surface and Challenge scope") |
| Certification: `Challenge`/`Solution` entries (`milestone_statements_modules` in `scripts/boundaries.toml`), kernel replay and comparator; at that record Challenge certified the four review statements, the obligations endpoint and the headline `GoldilocksCorrect` only (the current scope is below), and the other milestones are proved lemmas (`docs/decisions.md` §"Trusted surface and Challenge scope") | — | certified (full tier PASSED on main b75cd7c586bcdb708d0c94e125307cf32edf051d, 1351 s, zero skips: cold build, every-leaf kernel replay, `lake check`, `lake comparator --paranoid` and the rebuild canary, each with its controls); commits after it are not covered |
| Constant-fault obligations endpoint and headline: the stock Goldilocks family on the runs whose faults do not grow, at `goldilocksContract` and `contract_coefficients` | — | removed: no longer a Challenge root after the swap, then an untrusted corollary of the growing-fault pair that nothing used. Earlier static endpoint certified on main 2a9b34a11bb9f754a5526593fab6d72366c325a7 and re-certified on ebb2f2ec2783911997e7f4945684f54382690ea6, c361faa46d43bdbdbd6cca76f301e374bb8236ef and b75cd7c586bcdb708d0c94e125307cf32edf051d; these records do not certify the growing-fault migration |
| Healing, the run bundle (`Milestones/Statements/Healing/Run`): HR.1–HR.4, H.2 on the run, H.3 FG non-interference and H.4 | — | retired with its proofs and witnesses |
| Healing, the phase service: HS.1–HS.4, their bundle, and HS.5's consumption step | — | retired with the static proofs, witnesses and phase-case vocabulary; `EntryOf` remains for FG entry service |
| Healing, outcome service (`Milestones/Statements/Healing/Outcome`): C1.2 AC outcome service for honest entries | — | retired (owner decision): the static statement (`Compose.OutcomeService`, with `RunEntry` and `EarlyOutcome`), its proof (`Lemmas/Healing/Recovery/Reports`), pin and witness (`Runs/TwoValidator/GoodWindow`) are removed; the growing-fault C1.2 was retired unproved before it. The building blocks in `Lemmas/Healing/Outcome` that the growing proofs read stay |
| Healing, recovery (`Milestones/Statements/Healing/Recovery`): node O.1 pattern recovery, C1.3 recurring finalizing coverage and HR.5 cache acceptance after the reset | — | retired (owner decision): the statements, the bundle (`RecoveryStatements`, `Proofs/Healing/Main`), `Lemmas/Healing/Recovery`, their pins and witness (`Healing/Recovery`, the tick run's pattern premises) are removed. HR.5's guarantee is G1.9 (b) under growing faults (next row); its FG lemma `accepted_finality_cached` stays, in `Lemmas/Healing/Retention/AcceptedFinality` |
| Healing, cache acceptance under growing faults (`Milestones/Statements/Healing/Growing/Run`): G1.9 (b), the growing form of HR.5, with the fault bound counted at the accepting cut, from any starts. `Lemmas/Growing/Healing/CacheAcceptance`, by the prefix through the cut (`GoldilocksRun.upTo`, `NoCollRun.upTo`) and the FG lemma `accepted_finality_cached` | `Consensus.Goldilocks.Healing.Growing.CacheAcceptance`, `Consensus.Goldilocks.Healing.Growing.cache_acceptance` | proved (standard axioms) |
| Common (`Lemmas/Common/Claims`, outside the trusted surface): F.2 tree mathematics, F.3 digests, slot arithmetic | `Consensus.Goldilocks.CommonStatements`, `Consensus.Goldilocks.common_statements` | proved (`Lemmas/Common/StatementsBundle`, 357c9f29; standard axioms): `Anc.antisymm`, `Anc.total`, `deepest_common_ancestor`, `digest_determines_block` (F.3, with valid roots and equal proposers) and `slotOf_spec`; not imported by `Solution` |
| Frame (`Lemmas/AC/FrameClaims`, outside the trusted surface): G0.3/G0.4 frame facts and sequence vocabulary | `Consensus.Goldilocks.FrameStatements`, `Consensus.Goldilocks.frame_statements` | proved (`Lemmas/AC/FrameStatements`, 60e5bf96; standard axioms); not imported by `Solution`; retention is also exercised on a witness (`ConsensusLeanTest/Goldilocks/Frame/Statements`) |
| Simulation interface (`Lemmas/Simulation/Interface`, outside the trusted surface and `Challenge`): simulation, reads, `NoColl` transport, `conflicts`, evidence, finalized accountability | — | retired: the stock bundle `simulation_statements`, its structure and the stock simulation, `NoColl` transport, evidence and finalized-accountability statements with their proofs are removed (none was in the closure of `Solution`); reads (`readIsOut`) and `conflicts` (`conflicts_iff`) stay, and the growing-fault forms are proved in `Lemmas/Growing/Simulation` (`Consensus.Goldilocks.Simulation.simTraceAt_simulates`, `Consensus.Goldilocks.Simulation.noCollRun_simTraceAt`, `Consensus.Goldilocks.Simulation.held_att_in_view_at`, `Consensus.Goldilocks.Simulation.final_accountable_at`) |
| Healing, AC level (`Milestones/Statements/Healing/AC`): H.1 standalone AC healing and its corollary (also at `t_p ≥ ḡ + (8k + 4)Δ`), H.2 AC inclusion and H.2 on the run, static and under growing faults | — | removed: standalone H.1/H.2 and H.2 (run) are not retained Lean Results; their vocabulary and support needed by retained results or downstream consumers remain. The statements, their closed forms, bundle, pins and witnesses, and their static proofs, are deleted; `Milestones/Statements/Healing/AC` keeps the healing vocabulary that other statements read, and the population-committee `…U` lemmas that the downstream consumer reads stay in `Lemmas/Healing/AC` |
| Late release of signed FG attestations: a per-validator release schedule, a queue of held attestations that never delays AC votes, and a release gap `R` in the contract charged in the final anchor spacing `⌈(6 + F + R + G)/4⌉` (`docs/decisions.md` §"The node as a chain shape") | — | covered by the certified endpoint `Consensus.Goldilocks.MeetsObligations`, whose contract assumptions carry the release gap (`releaseGap`, `release_liveness`); no separate statement |
| Deep FG sources: the switch `deepDepth` (off by default) lets `ac_to_fg` fall back to a deep candidate when it has no fast-lock candidate (`fgSource`); A1.5 source age gains the deep arm; the contract requires `deep_final` and admits the outer gaps `DeepAdmits` (`docs/decisions.md` §"Contract numbers") | `Consensus.Goldilocks.AC.Growing.SourceAge`, `Consensus.Goldilocks.ContractAssumptions`, `Consensus.Goldilocks.meetsObligations`, `Consensus.Goldilocks.goldilocksCorrect` | proved (standard axioms); the endpoint and headlines, proved in Solution, hold for each `S` with the stock quorum rule and each `A` satisfying `deep_final`, at every admitted index |
| Continuation after healing (`Milestones/Statements/Continuation`, untrusted side property, not part of correctness): on a run healthy from GST up to a hand-over time `T` at or after the heal point and only sleepy afterwards, with fewer than `α·n` convicted by any two honest views and slow messages owed only up to `T`, the available and stable outputs are ready-reader safe from the heal point, given the leader pattern from `ready` to the heal point, and transaction-live with the healed latency, given it from `ready` to the horizon. Among at least five validators such runs exist for every delay greater than 1 and every nonnegative GST, both with an honest validator asleep at every time after `T` and with at least `β·n` validators compromised after `T`. With deep sources on (`deepDepth = some D`) the rows hold only at the admitted gaps and for assumptions satisfying `deep_final` | `Consensus.Goldilocks.GoldilocksContinues`, `Consensus.Goldilocks.GoldilocksHandoverOccurs`, `Consensus.Goldilocks.goldilocks_continues`, `Consensus.Goldilocks.goldilocks_handover_occurs` | proved (standard axioms; lemma, not certified; pinned by `ConsensusLeanTest/MilestoneAxioms`) |

**Current Challenge scope.** `Challenge.lean` and `comparator.json` hold eight statements: the headlines
`Consensus.Goldilocks.GoldilocksCorrect` and `Consensus.EpbsGoldilocks.EpbsCorrect`, their regimes
`Consensus.Goldilocks.GoldilocksRegimesOccur` and `Consensus.EpbsGoldilocks.EpbsRegimesOccur`, `Consensus.CutShort`, the
obligations endpoint `Consensus.Goldilocks.MeetsObligations`, which includes the outage and sleepy shape claims at every
vote binding, with the stock quorum rule, and, for a validator set that changes by dynasties,
`Consensus.Goldilocks.GoldilocksDynamicCorrect` and `Consensus.EpbsGoldilocks.EpbsDynamicCorrect`. An older form of the last
two, `Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect` and `Consensus.EpbsGoldilocks.EpbsDynastyCorrect`, is proved in
the library but not certified.

**Committee scope.** The Goldilocks family is stated at every vote binding (`docs/decisions.md` §"Committee
modelling"); the certified endpoint and headline forms cover every binding. The HS shared premises
`Consensus.Goldilocks.Healing.HSShared` are stated at a slot dictionary `K` (its committee facts and
CS2 after the slot of `ḡ`); the healing statements over them (HR.3, HR.4, HS.1–HS.4) are retired
(owner decision).

## ePBS Goldilocks

Mapping from the ePBS Goldilocks claims to the Lean names: `docs/epbs-goldilocks-mapping.md`.

| Milestone | Statement | Milestone theorem | Status |
|---|---|---|---|
| G4(a) correctness, with the network service premise proved from the run model (`Consensus.EpbsGoldilocks.regimeService_of_valid`: the healthy, sleepy, outage and admission fields), plus the guarantees on every run and the sleepy ones at any timeout | `Consensus.EpbsGoldilocks.EpbsGoldilocksCorrect`, `Consensus.EpbsGoldilocks.EpbsCorrect` | `Consensus.EpbsGoldilocks.Correct.correct_of_valid`, `Consensus.EpbsGoldilocks.epbsCorrect` | proved (standard axioms); certified in `Solution` (`Challenge.lean`, `comparator.json`) |
| G4(b) the four reads of an honest proposal: the regular and optimistic beacon reads, the optimistic FULL read and the regular FULL read | `Consensus.EpbsGoldilocks.HonestProposalIncludedConfirmed` | `Consensus.EpbsGoldilocks.honestProposalIncludedConfirmed` | proved (standard axioms) |
| G4(c) G4(a), G4(b) and payment non-interference, with no PTC participation floor | `Consensus.EpbsGoldilocks.OracleBoundedPtcImmunity` | `Consensus.EpbsGoldilocks.oracleBoundedPtcImmunity` | proved (standard axioms) |
| Continuation after healing (`Milestones/Statements/Continuation`, untrusted side property, not part of correctness): the Goldilocks row above for ePBS, for every parameter set with the stock quorum rule whose timeout is at least three times the FG slots, with no premise on builders or on the payload timeliness committee; the hand-over regime occurs among at least five validators, at any timeout | `Consensus.EpbsGoldilocks.EpbsContinues`, `Consensus.EpbsGoldilocks.EpbsHandoverOccurs` | `Consensus.EpbsGoldilocks.epbs_continues`, `Consensus.EpbsGoldilocks.epbs_handover_occurs` | proved (standard axioms; lemma, not certified; pinned by `ConsensusLeanTest/MilestoneAxioms`) |

## Shape examples

`ConsensusLean/Examples/Shape/{Bft,Streamlet,Tendermint}.lean` (not instances, not on the trusted surface): contract values with admissibility, progress-fit and
tolerance proofs (`Consensus.Shape.bftContract_admissible`, `Consensus.Shape.streamletContract_progressTolerant`,
`Consensus.Shape.tendermintContract_progressTolerant`); no protocol proofs and no milestones yet.

## Deferred

leanblueprint and a dependency graph (trigger: a second instance with milestones, or outside contributors);
a Mathlib-free Spec package (trigger: reuse outside the project).
