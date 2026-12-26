# Results and their status

The main results of the library, their Lean names and their status. The mapping pages ([Goldilocks](goldilocks-mapping.md),
[ePBS](epbs-goldilocks-mapping.md)) list the statements below them. Every Lean name here is fully qualified and is listed
in `ConsensusLeanTest/Index.lean`, whose build checks that it exists (check.sh step 12).

Status: **proved in Solution** (proved; in the closure of `Solution`, so axiom-audited on every checked head and replayed
nightly: leanchecker on every leaf module, the comparator on `Solution`) and **proved**. **Certified** is
reserved for the statements of `Challenge.lean` at a named main commit that passed the full checks (`check.sh --full`), that
is, with a passing `full` workflow run of that commit.

## Certified

`Challenge.lean` holds seven statements. `Solution.lean` proves them.

| Statement | Goldilocks | ePBS Goldilocks |
|---|---|---|
| Correct, with a fixed validator set | `Consensus.Goldilocks.GoldilocksCorrect` | `Consensus.EpbsGoldilocks.EpbsCorrect` |
| Its regimes occur | `Consensus.Goldilocks.GoldilocksRegimesOccur` | `Consensus.EpbsGoldilocks.EpbsRegimesOccur` |
| Correct while the validator set changes by dynasties | `Consensus.Goldilocks.GoldilocksDynamicCorrect` | `Consensus.EpbsGoldilocks.EpbsDynamicCorrect` |
| A run cut short is a run | `Consensus.CutShort`, for every protocol | |

An older form of the Goldilocks statement about a changing validator set,
`Consensus.Goldilocks.DynastyRule.GoldilocksDynastyCorrect`, is proved but not certified. Everything below is proved and not certified, unless it says otherwise.

## Chain shapes and the execution model

The generic statements that the proofs use (`ConsensusLean/Milestones/Review.lean`, pinned but not trusted;
[explained here](system-level-definition.md)) and the milestones that prove them. `Solution.lean` proves each statement
by the milestone theorem whose type it is.

| Milestone (`ConsensusLean/Proofs/`) | Statement | Milestone theorem | Solution | Status |
|---|---|---|---|---|
| `Behaviour` (L2 ⇒ L0: shape claims give the behaviour; composed in `ConsensusLean/Main.lean`) | `Consensus.Review.ObligationsSufficient` | `Consensus.Shape.ShapeObligations.correct` (from `Consensus.Shape.refinement`) | `Consensus.Review.obligationsSufficient` | proved in Solution |
| `RegimesRealizable` (active witnesses for admissible, tolerant contracts) | `Consensus.Review.RegimesRealizable` | `Consensus.Shape.regimes_realizable` | `Consensus.Review.regimesRealizable` | proved in Solution |
| `Faithful` (L1: the log is the engine's communication) | `Consensus.Review.LogFaithful` | `Consensus.Model.sysOf_log_faithful` | `Consensus.Review.logFaithful` | proved in Solution |
| `Faithful` (L1: holding is being served) | `Consensus.Review.HeldIffServed` | `Consensus.Model.Run.held_iff_served` | `Consensus.Review.heldIffServed` | proved in Solution |

Corollary outside the trusted surface: `Consensus.Shape.ShapeObligations.activeService` (proved).

## Goldilocks

**The headline.** `Consensus.Goldilocks.GoldilocksCorrect`, proved as `Consensus.Goldilocks.goldilocksCorrect`, is
certified. It covers sets of faulty validators that grow during the run, and every vote binding: a voting committee per
slot, or everybody. Its proof goes through `Consensus.Goldilocks.MeetsObligations`, proved by
`Consensus.Goldilocks.Growing.meets_obligations`, which is pinned but not certified. The statements that lead there are in
the mapping.

| Other results | Lean names | Status |
|---|---|---|
| Without the leaders' extra delay of honesty (`hold = 0`), sleepy liveness fails: a counterexample (`ConsensusLeanTest/Goldilocks/Regimes/ProposerHold.lean`) | `Consensus.Goldilocks.Test.ProposerHold.sleepyLive_hold_zero_false`, `Consensus.Goldilocks.Test.ProposerHold.claims_hold_zero_false`, `Consensus.Goldilocks.Test.ProposerHold.obligations_hold_zero_false` | proved: a run with growing faults refutes the field `sleepyLive` of `ShapeClaimsAt` at hold `0`. It says nothing about `GoldilocksCorrect` itself. |
| Healing, cache acceptance under growing faults (`Milestones/Statements/Healing/Growing/Run`): G1.9 (b), with the fault bound counted at the accepting cut, from any starts. `Lemmas/Growing/Healing/CacheAcceptance`, by the prefix through the cut (`GoldilocksRun.upTo`, `NoCollRun.upTo`) and the FG lemma `accepted_finality_cached` | `Consensus.Goldilocks.Healing.Growing.CacheAcceptance`, `Consensus.Goldilocks.Healing.Growing.cache_acceptance` | proved (standard axioms) |
| Common (`Lemmas/Common/Claims`, outside the trusted surface): F.2 tree mathematics, F.3 digests, slot arithmetic | `Consensus.Goldilocks.CommonStatements`, `Consensus.Goldilocks.common_statements` | proved (`Lemmas/Common/StatementsBundle`; standard axioms): `Anc.antisymm`, `Anc.total`, `deepest_common_ancestor`, `digest_determines_block` (F.3, with valid roots and equal proposers) and `slotOf_spec`; not imported by `Solution` |
| Frame (`Lemmas/AC/FrameClaims`, outside the trusted surface): G0.3/G0.4 frame facts and sequence vocabulary | `Consensus.Goldilocks.FrameStatements`, `Consensus.Goldilocks.frame_statements` | proved (`Lemmas/AC/FrameStatements`; standard axioms); not imported by `Solution`; retention is also exercised on a witness (`ConsensusLeanTest/Goldilocks/Frame/Statements`) |
| Late release of signed FG attestations: a per-validator release schedule, a queue of held attestations that never delays AC votes, and a release gap `R` in the contract charged in the final anchor spacing `⌈(6 + F + R + G)/4⌉` (`docs/decisions.md` §"The node as a chain shape") | — | covered by the certified headline `Consensus.Goldilocks.GoldilocksCorrect`, whose contract assumptions carry the release gap (`releaseGap`, `release_liveness`); no separate statement |
| Deep FG sources: the switch `deepDepth` (off by default) lets `ac_to_fg` fall back to a deep candidate when it has no fast-lock candidate (`fgSource`); A1.5 source age gains the deep arm; the contract requires `deep_final` and admits the outer gaps `DeepAdmits` (`docs/decisions.md` §"Contract numbers") | `Consensus.Goldilocks.AC.Growing.SourceAge`, `Consensus.Goldilocks.ContractAssumptions`, `Consensus.Goldilocks.Growing.meets_obligations`, `Consensus.Goldilocks.goldilocksCorrect` | proved (standard axioms); `MeetsObligations` and the certified statements hold for each `S` with the stock quorum rule and each `A` satisfying `deep_final`, at every admitted index |
| Continuation after healing (`Milestones/Statements/Continuation`, untrusted side property, not part of correctness): on a run healthy from GST up to a hand-over time `T` at or after the heal point and only sleepy afterwards, with fewer than `α·n` convicted by any two honest views and slow messages owed only up to `T`, the available and stable outputs are ready-reader safe from the heal point, given the leader pattern from `ready` to the heal point, and transaction-live with the healed latency, given it from `ready` to the horizon. Among at least five validators such runs exist for every delay greater than 1 and every nonnegative GST, both with an honest validator asleep at every time after `T` and with at least `β·n` validators compromised after `T`. With deep sources on (`deepDepth = some D`) the rows hold only at the admitted gaps and for assumptions satisfying `deep_final` | `Consensus.Goldilocks.GoldilocksContinues`, `Consensus.Goldilocks.GoldilocksHandoverOccurs`, `Consensus.Goldilocks.goldilocks_continues`, `Consensus.Goldilocks.goldilocks_handover_occurs` | proved (standard axioms; lemma, not certified; pinned by `ConsensusLeanTest/MilestoneAxioms`) |

## ePBS Goldilocks

| Milestone | Statement | Milestone theorem | Status |
|---|---|---|---|
| G4(a) correctness, with the network service premise proved from the run model (`Consensus.EpbsGoldilocks.regimeService_of_valid`: the healthy, sleepy, outage and admission fields), plus the guarantees on every run and the sleepy ones at any timeout; liveness if good slots recur | `Consensus.EpbsGoldilocks.EpbsGoldilocksSafe`, `Consensus.EpbsGoldilocks.EpbsCorrect` | `Consensus.EpbsGoldilocks.Correct.safe_of_valid`, `Consensus.EpbsGoldilocks.epbsCorrect` | proved (standard axioms); certified in `Solution` (`Challenge.lean`, `comparator.json`) |
| G4(b) the four reads of an honest proposal: the regular and optimistic beacon reads, the optimistic FULL read and the regular FULL read | `Consensus.EpbsGoldilocks.HonestProposalIncludedConfirmed` | `Consensus.EpbsGoldilocks.honestProposalIncludedConfirmed` | proved (standard axioms) |
| G4(c) G4(a), G4(b) and payment non-interference, with no PTC participation floor | `Consensus.EpbsGoldilocks.OracleBoundedPtcImmunity` | `Consensus.EpbsGoldilocks.oracleBoundedPtcImmunity` | proved (standard axioms) |
| Good slots occur (`Milestones/Statements/GoodSlots`, untrusted): for every parameter set with the stock quorum rule, wherever the regimes have room, one run is sleepy, healthy from time 0 and has a good slot in every three slots, with a transaction owed | `Consensus.EpbsGoldilocks.EpbsGoodSlotsOccur` | `Consensus.EpbsGoldilocks.epbs_goodSlots_occur` | proved (standard axioms; lemma, not certified; pinned by `ConsensusLeanTest/MilestoneAxioms`) |
| Continuation after healing (`Milestones/Statements/Continuation`, untrusted side property, not part of correctness): the Goldilocks row above for ePBS, for every parameter set with the stock quorum rule whose timeout is at least three times the FG slots, safe with no premise on builders or on the payload timeliness committee, live if good slots recur; the hand-over regime occurs among at least five validators, at any timeout | `Consensus.EpbsGoldilocks.EpbsContinues`, `Consensus.EpbsGoldilocks.EpbsHandoverOccurs` | `Consensus.EpbsGoldilocks.epbs_continues`, `Consensus.EpbsGoldilocks.epbs_handover_occurs` | proved (standard axioms; lemma, not certified; pinned by `ConsensusLeanTest/MilestoneAxioms`) |

## Shape examples

`ConsensusLeanTest/Shape/{Bft,Tendermint}.lean` (tests, not instances): contract values with admissibility, progress-fit
and tolerance proofs (`Consensus.Shape.bftContract_admissible`,
`Consensus.Shape.tendermintContract_progressTolerant`). They prove nothing about a protocol.
