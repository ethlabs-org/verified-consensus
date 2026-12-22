# ePBS conversion lanes

Two changes to the ePBS proofs, planned together so that each proof is rewritten once:

- **Messages.** Votes and envelopes carry nothing. A block carries exactly its contents and the envelope
  that binds its parent. Deferral and the `seen` gate stay.
- **Quorums.** Every finality proof holds for any quorum rule, so that dynasties need no second copy.

The two sets of lanes barely meet. Two files are in both:

- `Lemmas/Healing/Reset/CallStore`: lane 0 makes both edits, so M3 leaves this file out;
- `Lemmas/Healing/Report/Frame`: M1, then lane 1.

`Proofs/Correct/Persists`, `Proofs/Correct/RestoredWalkTiming` and `Proofs/Correct/OutagePostWindow` belong to the offline
lane (3 and 4) alone. No proof in them fails because of the message rules; the three that fail count faults.

**The base is `work/epbs-next` at e442563ff1**, which has the new message rules, the quorum rule field and one message
delay. `ConsensusLean` builds on it. The file lists and sizes below come from a text search of ad2fdeb378, after the deletion of the dead proofs.

**The message lanes M1, M2 and M3 are done**: no stub is left on f384c98727 of `work/epbs-sweep`, which has everything of
`work/epbs-next` up to 659e761259.

Proofs that need the stock rule take `[ep.Stock]` on the base, so the quorum lanes start from proofs that build. Before
that, 77 declarations (5,319 lines) failed without it. The quorum table counts them, because the lanes remove the
instance there. This is less than a lane has to do: a proof that only passes a fault count along builds, although
dynasties cannot use it.

## Who has which lane

| lane | owner |
|---|---|
| 0 | T-01a29a9c |
| 1 | T-01a29a92-22d0 and T-01a29aeb-4955 |
| M1, and the premise sweep | T-01a29a92-6df1 |
| M2 | T-01a29aeb-4955 |
| M3, and `Lemmas/Dynasty/Link` | T-01a29a92-22d0 |
| 3 and 4, together the offline lane | T-01a29aeb-3ddb |
| 2 | T-01a29a92-493b |
| 5 | T-01a29a92-6df1 or T-01a29a92-22d0, whichever is free first |
| 6 | open |

## Which model may take a lane

**No lane reads or imports the dynasty statement.** No file in a lane's list imports
`Goldilocks/TableRule`, `Goldilocks/DynastyRule`, `EpbsGoldilocks/DynastyHost` or `EpbsGoldilocks/Lemmas/Dynasty`.
`RegimeProofs`, which the lanes prove, imports none of them either. So M1 to M3, lanes 0 to 6
and the steps in between may run on any model.

**Claude only**, until fradamt decides otherwise:

- the dynasty owner's work: `EpbsGoldilocks/DynastyHost`, `EpbsGoldilocks/Lemmas/Dynasty/*` and the assembly, on
  `work/fradamt/epbs-dynasty`;
- a review of anything that quotes `TableRule`, `DynastyRule` or `EpbsGoldilocks/Dynasty*`.

Two cautions. The branch contains these files, so tell a thread that is not on
Claude not to open or search them. And give such a thread this file alone: the other files in this folder
(`EpbsStatement.lean`, `Linked.lean`, `LaterFaults.lean`, `COUNTS.md`) state or discuss the dynasty text.

## Order

The specification change is done on the base: the message rules, the field `EpbsParams.quorum`, and the premise in
`EpbsGoldilocksCorrectAll` that names the stock rule.

1. **The dead proofs are gone** (ad2fdeb378).
2. M1, M3 and quorum lane 0 run beside each other, one thread each. **Lane 0 has proved the four facts of `StockFacts`** (`Lemmas/StockFacts` on
   `work/epbs-stock-facts`, 186fcc0ee1): `healthy_quorumFacts`, `sleepy_faultyFail`, `outage_faultyFail` and
   `certsAgree_of_faultCount`, with `storesFG_runTrace`. They discharge `StockFacts` in `prototypes/sweep/Sweep.lean`
   (`work/epbs-sweep-statements`) completely, so under the stock rule every old statement follows from the new ones and
   the sweep can start. They take `[ep.Stock]`.

   **M3 starts right after lane 0's mechanical commit**, and does not wait for the sweep: almost all of its failing proofs are
   facts about one node or one step and name none of the sweep's premises. M3 repairs only the proofs that fail and leaves
   the shared premises to the sweep. **Where both touch a file, M3 goes first and the sweep rebases.** A text search finds
   a premise of the sweep in nine files of M3: `Reset/Progress`, `OutageReaderAnchor`, `OutageReaderLaterCasts`,
   `OutageReaderRegular`, `RestoredLockFast`, `RestoredLockSlow`, `RestoredSlotScored`, `Transfer/FullParentReady` and
   `Transfer/Refined`.
3. **The premise sweep is done**: `work/epbs-sweep`, bad4b84ca2 (premises) and 22146f63ba (attestation sources). The
   section "The premises after the sweep" says what the lanes start from. No trusted file changed. Quorum lanes 1 to 5
   start from f384c98727 or later.
4. M2 and quorum lanes 1 to 4 run beside each other, with the waits named in the table.
5. Lane 5, then lane 6.

## Rule for every lane: check-witness

**A lane that edits a trusted ePBS definition runs `scripts/check-witness.sh`.** The default build skips the
library `ConsensusLeanWitness`, and `EpbsGoldilocks/Healthy/Drain` in it unfolds `resetHeight`.

## Rule for every lane: node_induction

`Model.Run.node_induction` (`work/fradamt/node-induction`, c59a3ce29a, not on the base yet) proves a property
of one node at every cut. The caller supplies the start and the node's ticks, deliveries and restarts; the
events of other nodes are handled. **Use it only in files that the lane rewrites anyway, and only once it is
on the base.** Do not open another file for it. 73 ePBS files still split the
events by hand with `stateBefore_succ`, and 29 of them are in a lane. The list, made before the deletion, is in
`/srv/runs/fradamt/decoupled-consensus/reorg/proof-review/epbs-event-splits.txt`.

## Rule for every lane: docstrings that name deleted declarations

**Reword a docstring or comment that names a deleted declaration, in the files that the lane changes anyway.** There is no separate
pass for it. `/srv/runs/fradamt/decoupled-consensus/reorg/epbs-stale-docstrings.tsv` lists 308 mentions in 122 files.
They were found by name, so some may be false hits.

## Rule for every lane: names that will change

Two engine changes, restart and the returned signing roles, merge into `work/epbs-next` after the conversion lanes. That
merge renames `signedCandidate` to `signedMsgs` (new module `Lemmas/SignedMsgs`) and `dutyStep_eq` to `dutyStep_msgs`, and
removes `Protocol.candidateRole`. Do not add new uses of these three where you can avoid it. The merge renames those that
remain.

## Rule for every lane: when an attestation arrives

**A lone attestation has only the finality-vote delay bound `ΔFG`.** Votes and envelopes no longer carry attestations.
One arrives within `ΔAC` only inside a block, or in a relay wrapper that also carries an AC object. A proof that got
attestations out of a delivered vote, at the delay of the available chain, is now wrong and needs another route. M2 watches for this most, because it rewrites delivery.

A search of the live proofs found **no such step**. An attestation that a node processed comes from `NetService.signedRow`,
which already gives `ΔFG` (`netService_signedRow_of_valid`), or from a block in the node's tree. The search follows names,
so check it again in each file you change: a bound with `ΔAC` on a `ProcessAttAt`, or `mem_seen_of_deliver_fg` used on a
part of an object that is not a block.

## Message lanes

| lane | files | declarations | their lines | stubs on the base | work |
|---|---|---|---|---|---|
| M1. Where objects come from | 12 | 66 | 1,204 | 1, done | carried objects are one level deep, so the closure invariants become direct |
| M2. Publication and delivery | 28 | 136 | 2,952 | 24 | most of `OwnCarried`, `OwnCarriedRun` and `Carried` should go: a vote or an envelope has nothing to check |
| M3. Users of `backed` and of the signed history | 27 | 42 | 1,604 | 18 | one new case in the block check, repeated wherever a proof opens `ingest` |

**M2 also takes the run tests and the witness files.** About 25 run tests (above `Handlers` in `Singleton`, `MultiNode` and
`MultiNode/LongRun`) and the files under `ConsensusLeanWitness/EpbsGoldilocks/Healthy` still describe a proposal that
carries everything the node has seen. The test library and the witness library do not build until they follow the new rules.

`Statements/Protocol` and `Milestones/Statements/Economics` mention the history: read them back.

Two proof obligations are new. An honest proposal is released only if each object it
carries, in its bare form, is a part of an object the node has seen, the parent's envelope included. A receiver that admits a block has processed
that envelope.

**Statements of M2 that the new rules make false.** `SeenLogged` and `SeenLoggedFG` say that every authentic message a node
has newly seen got a call. `ingest` now puts a message that carries something in `seen` without a call. Both definitions,
and `msgCallAt_of_seen` and `attCallAt_of_seen` that follow from them, need the premise `o.carried = []`, right after the one
about the signature. Their users show that an honest object is bare.

**What M2 owes to M3**, for `ready_proposer_proposes`: each attestation in the node's pool and the external bid it uses is,
in its bare form (`Wire.attObj`, `Wire.acObj`), a part of a seen object. The owners of M2 and M3 agreed on:

- `AttOk S a := a.WellFormed ∧ ∃ z ∈ S, Wire.attObj a ∈ z.parts`. It follows within one `ingest` step, because an admitted
  block carries the bare attestation itself.
- `OffersOk L` keeps `L.node.ac.proposerKey = L.key`; its second part is
  `∀ b ∈ L.node.ac.offers, Wire.acObj b.builder (.bid b) ∈ L.seen`.

M1 keeps the statement of `own_item_ready`, which M3 uses too.

In M2 use `Lemmas/EventInd`, the induction over an ePBS event. It stays an ePBS module: a version shared with stock was larger in total. `ItemLog` and
`WrapLog` are rebuilt on it, 1,288 lines to 785 for 310 new ones, and no part of it opens `ingest`.
`EventInd.lean` in this folder proves the third case, the engine part of `MsgRelease`. Its `skip` step says
that a carried object was not seen. That is enough while an ePBS dependency check always passes; if the
message rules let it fail, `skip` must say that the engine refused the candidate.

## Quorum lanes

| lane | order | files | declarations that count | their lines | callers that pass a bound | their lines | need the stock rule |
|---|---|---|---|---|---|---|---|
| 0. Store lemmas | first, alone | 9 | 14 | 544 | 6 | 705 | 9 |
| 1. Reset | after 0 | 13 | 44 | 2,406 | 12 | 440 | 13 |
| 2. Healthy | after 0, beside 1 | 32 | 30 | 1,790 | 12 | 1,134 | 26 |
| 3. Outage | after 0, beside 1 and 2; `PrefixSupply` last | 15 | 12 | 861 | 5 | 260 | 13 |
| 4. Sleepy | after 0, beside 1; `DeadlineViableSleepy` waits for lane 1 | 9 | 15 | 791 | 7 | 582 | 13 |
| 5. Windows | after 1 | 14 | 6 | 260 | 16 | 1,468 | 1 |
| 6. Endpoints | last | 4 | 2 | 64 | 1 | 57 | 2 |
| total | | 96 | 123 | 6,716 | 59 | 4,646 | 77 |

Lines are the length of the declarations, not the size of the edit.

**The run facts already fit ePBS.** `FaultyFail`, `HonestPass`, `CertsAgree` and `SameEntry` are about a
`RunTrace` of any node, and `FGProjection/Trace.runTrace` is one for an ePBS run. `FaultyFail.signedRow`, `left_row` and `cache_row` assume `Growing.FGLocalRun` for the FG
projection of the trace, which ePBS proves in `Proofs/FGProjection/Main`. They also assume
`tr.StoresFG H`: the projection holds the FG state of each node while it is honest. For ePBS that is
proved inside `resetBound_heldHeight` (`Reset/HeldHeight`) and in `epbs_link` (`Lemmas/Dynasty/Link`). Lane 0 restates
nothing. It makes `StoresFG` a lemma and proves the
four facts for `runTrace`, from each stock ePBS regime.

**The stock rule becomes a premise.** `EpbsParams.quorum` is a field, so the `StockRule` instance for
`clock` in `Lemmas/AttestDuty` no longer holds for every `ep`, and the headline names the
stock rule. The class `EpbsParams.Stock` in that file, which is not trusted, has the equation, and the instance follows
from it. Lane 0 adds `[ep.Stock]` where a proof still needs it. A proof needs
it until its lane is done; afterwards only the lemmas that derive the run facts from a regime do.

A lemma then takes a run fact in place of a count. Dynasty regimes prove the same facts, so no lemma in
lanes 1 to 5 mentions a rule. In `EpbsGoldilocks/Lemmas` and `Proofs`:

| edit | places | kind |
|---|---|---|
| a regime turned into a count (`healthy_fgShareBudget`, `sleepy_fgMeetBudget`, ...) becomes the run fact | 61 lines | fixed pattern |
| the hypothesis "faults at the horizon are below a third" becomes the healthy facts; callers pass those | 40 lines | fixed pattern |
| the hypothesis `Hsᶜ.ncard < q` becomes "a row signed while honest" | part of 105 lines | fixed pattern after lane 0 |
| an honest signer of a held row, then `held_att_released`: the row is already released, so the step goes | up to 66 lines | fixed pattern |
| two quorums that intersect, or a quorum of honest rows that crosses | named below | by hand |

By hand: `rise_signs`, `round_of_warm`, `proposal_crosses`, `resetHeight_le_hmax_after_service`,
`frameWindow_of_constant_key`, `isViable_of_relay`, `final_window_covered`, `final_window_reader_cache`,
`final_height_of_served_targets`, `finalAnchorSeed_of_suppliers`, the lane 0 store lemmas, and in lanes 3
and 4 each lemma that starts from a cache or an entry (`sleepy_cache_anchored`, `outage_cache_honest_row`,
`late_parent_viable`, `restored_early_timing_mid`).

## Reset height

**The trusted `resetHeight` in `Statements/NetService` stays as it is on `main`.** A greater height would weaken the
inclusion statement `HonestProposalIncludedConfirmed`, which is proved with today's.

After the quorum lanes, the honest signer of a certificate is known to be honest only when it signed. If it was
compromised shortly before the reset cut, `resetHeight` does not count what it held, so a row above it may be older
than the cut. The dynasty rows therefore use an **internal height**, defined in a proof module. It counts every node
by the cut while it was honest, as in Goldilocks:

```
noncomputable def heldHeight (g : Time) := sSup {h | ∃ y t, 0 ≤ t ∧ t ≤ resetCut r g ∧
  r.2.point.HonestAt y t ∧
  (Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)).node.fg.hmax = h}
```

It is the text of `resetHeight` with the read time `t` in place of the reset cut. `prototypes/dynasty/ResetHeight.lean`
proves that it is at least the trusted height, and equal to it when no node is compromised by the cut.

**The time budget holds unchanged.** The branch `work/epbs-reset-height` (09fa4f9d2e, not to be landed) replaced
the trusted height to test this. `resetHeight_le_hmax_after_service` keeps its statement there: a node that has
received what it is owed has at least the greater height. `NetService`, `resetCoeff` and the premises of
`ResetHealBudgetSupply` stay as they are.

**One set of reset proofs serves both heights**, with the height as a parameter `h` and three facts about it:

1. every certificate above `h` has a row that its signer signed after the reset cut, while honest;
2. some node had `h_max = h` at a time up to the cut while it was honest;
3. a node honest at the cut had at most `h` there.

Today's height has the first fact from the stock count over the whole run (`height_one_sign_of_crossing` on `main`).
The internal height has it from `FaultyFail`, because a signer honest at the signing cannot sign above it before the
cut. Fact 2 is what `resetHeight_le_hmax_after_service` uses. The trusted `ResetPremisesUpTo` gives the parametric
premises at today's height, and so the static inclusion statement; the dynasty rows use the internal height.

**This compiles** on the base (63362ec746), with no fourth fact. `Reset/Height.lean` defines the
structure `ResetBound r g h b` (the three facts) and `ResetPremisesAt` (the premises at `h`). The two suppliers are
`resetBound_resetHeight` (stock count) and `resetBound_heldHeight` (`FaultyFail`, any quorum rule).
`resetPremisesAt_of_upTo` is the step from the trusted `ResetPremisesUpTo`. The proofs that change are in
`Reset/Shares`, `Compat/Joint`, `StatusCutBounded` and `SlowCarryLater`.

- The old names in `Reset/Shares` stay as wrappers at `resetHeight`. A lane replaces a wrapper by the
  `ResetBound.*` theorem and passes `h` on; the wrappers go when no file uses them.
- `crossing_row`, the `one_sign_of_*` lemmas and `hmax_le_of_no_reset` now ask that the reader is honest.
- `fgBeforeCall_range` and `le_hmax_after_service` still use the stock count, to make certificates agree. In the
  lanes that becomes `CertsAgree`.

The parametric premises replace `ResetPremisesUpTo` and `resetHeight` in the lemmas: 70 proof files name one of
them, and 35 of those are in a quorum lane anyway. 132 declarations state `DrainedAt` beside the height, so
the internal form of `DrainedAt` takes `h` too. In almost all of them it is a rename. The other way, keeping the static proof for the inclusion statement, would leave a second copy of most of these files.

The certified headline does not read `resetHeight` (checked on the constants of `EpbsGoldilocksCorrectAll`).
The inclusion statement `HonestProposalIncludedConfirmed` does, through `FGDrained` and `RecoveredDrained`.

The branch shows where the height is unfolded: three proofs in `Lemmas/Healing/Reset/Shares`, one in
`Lemmas/Healing/Compat/Joint`, and calls in `StatusCutBounded`, `SlowCarryLater` and `StatusDrained`. The other files
pass it along. In lane 0, before lane 1, `height_one_sign_of_held` returns a signer honest at the signing instead of
at the horizon; `resetCut_lt_of_signed_high` then gives honesty at the cut.

## The healthy premise

`HealthyRun r g` contains `Healthy`, whose first part is `faultCount < n/3`. A dynasty run cannot supply this
count, and a check for `Set.ncard` does not see it. So lane 0 also adds a healthy premise without the count: the
same service premises, with `QuorumFacts` (`FaultyFail`, `HonestPass`, `CertsAgree` and `SameEntry`) in its place, as `HealthyRun` in
Goldilocks' `Growing/Obligations/Queries/HealthyRun` (`work/fradamt/healthy-queries`). The stock premise implies it.

**One definition, `HealthyFor`**, for a run of the system and in the order of `Healthy`: `PSync ∧ (QuorumFacts ∧ awake) ∧
fgDelay ∧ committee`. A proof that opens the premise by position then still works, except where it reads the count.
`HealthyFacts` in `Lemmas/Unrestricted/RegimeProofs` is defined by it, and `healthyFacts_iff` keeps its statement
(`prototypes/sweep/OneDefinition.lean`). The sweep made this edit.

**No trusted definition changes.** `HealthyRun` and `DrainedAt` contain `Healthy`; 183 declarations state the first
and 331 the second.

- `DrainedAt` is in the trusted `Statements/Protocol` and stays as it is. The proofs get an internal twin with the
  height `h` as an argument, `ResetPremisesAt` in place of `ResetPremisesUpTo`, and the form above in place of `Healthy`.
  A script renames the callers. `DrainWindow` and `FGDrained` belong to the inclusion statement and stay too.
- The other statements stay in `Milestones/Statements` too, and are proved from new ones under the stock rule. The new
  ones are in `Lemmas/RegimeStatements`, under names of their own: `QuorumFacts` is about `runTrace`, which is defined
  under `Lemmas`, and a milestone statement may not import that. A script renames the callers.
- The new `SleepyRun` and `OutageReadPoint` have the premise `FaultyFail`. Without it they would claim something for rules under
  which the faulty validators can be a quorum.

**The statements must not get weaker.** Under the stock rule the old premises imply the new ones, so a statement
that has them only as premises gets stronger. `ResetHealBudgetSupply` also has `DrainedAt` in its conclusion: there the
new form no longer gives the count, which its user has from its own `Healthy`. Say this in the read-back.

Which results dynasties need under that premise is in the next section.

## The premises after the sweep

They are structures in `Lemmas/RegimePremises`.

| premise | what it says |
|---|---|
| `HealthyFor r g` | the healthy regime with `QuorumFacts` in place of the count |
| `RunHealthy r g` | a clean run, `HealthyFor`, and `few` |
| `RunSleepy r` | a clean sleepy run, and `FaultyShort r`: the faulty validators alone pass no certificate |
| `DrainedFrom r g rh a u z` | `DrainedAt` at a height `rh`, with `ResetBound r g rh r.2.horizon` and `few` |

`few : FewFaulty r` is the old count. **Every lane removes its uses of `few`; the field goes with the last one.** No field
of `RegimeProofs` and nothing the dynasty theorem uses may depend on it. If a proof would force that, stop and tell the
manager. These files use it at 22146f63ba:

| lane | files |
|---|---|
| 0. Store lemmas | `Compat/CastDomain`, `Healthy/FullDomain` |
| 1. Reset | `Report/Frame`, `Report/ProposalHeight`, `Reset/CastProposal`, `Reset/FollowSource`, `Reset/Progress`, `Reset/ProposerResolved`, `Reset/ReportFollow`, `Reset/Round`, `Reset/SeedAssembly`, `Service/SharedViable` |
| 2. Healthy | `Compat/CarryRun`, `Compat/FastCarry`, `Compat/HealedSources`, `Compat/HealedStatusFinal`, `Compat/JointLocks`, `Compat/NextSlotDrained`, `Compat/OlderFastRun`, `Compat/ProposerStatusLine`, `Compat/SlowCarryLater`, `Compat/SlowProposalCarry`, `Compat/SlowProposalDrained`, `Compat/StatusDrained`, `Compat/WarmCarry`, `FGLine`, `HealedReadOld`, `Healthy/FinalizedBefore`, `Healthy/NextSlotLine`, `Healthy/ViableLine`, `Reductions/FinalHeight`, `Service/HeadsDrained`, `Service/ParentHighRun` |
| 3. Outage | `Proofs/Correct/Persists` |
| 5. Windows | `Reset/ProposalAboveVotes`, `Reset/WindowHeldCarry`, `Reset/WindowRetainedCarry`, `Reset/WindowSlowCarryEff`, `Reset/WindowStatusFamily`, `Reset/WindowWarmCarry`, `Healthy/ProposerNodeFloorGuard`, `Service/WarmLockLines`, `Service/WarmWindow`, `Transfer/DeadlineHeads` |

**Lanes 1 and 5 on `work/epbs-lane1`** (943bb14aab, which includes 7f0e7fdba2; the full build with the test library has not
run):

- Lane 1 is converted. Only the stock milestone versions in `Report/ProposalHeight` and `Reset/Shares` still use the count.
- Lane 5 has two files left. Lane 2 is converting `Transfer/DeadlineHeads`. `Service/WarmWindow` waits for lane 2's
  `proposer_finalized_below_call`.
- Five files that no lane lists still have `[ep.Stock]`: `Reset/FinalOpening`, `Reset/WindowEffectiveCarry`,
  `Service/WarmStatusStep`, `Report/HeadsWindow` and `Report/RegularRead`.

`AnyRule.X` in `Lemmas/RegimeStatements` is the milestone statement `X` on the new premises, and
`AnyRule.X.stock` in `Lemmas/StockStatements` derives the old one. `ACHealing` has no new form; lane 6 decides about it.

**A row's signer is honest when it signed, not at the horizon.** `AttSourcedByLock`, `AttSourcedByLockBy` and
`HonestTargetsOnLineBefore` ask for a signer honest at `max cut t`, with `t` the release time and `cut` the reset cut. The
consumers still turn a signer honest at the horizon into this with `honestAt_max_of_horizon`. When a lane has replaced
the count in a lemma, that call and the premise `cut ≤ r.2.horizon` go. `ResetBound.certRows_inEvent` (`Reset/EventRows`)
gives such rows for a store inside an event, and `ResetBound.rows` for a store at a cut. `HeldStatusLine`
(`Compat/ProposerStatusLine`) still asks for the horizon; lane 2 changes it.

## What the dynasty theorem needs from the lanes

Goldilocks with dynasties is proved (`goldilocksDynastyCorrect`, `work/fradamt/healthy-queries`, ee19020337). Its
regime rows come from five theorems that hold for every quorum rule, in `Growing/Obligations/Concrete/Endpoint.lean`.
**The lanes deliver the same five for ePBS, and two more**, each for one run `r` of `epbsSystem ep V`, with
`CleanRun r` and `3 * ep.fgSlots ≤ ep.timeout`. None may use the stock rule, a number of faulty validators, or the
system's `Healthy` (which contains such a number). `S`, `K` and `P` stand for `epbsSystem ep V`, `epbsContract ep`
and `epbsProgress ep V`.

The premise about the rule is one of these two, and nothing else:

- `FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon` for the sleepy and outage rows;
- `HealthyFacts` for the healthy rows, a structure on `work/fradamt/epbs-dynasty`: synchrony from `g`, every honest
  validator awake from `max g 0` to the horizon, the bound on the FG delay, the committee bound, and all four facts
  of `QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon`. It takes `hn : 0 < (pubOf r.1).n` as an argument,
  and contains neither `Relayed` nor a count. The model is `Milestones/Statements/Generic/EngineTransport` in
  Goldilocks.

**All seven are one Lean structure now**: `RegimeProofs` in `Lemmas/Unrestricted/RegimeProofs`, with `HealthyFacts`
and `AnchorWindow`, on `work/fradamt/epbs-dynasty` (14a33871f5). Where it differs from the table below, the Lean
counts. The file imports no dynasty module, and `epbsDynastyCorrect_of` proves the dynasty theorem from it.

`HonestPass` covers a proposer's own block since the change of `runTrace` on the same branch:
`HonestProposal.proposesAt` and `firstAccept_of_proposesAt` in `Lemmas/Unrestricted/Proposes`.

| # | theorem | lane | further premises | conclusion |
|---|---|---|---|---|
| 1 | `healthyLive_of_facts` | 2, after 7 | `HealthyFacts r g`; `S.prog P K cap X (S.ready K g r) r.2.horizon r` | the row `Behaviour.healthyLive` on `r`, for every output |
| 2 | `healedSafe_of_facts` | 1, 2 and 5 | `HealthyFacts r g`; `S.prog P K cap X (S.ready K g r) (S.heal K cap X g r) r`; `cap ≠ .final` | ready reads are safe from `S.heal K cap X g r` |
| 3 | `sleepySafe_of_faultyFail` | 4 | `S.Sleepy P.toExternal K r`; `FaultyFail`; `cap ≠ .final` | ready reads are safe from 0 |
| 4 | `sleepyLive_of_faultyFail` | 4 | the same, and `S.prog P K cap X 0 r.2.horizon r` | liveness from 0 |
| 5 | `persists_of_faultyFail` | 3 | `S.Outage P.toExternal K T b₀ b₁ r`; `FaultyFail` | the stable read at `T` is protected from the recovery point |
| 6 | `anchorWindow_of_facts` | 2, after 7 | `HealthyFacts r g`; `S.prog P K .final X (S.ready K g r) r.2.horizon r` | `AnchorWindow r g X`, below |
| 7 | `healedFrom_of_facts` | 1, 2 and 5 | `HealthyFacts r g`; `S.prog P K .available X (S.ready K g r) (S.heal K .available X g r) r`; the heal point is within the horizon | `HealedFrom r u r.2.horizon` for every slot `u` with `S.heal K .available X g r ≤ slotStart r u` |

**6 extends `HealthyReadPoint.finalized`.** Its proof already has what is added. `AnchorWindow r g X`
(`Lemmas/Dynasty/AnchorWindow` on `work/fradamt/epbs-dynasty`) says: for every slot `s > 0` after the final heal point
with `slotStart r (s + 3·fgSlots) + ΔAC ≤ horizon`, whose four anchor slots `s + j·fgSlots` have ready honest
proposers, there are `HonestProposal`s `B` of slot `s` and `D` of slot `s + 3·fgSlots`, and

- an honest node that holds `D` at some cut, with `Anc B D` in its store and the height of `B` plus 3 at most the
  height of `D` (this is the conclusion of `final_window_of_own_accepts`);
- `B.root ≠ ep.genesisRoot`, and the proposer of `B` is ready at the start of `s`;
- for every `T` from one delay after `D`'s slot to the horizon, `B` is on the finalized chain of every reader that is
  ready at `T` (the conclusion of `HealthyReadPoint.finalized`).

The route of 6 is `final_read_of_window` (`Proofs/Correct/HealthyLive`), `finalized_window_onChain` and
`final_window_covered` (`Lemmas/Healthy/Finalized`), which take `CertsAgree` in place of a count, and
`final_window_of_anchor_parents`, which asks for `q ≤ S.card`. The route of 2 is `healedSafe_of_readPoint`
(`Proofs/Correct/HealedSafe`), with the internal height below its reset.

`requested`, `FreshFinal` and `effective` follow from 6 and 7; this is proved on the same branch. 7 is
`heal_after_reset` at the reset of `ResetHealBudgetSupply`. In the declaration graph of 5b9d4c37e5 it uses 13 files of
lane 1, 19 of lane 2 and 16 of lane 5, so it comes after the three.

**Lane 1 also needs `acHealing_proposal_height` without the count**, beside the milestone statement, which stays as it
is until lane 6.

## Rows of ePBS with dynasties

| row | owner | needs |
|---|---|---|
| `finalAccountable`, `included`, `read` | proved, on `work/fradamt/changing-set` | |
| `nonFraming`, `nested`, `finalMonotone`, `Occurs` | design thread, on `work/fradamt/epbs-dynasty-rows` | |
| `healthyLive`, `healedSafe`, `sleepySafe`, `sleepyLive`, `persists` | dynasty owner | theorems 1 to 5 |
| `requested`, `effective` | dynasty owner | theorems 6 and 7 |
| `HealthyFacts` and `FaultyFail` from the bound on the tables | proved, on `work/fradamt/epbs-dynasty` | |
| `ChangesOccur` | proved, on `work/fradamt/epbs-dynasty` | theorems 6 and 7 |
| assembly | proved from `RegimeProofs`, on `work/fradamt/epbs-dynasty` | theorems 1 to 7 |

The hand-over milestone (Goldilocks' `GoldilocksContinues`) is outside the dynasty theorem. An ePBS version of it is
optional later work and belongs to no lane.

## Files

### M1

`Lemmas/FGAttObj`, `Lemmas/FGProjection/Blocked`, `Lemmas/FGProjection/Calls`, `Lemmas/FGProjection/Engine`, `Lemmas/Forwarding`, `Lemmas/Healing/AttReleasedBefore`, `Lemmas/Healing/Report/Frame`, `Lemmas/Provenance/Held`, `Lemmas/Provenance/Provenance`, `Lemmas/FGProjection/ProposalReady`, `Lemmas/FGProjection/TreeFrom`, `Lemmas/FullParentSample`

### M2

`Lemmas/AC/OwnCarried`, `Lemmas/AC/OwnCarriedRun`, `Lemmas/AC/WrapRun`, `Lemmas/AC/WrapStep`, `Lemmas/Service/AttsSeen`, `Lemmas/Service/BlockRowRun`, `Lemmas/Service/BlockService`, `Lemmas/Service/Carried`, `Lemmas/Service/ItemLog`, `Lemmas/Service/MsgPublish`, `Lemmas/Service/MsgRelease`, `Lemmas/Service/Net`, `Lemmas/Service/NetDeliver`, `Lemmas/Service/NoEarlyCopyRun`, `Lemmas/Service/OwnHeld`, `Lemmas/Service/RelayDeliver`, `Lemmas/Service/OffersBacked`, `Lemmas/Service/OwnBlock`, `Lemmas/Service/PendingRun`, `Lemmas/Service/Receipt`, `Lemmas/Service/SeenLog`, `Lemmas/Service/SeenLogFG`, `Lemmas/Service/TickHeadCalls`, `Lemmas/Service/TreeConsistent`, `Lemmas/Service/WrapLog`, `Lemmas/Service/SeenCall`, `Lemmas/Service/ReceiptFG`, `Lemmas/Service/SignedRow`

### M3

`Lemmas/AC/Agree`, `Lemmas/AC/CastInput`, `Lemmas/AC/RunInvariants`, `Lemmas/BuilderRelease`, `Lemmas/Healing/Compat/OnCarrier`, `Lemmas/Healing/Compat/OwnEmission`, `Lemmas/Healing/Reset/Progress`, `Lemmas/Healing/Reset/ReportPair`, `Lemmas/SleepyRows/Proposal`, `Proofs/Correct/OutagePreTallyLocks`, `Proofs/Correct/OutageReaderAnchor`, `Proofs/Correct/OutageReaderLaterCasts`, `Proofs/Correct/OutageReaderRegular`, `Proofs/Correct/RestoredLockFast`, `Proofs/Correct/RestoredLockSlow`, `Proofs/Correct/RestoredSlotScored`, `Proofs/WaitingNoReleaseNoCharge/Main`, `Lemmas/AC/LockRun`, `Lemmas/AC/SettledFinal`, `Lemmas/AC/SettledRecord`, `Lemmas/AC/SettledStep`, `Lemmas/AC/SettledSuffix`, `Lemmas/Healing/Compat/ChildBinds`, `Lemmas/Healing/HeadRelayFrame`, `Lemmas/LedgerPrefix`, `Lemmas/Transfer/FullParentReady`, `Lemmas/Transfer/Refined`

### 0. Store lemmas

Take the honest signer as a property of the row ("released by its signer while honest") and not as a set of validators. Proves the run facts that every other lane uses.

`Lemmas/Batch/LineDomain`, `Lemmas/Healing/Compat/CastDomain`, `Lemmas/Healing/Reset/CallStore`, `Lemmas/Healthy/FullDomain`, `Proofs/Correct/RestoredWalkReady`, `Lemmas/Healing/Compat/ConfWalkDomain`, `Lemmas/Healing/Compat/StatusDomain`, `Lemmas/Healing/Reset/Seed`, `Lemmas/FGProjection/StoreFacts`

### 1. Reset

Shares, Rise, Frame and ProposalHeight carry the healthy agreement facts to lanes 2, 4 and 6. `proposal_crosses` is here and needs `SameEntry`.

`Lemmas/Healing/Reset/ProposalCross`, `Lemmas/Healing/Reset/Shares`, `Lemmas/Healing/Report/Frame`, `Lemmas/Healing/Report/ProposalHeight`, `Lemmas/Healing/Reset/Rise`, `Lemmas/Healing/Reset/CastProposal`, `Lemmas/Healing/Reset/CastWindow`, `Lemmas/Healing/Reset/ProposerResolved`, `Lemmas/Healing/Reset/ReportFollow`, `Lemmas/Healing/Reset/SeedAssembly`, `Lemmas/Service/SharedViable`, `Lemmas/Healing/Reset/FollowSource`, `Lemmas/Healing/Reset/Round`

### 2. Healthy

Mostly hypotheses passed along.

`Lemmas/Healing/Compat/CarryRun`, `Lemmas/Healing/Compat/HealedSources`, `Lemmas/Healing/Compat/HealedStatusFinal`, `Lemmas/Healing/Compat/JointCarry`, `Lemmas/Healing/Compat/JointStatus`, `Lemmas/Healing/Compat/NextSlotDrained`, `Lemmas/Healing/FGLine`, `Lemmas/Healthy/Finalized`, `Lemmas/Healthy/FinalizedBefore`, `Lemmas/Healthy/ReadProtection`, `Lemmas/Healthy/ViableLine`, `Lemmas/Reductions/FinalHeight`, `Lemmas/Batch/CastViableRun`, `Lemmas/Healing/Compat/CastFinalized`, `Lemmas/Healing/Compat/FastCarry`, `Lemmas/Healing/Compat/JointLocks`, `Lemmas/Healing/Compat/OlderFastRun`, `Lemmas/Healing/Compat/StatusFinal`, `Lemmas/Healing/HealedReadOld`, `Lemmas/Healthy/NextSlotLine`, `Lemmas/Healthy/ProposerFinalTransfer`, `Lemmas/Service/HeadsDrained`, `Lemmas/Service/HealedCallDomain`, `Lemmas/Service/ParentHighRun`, `Lemmas/Healing/Compat/ProposerStatusLine`, `Lemmas/Healing/Compat/SlowCarryLater`, `Lemmas/Healing/Compat/SlowProposalCarry`, `Lemmas/Healing/Compat/StatusDrained`, `Lemmas/Healing/Compat/WarmCarry`, `Lemmas/Batch/FinalizedTwo`, `Lemmas/Batch/UnlockFull`, `Lemmas/Healing/OpeningProtection`

### 3. Outage

Every use counts faults at the read. Needs `left_row`, `justified_row` and `finalized_row`. `PrefixSupply` waits for `CastCarry` in lane 4.

`Lemmas/Outage/Timing`, `Lemmas/Healing/Outcome/OutageCallDomain`, `Lemmas/Outage/Arming`, `Lemmas/Outage/Prefix`, `Proofs/Correct/OutageReaderHeadDomain`, `Proofs/Correct/Persists`, `Proofs/Correct/RestoredCastAnchor`, `Proofs/Correct/RestoredEarlyTimingLow`, `Proofs/Correct/RestoredFirstLate`, `Proofs/Correct/RestoredNamedEntryHeld`, `Proofs/Correct/RestoredWalkHighArm`, `Proofs/Correct/RestoredWalkTiming`, `Lemmas/Outage/PrefixSupply`, `Lemmas/Healing/Outcome/OutageArmedCall`, `Proofs/Correct/OutagePostWindow`

### 4. Sleepy

The same repair as lane 3, with faults counted at the end of the run. `DeadlineViableSleepy` waits for lane 1.

`Lemmas/SleepyRows/Adopt`, `Lemmas/SleepyRows/NextSlotViable`, `Lemmas/Sleepy/AnchoredFrames`, `Lemmas/Sleepy/RestrictedViable`, `Lemmas/SleepyRows/CastRoot`, `Lemmas/SleepyRows/ReadDomainProof`, `Lemmas/Sleepy/CastCarry`, `Lemmas/SleepyRows/OlderEventDomainSleepy`, `Lemmas/SleepyRows/DeadlineViableSleepy`

### 5. Windows

Callers of lane 1. Most of these files only pass the bound along.

`Lemmas/Transfer/DeadlineHeads`, `Lemmas/Healing/Compat/SlowCarry`, `Lemmas/Healing/Reset/ProposalAboveVotes`, `Lemmas/Healing/Report/WindowStatusCarry`, `Lemmas/Healing/Reset/CallFloorWindow`, `Lemmas/Healing/Reset/WindowFastVotes`, `Lemmas/Healing/Reset/WindowSlowCarryEff`, `Lemmas/Service/WarmLockLines`, `Lemmas/Healing/Reset/WindowHeldCarry`, `Lemmas/Healing/Reset/WindowRetainedCarry`, `Lemmas/Healing/Reset/WindowWarmCarry`, `Lemmas/Healthy/ProposerNodeFloorGuard`, `Lemmas/Service/WarmWindow`, `Lemmas/Healing/Reset/WindowStatusFamily`

### 6. Endpoints

`ACHealing` is a milestone statement with a count in it: change it as a statement, with a read-back. `Realizable` is done (`Lemmas/Unrestricted/Realizable`).

`Milestones/Statements/Healing`, `Proofs/Correct/HealthyLive`, `Proofs/Correct/Main`, `Proofs/Correct/Final`
