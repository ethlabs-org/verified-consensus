# ePBS conversion lanes

Files that must change so that ePBS proofs hold for any quorum rule. Read from `origin/land/epbs-fgbudget`
(27002d23ad) and the declaration graph of `ac245c2c94`. Declarations on the confirmed dead-code list are
left out: 22 of the 151 in `COUNTS.md`, 927 lines. The files of different lanes are disjoint.

Start when the dead-code deletion has landed, the static pilot has fixed the names of the run facts, and
the ePBS message rules are decided. Regenerate the lists then: that rewrite touches many of these files.

| lane | order | files | declarations that count | their lines | callers that pass a bound | their lines |
|---|---|---|---|---|---|---|
| 0. Store lemmas | first, alone | 8 | 13 | 570 | 7 | 811 |
| 1. Reset | after 0 | 13 | 45 | 2,513 | 15 | 582 |
| 2. Healthy | after 0, beside 1 | 30 | 30 | 1,885 | 18 | 1,478 |
| 3. Outage | after 0, beside 1 and 2; `PrefixSupply` last | 14 | 12 | 885 | 6 | 321 |
| 4. Sleepy | after 0, beside 1; two files wait | 10 | 16 | 836 | 9 | 706 |
| 5. Windows | after 1 | 19 | 10 | 425 | 27 | 2,599 |
| 6. Endpoints | last | 4 | 3 | 159 | 8 | 107 |
| total | | 98 | 129 | 7,273 | 90 | 6,604 |

Lines are the length of the declarations, not the size of the edit.

## Make the callers mechanical

Lane 0 adds two bundles of facts about a run and proves each from its stock regime:

- `HealthyFG r`: `HonestPass`, `CertsAgree` and `SameEntry`, with honest meaning honest to the end;
- `SleepyFG r`: `FaultyFail`, for sleepy and outage runs, with faults counted at each acceptance.

A lemma then takes one bundle in place of a count. A dynasty regime proves the same bundles, so no lemma
in lanes 1 to 5 mentions a rule. In `EpbsGoldilocks/Lemmas` and `Proofs` this gives:

| edit | places | kind |
|---|---|---|
| a regime turned into a count (`healthy_fgShareBudget`, `sleepy_fgMeetBudget`, ...) becomes the bundle | 61 lines | fixed pattern |
| the hypothesis "faults at the horizon are below a third" becomes `HealthyFG r`; callers pass that | 40 lines | fixed pattern |
| the hypothesis `Hsᶜ.ncard < q` becomes "a released row" | part of 105 lines | fixed pattern after lane 0 |
| an honest signer of a held row, then `held_att_released`: the row is now released already, so the step goes | up to 66 lines | fixed pattern |
| two quorums that intersect, or a quorum of honest rows that crosses | the declarations named below | by hand |

By hand: `rise_signs`, `round_of_warm`, `proposal_crosses`, `resetHeight_le_hmax_after_service`,
`frameWindow_of_constant_key`, `isViable_of_relay`, `final_window_covered`, `final_window_reader_cache`,
`final_height_of_served_targets`, `finalAnchorSeed_of_suppliers`, the lane 0 store lemmas, and in lanes 3
and 4 each lemma that starts from a cache or an entry (`sleepy_cache_anchored`, `outage_cache_honest_row`,
`late_parent_viable`, `restored_early_timing_mid`).

## Files

### 0. Store lemmas

Take the honest signer as a property of the row ("released by its signer while honest") and not as a set of validators. Adds the two run-fact bundles that every other lane uses.

`Lemmas/Batch/LineDomain`, `Lemmas/Healing/Compat/CastDomain`, `Lemmas/Healing/Reset/CallStore`, `Lemmas/Healthy/FullDomain`, `Proofs/Correct/RestoredWalkReady`, `Lemmas/Healing/Compat/ConfWalkDomain`, `Lemmas/Healing/Compat/StatusDomain`, `Lemmas/Healing/Reset/Seed`

### 1. Reset

Shares, Rise, Frame and ProposalHeight carry the healthy agreement facts to lanes 2, 4 and 6. `proposal_crosses` is here and needs `SameEntry`.

`Lemmas/Healing/Reset/ProposalCross`, `Lemmas/Healing/Reset/Shares`, `Lemmas/Healing/Report/Frame`, `Lemmas/Healing/Report/ProposalHeight`, `Lemmas/Healing/Reset/Rise`, `Lemmas/Healing/Reset/CastProposal`, `Lemmas/Healing/Reset/CastWindow`, `Lemmas/Healing/Reset/ProposerResolved`, `Lemmas/Healing/Reset/ReportFollow`, `Lemmas/Healing/Reset/SeedAssembly`, `Lemmas/Service/SharedViable`, `Lemmas/Healing/Reset/FollowSource`, `Lemmas/Healing/Reset/Round`

### 2. Healthy

Mostly hypotheses passed along.

`Lemmas/Healing/Compat/CarryRun`, `Lemmas/Healing/Compat/HealedSources`, `Lemmas/Healing/Compat/HealedStatusFinal`, `Lemmas/Healing/Compat/JointCarry`, `Lemmas/Healing/Compat/JointStatus`, `Lemmas/Healing/Compat/NextSlotDrained`, `Lemmas/Healing/FGLine`, `Lemmas/Healthy/Finalized`, `Lemmas/Healthy/FinalizedBefore`, `Lemmas/Healthy/ReadProtection`, `Lemmas/Healthy/ViableLine`, `Lemmas/Reductions/FinalHeight`, `Lemmas/Batch/CastViableRun`, `Lemmas/Healing/Compat/CastFinalized`, `Lemmas/Healing/Compat/FastCarry`, `Lemmas/Healing/Compat/HealedCarry`, `Lemmas/Healing/Compat/JointLocks`, `Lemmas/Healing/Compat/OlderFastRun`, `Lemmas/Healing/Compat/StatusFinal`, `Lemmas/Healing/HealedReadOld`, `Lemmas/Healthy/NextSlotLine`, `Lemmas/Healthy/ProposerFinalTransfer`, `Lemmas/Service/HeadsDrained`, `Lemmas/Service/HealedCallDomain`, `Lemmas/Service/ParentHighRun`, `Lemmas/Healing/Compat/ProposerStatusLine`, `Lemmas/Healing/Compat/SlowCarryLater`, `Lemmas/Healing/Compat/SlowProposalCarry`, `Lemmas/Healing/Compat/StatusDrained`, `Lemmas/Healing/Compat/WarmCarry`

### 3. Outage

Every use counts faults at the read. Needs `left_row`, `justified_row` and `finalized_row`. `PrefixSupply` waits for `CastCarry` in lane 4.

`Lemmas/Outage/Timing`, `Lemmas/Healing/Outcome/OutageCallDomain`, `Lemmas/Outage/Arming`, `Lemmas/Outage/Prefix`, `Lemmas/Outage/RestoredCarrier`, `Proofs/Correct/OutageReaderHeadDomain`, `Proofs/Correct/Persists`, `Proofs/Correct/RestoredCastAnchor`, `Proofs/Correct/RestoredEarlyTimingLow`, `Proofs/Correct/RestoredFirstLate`, `Proofs/Correct/RestoredNamedEntryHeld`, `Proofs/Correct/RestoredWalkHighArm`, `Proofs/Correct/RestoredWalkTiming`, `Lemmas/Outage/PrefixSupply`

### 4. Sleepy

The same repair as lane 3, with faults counted at the end of the run. `DeadlineViableSleepy` waits for lane 1, `HeadsTargetAssembly` for lane 5.

`Lemmas/SleepyRows/Adopt`, `Lemmas/SleepyRows/NextSlotViable`, `Lemmas/Sleepy/AnchoredFrames`, `Lemmas/Sleepy/RestrictedViable`, `Lemmas/SleepyRows/CastRoot`, `Lemmas/SleepyRows/ReadDomainProof`, `Lemmas/Sleepy/CastCarry`, `Lemmas/SleepyRows/OlderEventDomainSleepy`, `Lemmas/SleepyRows/DeadlineViableSleepy`, `Lemmas/SleepyRows/HeadsTargetAssembly`

### 5. Windows

Callers of lane 1. Most of these files only pass the bound along.

`Lemmas/Transfer/DeadlineHeads`, `Lemmas/Healing/Compat/SlowCarry`, `Lemmas/Healing/Reset/ProposalAboveVotes`, `Lemmas/Healing/Report/WindowStatusCarry`, `Lemmas/Healing/Reset/CallFloorWindow`, `Lemmas/Healing/Reset/WindowConfDomain`, `Lemmas/Healing/Reset/WindowFastVotes`, `Lemmas/Healing/Reset/WindowSlowCarryEff`, `Lemmas/Service/WarmLockLines`, `Lemmas/Healing/Reset/DeadlinePrefixWindow`, `Lemmas/Healing/Reset/OlderFastStatusWindow`, `Lemmas/Healing/Reset/SlowCarryWindow`, `Lemmas/Healing/Reset/WindowHeldCarry`, `Lemmas/Healing/Reset/WindowProposerSupply`, `Lemmas/Healing/Reset/WindowRetainedCarry`, `Lemmas/Healing/Reset/WindowWarmCarry`, `Lemmas/Healthy/ProposerNodeFloorGuard`, `Lemmas/Service/WarmWindow`, `Lemmas/Healing/Reset/WindowStatusFamily`

### 6. Endpoints

`ACHealing` is a milestone statement with a count in it: change it as a statement, with a read-back. The witness run in `Realizable` needs a chain without requests.

`Milestones/Statements/Healing`, `Proofs/Correct/Realizable`, `Proofs/Correct/HealthyLive`, `Proofs/Correct/Main`
