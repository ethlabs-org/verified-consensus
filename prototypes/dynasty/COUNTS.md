# ePBS declarations that count finality votes or faults

Read from `origin/land/epbs-fgbudget` (27002d23ad), `FGBudget*` left out. Found by a text search for
the quorum number, the budget names and `faultCount`, in the statement or only in the proof; the
class comes from the file, the regime and the premises. The lemmas that decide a class were read, not
every entry. Lines are the length of the declaration, not the size of the edit.

**When the faults are counted.** Healthy proofs count faults at the end of the run, and the healthy
budget covers every table of a held chain, so they keep their shape. Sleepy and outage proofs also
use one set, the validators honest at the read or at the end of the run, inside old certificates.
With a changing set this fails (`later_faults_pass` in `LaterFaults.lean`). `left_row`, `justified_row` and
`finalized_row` in `ProtocolBlocks/Lemmas/FGChain/HonestRow` replace
it: the signer was honest when a block of the chain that holds its row was accepted, so it released
the row while honest, and the release is what the proofs read that go through a released row.
`held_att_released_before_of_cut` already asks for honesty only at a cut.

| class | declarations | lines | needs |
|---|---|---|---|
| healthy | 102 | 5274 | HonestPass and CertsAgree |
| sleepy/outage | 29 | 1865 | FaultyFail, through `left_row` |
| height | 1 | 138 | a block that keeps the height keeps the tables |
| other | 5 | 211 | none |
| store-level meet | 14 | 712 | takes the honest signer or quorum as a premise |

## healthy: HonestPass and CertsAgree

- `Lemmas/Healing/Compat/CarryRun.lean:72` `voterFinalized_comparable` (55)
- `Lemmas/Healing/Compat/CastDomain.lean:384` `cast_fg_honest_quorum` (7)
- `Lemmas/Healing/Compat/CastFinalized.lean:51` `slowCarry_castFinalized_of_sources` (37)
- `Lemmas/Healing/Compat/HealedSources.lean:129` `floor_refinedSource` (78)
- `Lemmas/Healing/Compat/HealedStatusFinal.lean:74` `cast_floor_source` (71)
- `Lemmas/Healing/Compat/JointCarry.lean:192` `castLine_viable` (40)
- `Lemmas/Healing/Compat/JointCarry.lean:232` `castFinalized_comparable` (64)
- `Lemmas/Healing/Compat/JointCarry.lean:628` `castFrameFinalized_comparable` (23)
- `Lemmas/Healing/Compat/JointCarry.lean:651` `castF_anc_or_ballotAbove` (34)
- `Lemmas/Healing/Compat/JointCarry.lean:685` `fgAtCast_of_sources` (27)
- `Lemmas/Healing/Compat/JointStatus.lean:78` `statusFinal_at_cast_of_attSources` (123)
- `Lemmas/Healing/Compat/JointStatus.lean:201` `statusFinal_at_cast_by` (16)
- `Lemmas/Healing/Compat/JointStatus.lean:217` `statusFinal_at_cast` (16)
- `Lemmas/Healing/Compat/JointStatus.lean:233` `statusFinalCase_of_sources` (16)
- `Lemmas/Healing/Compat/NextSlotDrained.lean:229` `highLock_F_split` (98)
- `Lemmas/Healing/Compat/OlderFastRun.lean:589` `proposerF_comparable_high` (22)
- `Lemmas/Healing/Compat/OlderFastRun.lean:729` `lockTarget_runExtends_proposal` (32)
- `Lemmas/Healing/Compat/ProposerStatusLine.lean:977` `seatTarget_above_F` (85)
- `Lemmas/Healing/Compat/SlowCarry.lean:1312` `slowCarry_domain_of_frameWindow` (78)
- `Lemmas/Healing/Compat/StatusFinal.lean:22` `statusFinalCase_of_resetFast` (19)
- `Lemmas/Healing/Compat/StatusFinal.lean:41` `statusFinalCase_of_resetFast_carry` (21)
- `Lemmas/Healing/Compat/StatusFinal.lean:62` `statusFinalCase_of_prior` (20)
- `Lemmas/Healing/Compat/WriteDomainBlock.lean:53` `writeFinalLine_of_lineTargets` (94)
- `Lemmas/Healing/FGLine.lean:80` `fg_line_viable_step` (35)
- `Lemmas/Healing/FGLine.lean:115` `fg_line_viableHead_step` (30)
- `Lemmas/Healing/HealedReadOld.lean:363` `healedLine_floor` (76)
- `Lemmas/Healing/Outcome/Viability.lean:815` `finalized_or_viable_at_call` (30)
- `Lemmas/Healing/Report/Frame.lean:260` `floor_anc_of_frameWindow` (38)
- `Lemmas/Healing/Report/Frame.lean:320` `healthy_horizon_below_intersection` (8)
- `Lemmas/Healing/Report/Frame.lean:376` `close_finality_row` (29)
- `Lemmas/Healing/Report/Frame.lean:464` `close_justification_of_high_line` (33)
- `Lemmas/Healing/Report/Frame.lean:1456` `close_viable_or_higher_report` (103)
- `Lemmas/Healing/Report/ProposalHeight.lean:229` `proposal_read_finalized_viable_tree` (34)
- `Lemmas/Healing/Report/ProposalHeight.lean:481` `proposal_read_walk_parent_viable` (14)
- `Lemmas/Healing/Report/ProposalHeight.lean:697` `own_proposal_height` (44)
- `Lemmas/Healing/Report/ProposalHeight.lean:741` `acHealing_proposal_height` (21)
- `Lemmas/Healing/Report/WindowStatusCarry.lean:294` `windowStatus_domain_at_viableHead` (57)
- `Lemmas/Healing/Report/WindowStatusCarry.lean:351` `windowStatus_domain_below_seed` (37)
- `Lemmas/Healing/Reset/CallFloorWindow.lean:37` `callFloor_head_common_of_window` (21)
- `Lemmas/Healing/Reset/CallFloorWindow.lean:58` `callFloor_head_comparable_of_window` (24)
- `Lemmas/Healing/Reset/CastWindow.lean:137` `fgAtCall_of_frameWindow` (31)
- `Lemmas/Healing/Reset/CastWindow.lean:168` `fgAtCast_of_frameWindow` (24)
- `Lemmas/Healing/Reset/FollowSource.lean:856` `emitted_target_viable_descendant` (26)
- `Lemmas/Healing/Reset/FollowSource.lean:882` `windowFastLock_viable_descendant` (46)
- `Lemmas/Healing/Reset/FollowSource.lean:991` `call_floor_or_viable_prefix` (30)
- `Lemmas/Healing/Reset/Rise.lean:37` `hj_le_cache_of_safe` (35)
- `Lemmas/Healing/Reset/Rise.lean:72` `fin_le_hj_of_signAt` (31)
- `Lemmas/Healing/Reset/Rise.lean:125` `report_row_of_above_hj` (37)
- `Lemmas/Healing/Reset/Rise.lean:162` `reset_of_high_report` (26)
- `Lemmas/Healing/Reset/Round.lean:92` `round_of_warm` (221)
- `Lemmas/Healing/Reset/Round.lean:347` `rise_signs` (271)
- `Lemmas/Healing/Reset/Round.lean:638` `reset_within_of_rise` (160)
- `Lemmas/Healing/Reset/Round.lean:798` `resetHealBudgetSupply_of_rise` (40)
- `Lemmas/Healing/Reset/SeedAssembly.lean:72` `horizon_honest_quorum` (24)
- `Lemmas/Healing/Reset/SeedAssembly.lean:111` `finalAnchorSeed_of_suppliers` (249)
- `Lemmas/Healing/Reset/Shares.lean:134` `resetHeight_le_hmax_after_service` (90)
- `Lemmas/Healing/Reset/Shares.lean:224` `held_fgBeforeCall_of_relay` (47)
- `Lemmas/Healing/Reset/Shares.lean:286` `fgBeforeCall_key_le_of_service` (28)
- `Lemmas/Healing/Reset/Shares.lean:314` `frameWindow_of_constant_key` (49)
- `Lemmas/Healing/Reset/Shares.lean:363` `exists_frameWindow_of_key_range` (49)
- `Lemmas/Healing/Reset/Shares.lean:419` `height_one_sign_of_held` (31)
- `Lemmas/Healing/Reset/Shares.lean:450` `height_one_sign_of_crossing` (11)
- `Lemmas/Healing/Reset/Shares.lean:461` `height_one_sign_of_high` (14)
- `Lemmas/Healing/Reset/Shares.lean:475` `signed_height_le_before_reset` (12)
- `Lemmas/Healing/Reset/Shares.lean:511` `hmax_le_of_no_reset` (15)
- `Lemmas/Healing/Reset/Shares.lean:526` `fgBeforeCall_height_range_of_no_reset` (18)
- `Lemmas/Healing/Reset/Shares.lean:548` `horizon_faults_below_intersection` (9)
- `Lemmas/Healing/Reset/Shares.lean:557` `exists_frameWindow_of_no_reset` (47)
- `Lemmas/Healing/Reset/Shares.lean:604` `exists_after_snapshot_reset_of_high` (20)
- `Lemmas/Healing/Reset/Shares.lean:648` `high_carried_row_signed_after_reset` (22)
- `Lemmas/Healing/Reset/Shares.lean:670` `high_crossing_signed_after_reset` (25)
- `Lemmas/Healing/Reset/Shares.lean:695` `reset_low_finality_at_call` (25)
- `Lemmas/Healing/Reset/SlowCarryWindow.lean:59` `olderSlowCarry_of_window` (80)
- `Lemmas/Healing/Reset/WindowFastVotes.lean:403` `fgAtCast_writtenLock` (56)
- `Lemmas/Healing/Reset/WindowFastVotes.lean:855` `fgAtCast_of_writtenAny` (56)
- `Lemmas/Healing/Reset/WindowFastVotes.lean:911` `fgAtCast_writtenAny` (14)
- `Lemmas/Healing/Reset/WindowStatusFamily.lean:128` `olderSlowCarry_of_window_seed` (29)
- `Lemmas/Healing/Reset/WindowStatusFamily.lean:870` `olderSlowCarry_of_window_status` (29)
- `Lemmas/Healthy/Finalized.lean:90` `final_window_covered` (66)
- `Lemmas/Healthy/Finalized.lean:190` `finalized_window_onChain` (83)
- `Lemmas/Healthy/FinalizedBefore.lean:30` `voterFinalized_comparable_before` (59)
- `Lemmas/Healthy/FullDomain.lean:38` `drained_faulty_lt_q` (13)
- `Lemmas/Healthy/NextSlotLine.lean:46` `castStore_lineReset` (34)
- `Lemmas/Healthy/NextSlotLine.lean:80` `castStore_lineReset_before` (29)
- `Lemmas/Healthy/ProposerFinalTransfer.lean:67` `proposer_finalized_below_reader` (139)
- `Lemmas/Healthy/ReadProtection.lean:1647` `final_window_reader_cache` (60)
- `Lemmas/Healthy/ReadProtection.lean:1759` `final_window_onChain_of_replay` (73)
- `Lemmas/Healthy/ReadProtection.lean:1832` `final_window_onChain` (36)
- `Lemmas/Healthy/ReadProtection.lean:1868` `final_window_onChain_of_healthy` (47)
- `Lemmas/Healthy/ReadProtection.lean:2283` `final_window_of_anchor_parents` (85)
- `Lemmas/Healthy/ViableLine.lean:33` `viableHead_of_line` (63)
- `Lemmas/Reductions/FinalHeight.lean:463` `final_height_of_drained_targets` (53)
- `Lemmas/Service/HeadsDrained.lean:129` `deadlineCast_floor` (47)
- `Lemmas/Service/HeadsDrained.lean:176` `proposal_mem_viableHeads_of_drained` (97)
- `Lemmas/Service/ParentHighRun.lean:567` `nextCastLine_of_slotBallots` (133)
- `Lemmas/Service/ParentHighRun.lean:700` `closeLine_of_slotBallots` (100)
- `Lemmas/Service/PostReset.lean:91` `postReset_entry_lock` (63)
- `Lemmas/Service/SharedViable.lean:61` `isViable_of_relay` (78)
- `Lemmas/Service/SharedViable.lean:338` `parentViable_of_cast` (56)
- `Lemmas/Service/SharedViable.lean:527` `parentViable_of_cast_frameWindow` (65)
- `Lemmas/Service/SharedViable.lean:592` `parentViable_of_cast_frameWindow_slot` (25)
- `Proofs/Correct/HealthyLive.lean:50` `final_read_of_window` (33)

## sleepy/outage: FaultyFail, through `left_row`

- `Lemmas/Healing/Outcome/OutageCallDomain.lean:31` `outage_fg_viable_at_call` (42)
- `Lemmas/Outage/Arming.lean:1758` `outage_fg_viable_of_live_fast` (21)
- `Lemmas/Outage/RestoredCarrier.lean:165` `restored_terminal_support` (64)
- `Lemmas/Outage/Timing.lean:635` `outage_fg_faults_lt` (6)
- `Lemmas/Outage/Timing.lean:641` `outage_fg_quorum_honest` (23)
- `Lemmas/Sleepy/AnchoredFrames.lean:49` `sleepy_quorum_honest` (11)
- `Lemmas/Sleepy/CastCarry.lean:80` `cast_root_compatible_with_origin` (41)
- `Lemmas/Sleepy/CastCarry.lean:1084` `origin_restricted_viability` (104)
- `Lemmas/Sleepy/CastCarry.lean:1188` `origin_domain_of_full_checks` (79)
- `Lemmas/Sleepy/CastCarry.lean:1999` `sleepy_votesBefore` (52)
- `Lemmas/Sleepy/RestrictedViable.lean:44` `anchoredCallFrames_of_sleepy` (41)
- `Lemmas/Sleepy/RestrictedViable.lean:85` `restricted_viable_line` (39)
- `Lemmas/SleepyRows/CastRoot.lean:37` `castRoot_comparable` (82)
- `Lemmas/SleepyRows/DeadlineViableSleepy.lean:63` `castStore_line` (41)
- `Lemmas/SleepyRows/DeadlineViableSleepy.lean:207` `deadline_sharedViable_sleepy` (150)
- `Lemmas/SleepyRows/DeadlineViableSleepy.lean:357` `proposal_finalized_viableTree_sleepy` (84)
- `Lemmas/SleepyRows/NextSlotViable.lean:128` `cast_proposal_viable` (57)
- `Lemmas/SleepyRows/OlderEventDomainSleepy.lean:230` `sleepy_quorum'` (12)
- `Lemmas/SleepyRows/ReadDomainProof.lean:52` `tipChild_viable` (31)
- `Lemmas/SleepyRows/ReadDomainProof.lean:175` `sleepy_quorum` (19)
- `Proofs/Correct/OutageReaderHeadDomain.lean:204` `outage_reader_terminal_support` (46)
- `Proofs/Correct/Persists.lean:1032` `outage_replay_faults_lt_q` (12)
- `Proofs/Correct/Persists.lean:1044` `outage_stopping_witness` (70)
- `Proofs/Correct/RestoredEarlyTimingLow.lean:136` `anc_of_height_ge` (49)
- `Proofs/Correct/RestoredFirstLate.lean:579` `late_parent_viable` (225)
- `Proofs/Correct/RestoredNamedEntryHeld.lean:195` `restored_early_timing_mid` (206)
- `Proofs/Correct/RestoredWalkHighArm.lean:44` `timing_of_current_slot_head` (86)
- `Proofs/Correct/RestoredWalkReady.lean:64` `viable_or_named_above` (73)
- `Proofs/Correct/RestoredWalkTiming.lean:718` `restored_cast_named_line_before_freeze` (99)

## height: a block that keeps the height keeps the tables

- `Lemmas/Healing/Reset/ProposalCross.lean:113` `proposal_crosses` (138)

## other: none

- `Lemmas/Outage/Timing.lean:584` `outage_fg_quorum_holder_of_charged` (51): unused in the end: only outage_cache_has_good_row calls it, and nothing calls that
- `Lemmas/SleepyRows/Adopt.lean:474` `exists_ready` (29): population, not finality votes
- `Lemmas/SleepyRows/NextSlotViable.lean:47` `sleepy_faults_half` (5): nothing outside its file calls it
- `Milestones/Statements/Healing.lean:68` `ACHealing` (36): statement; HonestPass and CertsAgree
- `Proofs/Correct/Realizable.lean:464` `outage_run` (90): witness run; needs a request-free chain

## store-level meet: takes the honest signer or quorum as a premise

- `Lemmas/Batch/LineDomain.lean:235` `highEntries_comparable_of_line` (25)
- `Lemmas/Batch/LineDomain.lean:260` `lineReset_of_store` (18)
- `Lemmas/Healing/Compat/CastDomain.lean:109` `cast_left_entry_row` (16)
- `Lemmas/Healing/Compat/CastDomain.lean:152` `walkDomain_of_frozen_rows` (46)
- `Lemmas/Healing/Compat/CastDomain.lean:265` `cast_walk_domain_of_rows` (83)
- `Lemmas/Healing/Compat/ConfWalkDomain.lean:108` `walkDomain_of_frozen_rows_supported` (48)
- `Lemmas/Healing/Compat/ConfWalkDomain.lean:156` `cast_walk_domain_of_rows_supported` (93)
- `Lemmas/Healing/Report/Frame.lean:1159` `crossing_row` (65)
- `Lemmas/Healing/Reset/CallStore.lean:1062` `accepted_height_of_parent_or_rows` (20)
- `Lemmas/Healing/Reset/Seed.lean:363` `anchor_height_of_parent_rows` (52)
- `Lemmas/Healthy/FullDomain.lean:51` `viable_or_child` (76)
- `Lemmas/Healthy/ReadProtection.lean:1915` `accepted_anchor_step` (45)
- `Lemmas/Reductions/FinalHeight.lean:379` `final_height_of_served_targets` (50)
- `Lemmas/Service/SharedViable.lean:139` `parent_mem_viableHeads_of_line` (75)
