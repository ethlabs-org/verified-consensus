| Patch | Weakened rule | Outcome | Proofs the kernel rejects | Proof scripts that fail | The first of them |
|---|---|---|---|---|---|
| `waitPayload` | a vote neither waits for a missing payload nor retreats below it | not used, in the joint build | 94 | 12 | `tryHead_cast`, `tryHead_extends_of_full_prefix_ready`, `tryHead_full_ready` |
| `blockWaitsPayload` | a block does not wait for the payload of a parent it binds FULL | not used, in the joint build | 25 | 7 | `Calm.pendOK`, `PendingOK.congr`, `PendingOK.envFrame` |
| `receiptFresh` | a fresh FULL edge needs no separate payload receipt | not used, in the joint build | 19 | 8 | `freshFullReady_agree`, `freshFull_proposalReady`, `freshFull_proposalReady_of_service` |
| `receiptReady` | a held envelope counts as received payload, without the separate receipt | never applies | 80 | 59 | `Calm.pendOK`, `EnvFrame.ready`, `PendingOK.congr` |
| `fullHeldTest` | the status choice does not test the envelope again | not used, in the joint build | 20 | 5 | `chooses_full`, `headReadAtCut_extends_of_majority`, `headReadAtCut_extends_of_wildcardCover` |
| `voteNoEarly` | never vote before the deadline | not used, in the joint build | 94 | 6 | `early_cast_target_slot`, `tryHead_extends_of_full_prefix_ready`, `tryHead_idle` |
| `voteAnyEarly` | vote at the first chance, for any head | used | 94 | 6 | `early_cast_target_slot`, `tryHead_extends_of_full_prefix_ready`, `tryHead_idle` |
| `voteLate` | also vote after the deadline | used | 94 | 10 | `step_head_extends_of_armed_lock`, `tick_deadlineGuard`, `tick_deadline_voted` |
| `voteTwice` | no check that the slot already has a vote | used | 94 | 10 | `EmitOnce.tryHead`, `head_tally_of_tryHead`, `tick_deadlineGuard` |
| `voteUnjoined` | vote right after a restart | used | 94 | 9 | `tick_deadlineGuard`, `tick_deadline_voted`, `tryHead_cast` |
| `ownSlotStatus` | a vote may name FULL or EMPTY of a block of its own slot | used | 15 | 10 | `AC.early_support_receipts`, `headStamp_agree`, `headStamp_lt_iff` |
| `laterHead` | a vote may name a block of a later slot | used | 15 | 9 | `AC.early_support_receipts`, `headStamp_agree`, `headStamp_lt_iff` |
| `fullVoteNoPayload` | a FULL vote counts before the payload is held | not used, in the joint build | 21 | 15 | `AC.early_support_receipts`, `castReady_of_early_cut`, `cast_full_checks_of_early_cut` |
| `mergeNothing` | ignore the votes a proposal declares | used | 12 | 2 | `cast_heads_eq_merge`, `views_walkAgree` |
| `mergeUnchecked` | count declared votes without a pool vote | used | 12 | 5 | `cast_above_origin_of_domain`, `cast_heads_eq_merge`, `supported_target_slot` |
| `mergeUnresolved` | count declared support whose head is not held | used | 12 | 4 | `cast_heads_eq_merge`, `supported_target_slot`, `views_support` |
| `mergeSlot` | merge declared votes of any slot | covered by another check | 8 | 4 | `merge_congr`, `merge_held`, `merge_support` |
| `equivProof` | a declared vote needs the vote itself; two others of the signer do not back it | used | 36 | 16 | `AC.stamped_head_of_retained`, `counts_seat`, `headIn_receive` |
| `anyProposal` | use the proposal also when the slot has a second one | not used, in the joint build | 12 | 1 | `uniqueProposal_of_castReceipts` |
| `noteNothing` | (nearly) do not record proposals before processing their parts | not used, in the joint build | 5 | 3 | `noteProposals_of_not_item`, `noteProposals_receipts`, `noteProposals_source` |
| `poolOld` | accept votes and ballots of any past slot | not used, in the joint build | 17 | 3 | `receive_head_window`, `receive_pool`, `receive_ptc_window` |
| `poolFuture` | accept votes and ballots of a future slot | covered by another check | 17 | 2 | `headsLe_receive`, `receive_pool` |
| `poolThree` | keep three votes of a signer per slot | used | 17 | 3 | `emit_facts`, `receive_of_headHeld`, `receive_pool` |
| `poolOne` | keep one vote of a signer per slot | used | 17 | 2 | `emit_facts`, `receive_pool` |
| `noFreeze` | the voter also walks to blocks that came after the freeze | used | 107 | 9 | `AC.walkDomain_of_status`, `CastReady.lineWalked`, `cast_domain_of_restricted` |
| `freezeNoProposalPath` | the proposal does not bring its ancestors | used | 107 | 9 | `AC.walkDomain_of_status`, `CastReady.lineWalked`, `cast_domain_of_restricted` |
| `noFallback` | no fallback to the whole tree | not used, in the joint build | 107 | not run |  |
| `fullFreeze` | a payload that came after the freeze may be used for FULL | not used, in the joint build | 106 | not run |  |
| `startStatus` | no status choice at a start block outside the frozen tree | not used, in the joint build | 106 | not run |  |
| `freshAny` | a voter enters FULL of the previous slot without receipts before the freeze | used | 19 | 3 | `freshFullReady_of_uniqueProposal_line`, `freshFull_proposalReady`, `freshFull_proposalReady_of_service` |
| `freshNoBinding` | the proposal binding FULL does not replace the receipts | used | 19 | 3 | `freshFullReady_of_uniqueProposal_line`, `freshFull_proposalReady`, `freshFull_proposalReady_of_service` |
| `freshNoException` | no exception for FULL when EMPTY is not viable | not used, in the joint build | 106 | not run |  |
| `domainNoPayload` | the walk enters FULL without the payload | used | 71 | 38 | `AC.walkDomain_of_status`, `CastReady.lineWalked`, `anchor_full` |
| `domainNoChild` | a status is viable without a viable child that binds it | used | 71 | 22 | `AC.walkDomain_of_status`, `CastReady.lineWalked`, `castViableLine_of_resolved_domain` |
| `walkNoMajority` | the walk enters any child, without a majority | used | 5 | 4 | `headWalk_edge_best`, `headWalk_extends`, `headWalk_tip_has_no_eligible_child` |
| `walkNoProposal` | no exception for the proposal of the current slot | used | 5 | 4 | `headWalk_edge_best`, `headWalk_extends`, `headWalk_tip_has_no_eligible_child` |
| `walkNoViableStop` | the walk may stop at a block that is not viable | used | 5 | 4 | `headWalk_edge_best`, `headWalk_extends`, `headWalk_tip_has_no_eligible_child` |
| `tieLargest` | ties go to the larger root | not used, in the joint build | 5 | 4 | `headWalk_edge_best`, `headWalk_extends`, `headWalk_tip_has_no_eligible_child` |
| `wildNone` | double voters score for no block | used | 15 | 9 | `Declaration.card_supporters`, `confirms_of_score`, `exists_score_set` |
| `wildAll` | double voters count also in confirmations | used | 15 | 9 | `Declaration.card_supporters`, `confirms_of_score`, `exists_score_set` |
| `newerAlwaysFull` | previous slot: always FULL when the payload is held | used | 20 | 5 | `chooseStatus_of_prefix_scores`, `headReadAtCut_extends_of_majority`, `headReadAtCut_extends_of_wildcardCover` |
| `newerAlwaysEmpty` | previous slot: always EMPTY when EMPTY is possible | used | 20 | 6 | `chooseStatus_of_prefix_scores`, `chooses_full`, `headReadAtCut_extends_of_majority` |
| `newerNoPtc` | the payload committee never decides; a tie is EMPTY | not used, in the joint build | 20 | 1 | `chooses_full` |
| `newerTieFull` | the payload committee never decides; a tie is FULL | not used | 20 | 2 | `chooses_full`, `split_replay` |
| `newerNoVotes` | only the payload committee decides, votes do not | used | 20 | 6 | `chooseStatus_of_prefix_scores`, `chooses_full`, `headReadAtCut_extends_of_majority` |
| `ownStatus` | also choose a status for a block of the current slot | used | 20 | 9 | `chooseStatus_congr`, `chooseStatus_of_prefix_scores`, `chooseStatus_slot` |
| `olderAnyFull` | older blocks: FULL needs no majority | used | 14 | 1 | `split_replay` |
| `olderNoCompare` | older blocks: FULL need not have as many votes as EMPTY | used | 14 | 9 | `chooseStatus_of_carried_cover`, `chooseStatus_of_majority`, `chooseStatus_of_prefix_scores` |
| `olderAlwaysEmpty` | older blocks: always EMPTY when EMPTY is possible | used | 14 | 8 | `chooseStatus_of_carried_cover`, `chooseStatus_of_majority`, `chooseStatus_of_prefix_scores` |
| `childDigest` | a child binds FULL with any payload digest | used | 119 | 26 | `ballot_cover`, `cast_fullLine_ready_of_floor_at`, `collect_prefix_of_edge` |
| `childSlot` | a child may have an older slot | used | 137 | 59 | `ballot_cover`, `candidate_of_gate_ballot`, `castFrame_line` |
| `ptcNever` | the payload committee does not vote | not used, in the joint build | 77 | 2 | `ptc_tick`, `tick_ptc` |
| `ptcTwice` | a member may vote twice in a slot | not used | 77 | 2 | `ptc_tick`, `tick_ptc` |
| `ptcAlwaysYes` | members always vote YES | not used | 1 | 0 |  |
| `ptcAlwaysNo` | members always vote NO | not used | 1 | 1 | `payloadBallot_yes` |
| `ptcLate` | late ballots count on both sides | used | 2 | 1 | `ptcSeat_views` |
| `ptcPair` | a member that voted twice does not count for the proposal’s side | used | 2 | 1 | `ptcSeat_views` |
| `ptcProposerPair` | the proposer counts a member that voted both ways as YES | used | 1 | 1 | `ptcSeat_views` |
| `ptcNoBinding` | the proposal’s choice does not affect how late ballots count | used | 2 | 1 | `ptcSeat_views` |
| `expiryPlain` | a fast lock always lives c slots | not used, in the joint build | 4 | 2 | `slot_add_two_le_fastExpiry`, `slot_le_fastExpiry` |
| `expiryLong` | a fast lock lives as long as a slow one | not used | 4 | 2 | `slot_add_two_le_fastExpiry`, `slot_le_fastExpiry` |
| `expiryNoCap` | no upper limit on a fast lock | used | 4 | 3 | `fastExpiry_le`, `slot_add_two_le_fastExpiry`, `slot_le_fastExpiry` |
| `neverExpire` | locks never expire | used | 10 | 3 | `exists_live`, `live_of_live`, `mem_live` |
| `lockNoEnvelope` | a FULL lock stays FULL also without the envelope | never applies | 10 | 8 | `anchor_full`, `anchor_full_in_domain`, `exists_live` |
| `lockNotMoved` | a lock stays on a target that is not viable or lacks its payload | used | 10 | 8 | `anchor_full`, `anchor_full_in_domain`, `exists_live` |
| `noAnchor` | the walk starts at the finalized block; locks do not veto | used | 11 | 11 | `anchor_cases`, `anchor_congr`, `anchor_full` |
| `noVeto` | a lock never vetoes | used | 10 | 9 | `comparable_of_not_veto`, `covers_regular`, `not_veto_of_locksOn` |
| `unlockNever` | votes never move a lock | used | 5 | 2 | `unlock_keeps_armed_lock`, `unlock_locks` |
| `unlockCurrent` | also move locks of the counted slot | used | 5 | 3 | `lockP_unlock`, `unlock_keeps_armed_lock`, `unlock_locks` |
| `unlockNoEquiv` | double voters do not count against a lock | used | 5 | 2 | `unlock_keeps_armed_lock`, `unlock_locks` |
| `confHalf` | confirm at exactly half of the voters | used | 29 | 14 | `SlotRead.counted`, `early_regular_genesis`, `lockStep_regular` |
| `confLate` | count votes resolved after the support cutoff | used | 68 | 18 | `AC.regular_saved_tally`, `AC.slow_regular_saved`, `AC.tick_regular_tally` |
| `confOwnStatus` | confirm FULL or EMPTY of a block in its own slot | used | 40 | 8 | `candidate_of_gate_ballot`, `candidate_refinedBelow`, `early_regular_genesis` |
| `confNever` | no regular confirmation | used | 77 | 60 | `AC.tick_regular_read_fields`, `AC.tick_regular_tally`, `AC.tick_saved` |
| `recordRollback` | the record may move back | used | 102 | 8 | `extends_record`, `live_le_unvetoed_record`, `record_latest_onLine` |
| `genesisLock` | a lock on genesis is allowed | not used, in the joint build | 68 | 4 | `regular_arms_slow_lock`, `regular_confirms_of_majority`, `regular_fast_lock_of_unanimous` |
| `lockVetoed` | write locks also on vetoed targets | used | 68 | 5 | `covers_regular`, `lockChain_regular`, `regular_arms_slow_lock` |
| `vetoNotRecord` | a vetoed result still becomes the record | used | 68 | 5 | `covers_regular`, `regular_confirms_of_majority`, `regular_lc` |
| `fastThird` | a fast lock at a third of the committee | used | 68 | 4 | `lockStep_regular`, `regular_confirms_of_majority`, `regular_fast_lock_of_unanimous` |
| `noFastLock` | the confirmation writes no fast lock | used | 68 | 12 | `covers_regular`, `lockChain_regular`, `lockPost_regular` |
| `noSlowLock` | no slow locks | used | 68 | 11 | `AC.slow_regular_saved`, `covers_regular`, `lockChain_regular` |
| `slowAtOnce` | a slow lock without earlier confirmations | used | 68 | 2 | `AC.slow_regular_saved`, `regular_arms_slow_lock` |
| `optNever` | no optimistic confirmation | not used, in the joint build | 36 | 6 | `cond_of_optimisticSelect`, `optimistic_rerun`, `optimistic_tally_of_selection` |
| `optHalf` | optimistic confirmation at half of the committee | only with optimistic confirmation | 36 | 6 | `SlottedConfirmation.support`, `actual_quorum_of_optimisticSelect`, `optimistic_quorum_at_call` |
| `optNoVeto` | optimistic confirmation ignores the locks | only with optimistic confirmation | 36 | 6 | `covers_select`, `lockChain_select`, `locksOn_optimistic_select` |
| `optLate` | optimistic confirmation also after the cutoff | only with optimistic confirmation | 36 | 13 | `batch_optimistic_origin_age`, `cond_of_optimisticSelect`, `lockStep_optimistic` |
| `optUnjoined` | optimistic confirmation right after a restart | only with optimistic confirmation | 36 | 6 | `cond_of_optimisticSelect`, `optimistic_rerun`, `optimistic_tally_of_selection` |
| `optNoLock` | optimistic confirmation writes no lock | only with optimistic confirmation | 56 | 10 | `AC.step_slow_locks_of_ne_tick`, `AC.tryHead_slow_locks`, `covers_optimistic` |
| `readRecordOnly` | the output is the record, whatever the head is | used | 14 | 8 | `confirmed_spec`, `confirmed_tip_below_head`, `confirmed_tip_geometry` |
| `readHeadOnly` | the output is the head, whatever the record is | used | 14 | 4 | `confirmedReadAtCut_record_or_floor`, `extends_refinedTip_of_record_and_anchor`, `node_forward_of_comparable_writes` |
| `sourceOldLock` | finality votes may follow a fast lock of any age | open | 5 | 4 | `attest_source_lock`, `report_of_viable_stored`, `report_source_lock` |
| `sourceSlowLock` | finality votes may follow a slow lock | used | 5 | 4 | `attest_source_lock`, `report_of_viable_stored`, `report_source_lock` |
| `sourceUnjoined` | finality votes right after a restart | not used, in the joint build | 5 | 3 | `attest_source_lock`, `report_of_viable_stored`, `sourceProvenance` |
| `proposeUnjoined` | propose right after a restart | used | 72 | 3 | `proposal_act`, `propose_act_views`, `ready_proposer_proposes` |
| `proposeNoVotes` | the proposal declares no votes | used | 72 | 1 | `propose_act_views` |
| `proposeEmpty` | a proposer always binds its parent EMPTY | used | 72 | 2 | `proposal_act`, `proposal_parent_ready` |
| `ownBidOnly` | a proposer never takes an outside bid | not used, in the joint build | 72 | 3 | `proposal_bid`, `proposal_self_digest`, `propose_self_bid` |
| `bidAnySlot` | a proposer may take a bid for another slot | used | 72 | 3 | `proposal_bid`, `proposal_self_digest`, `propose_self_bid` |
| `bidSlotUnchecked` | accept a block whose bid is for another slot | used | 21 | 4 | `CastAppend.ingest`, `ingestLog_state`, `ingest_envelopes_subset` |
| `noCollateral` | bid without the collateral | not used | 46 | 1 | `CastAppend.act` |
| `noOffer` | builders send no bids | not used, in the joint build | 46 | 1 | `CastAppend.act` |
| `releaseNoVotes` | a builder releases without votes for the block | not used | 39 | 2 | `QuietRelease.later_same`, `queued_envelope_check` |
| `releaseLate` | a builder releases also after its deadline | not used | 39 | 2 | `QuietRelease.later_same`, `queued_envelope_check` |
| `releaseTwice` | a builder may release twice in a slot | used | 39 | 1 | `quiet_of_fired` |
| `releaseNever` | no payload is ever released | not used, in the joint build | 39 | 3 | `QuietRelease.later_same`, `queued_envelope_check`, `released_of_quiet` |
| `releaseUnreserved` | an eager builder releases for any block with its bid | not used | 39 | 0 |  |
| `ownFirstBuild` | a proposer may release for any of its blocks of the slot | not used, in the joint build | 39 | 1 | `released_of_quiet` |
| `payNoEvidence` | proposals carry no payment evidence | not used, in the joint build | 1 | 0 |  |
| `payCount` | payment evidence needs no vote count | not used | 1 | 0 |  |
| `payNoCertificates` | nodes keep no payment certificates | not used, in the joint build | 21 | 1 | `ingestLog_state` |
| `checksNone` | nodes keep no record of release checks | not used | 39 | 2 | `queued_envelope_check`, `release_checks_retained` |
| `noReservation` | eager builders reserve no block | not used, in the joint build | 21 | 1 | `ingestLog_state` |
| `envelopeUnbound` | a block may carry an envelope that does not belong to its parent | used | 21 | 4 | `CastAppend.ingest`, `ingestLog_state`, `ingest_envelopes_subset` |
| `payloadDigestUnchecked` | accept a block that names a wrong payload digest | used | 21 | 5 | `CastAppend.ingest`, `ingestLog_state`, `ingest_envelopes_subset` |
| `carriedUnchecked` | accept a block without checking what it carries | used | 21 | 4 | `CastAppend.ingest`, `ingestLog_state`, `ingest_envelopes_subset` |
| `futureAccepted` | accept future HEAD votes at the door | covered by another check | 24 | 14 | `CQ.act`, `CQ.publish`, `CQ.release` |
| `futureBlock` | accept blocks of future slots | used | 24 | 13 | `CQ.act`, `dutyStep_propose`, `ingestLog_cases` |
| `waitParent` | a block does not wait for a missing parent | used | 25 | 3 | `PendingOK.congr`, `PendingOK.envFrame`, `ingestLog_itemLogged` |
| `declSlot` | keep declared votes of any slot | covered by another check | not run | not run |  |
| `declSubset` | declared support need not be declared as held | not used, in the joint build | not run | not run |  |
| `genesisEnvelope` | accept a payload for genesis | used | 60 | not run |  |
| `envelopeTwice` | store an envelope again | not used, in the joint build | 60 | not run |  |
| `forwardNoBlocks` | no signed forwarding of accepted blocks | used | 8 | 3 | `publish_closed`, `qpair_foldl`, `wpair_queueAccepted` |
| `forwardNoMessages` | no signed forwarding of votes, ballots, bids and envelopes | used | 8 | 5 | `CQ.publish`, `WQ.publish`, `publish_closed` |
| `offchainReceive` | retry waiting blocks at once also inside a tick | open | 7 | 5 | `final_record`, `recordOwnLog_state`, `recordOwn_blocked` |
| `ledgerNoPayload` | the ledger leaves out payloads | not used, in the joint build | 6 | 1 | `finalized_prefix` |
| `ledgerAnyPayload` | the ledger also contains payloads of EMPTY blocks | used | 6 | 1 | `finalized_prefix` |
| `restartNoWait` | a restarted node is active at once | used | 28 | 17 | `batch_joined_of_healthy`, `cast_awakeOnClosed`, `close_joined` |
| `restartDropLocks` | a restart loses the locks | used | 26 | 25 | `AC.step_slow_locks_of_ne_tick`, `covers_step`, `cutOK_atCut` |
| `restartKeepPools` | a restart keeps the votes and ballots | not used, in the joint build | 15 | 13 | `atCut_succ_restart`, `atCut_succ_restart_ptc`, `cutOK_atCut` |
| `restartDropSaved` | a restart loses the saved confirmations | not used, in the joint build | 6 | 5 | `AC.step_saved`, `savedRow_lift`, `savedRow_succ` |
