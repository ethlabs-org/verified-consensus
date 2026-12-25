| Patch | Weakened rule | Proofs the kernel rejects | Proof scripts that fail | The first of them |
|---|---|---|---|---|
| `voteNoEarly` | never vote before t_s + Δ | 1 | 1 | `tryVote_core` |
| `voteAnyEarly` | vote at the first chance, for any head | 1 | 1 | `tryVote_core` |
| `voteNoUnlock` | do not unlock before voting | 1 | 1 | `tryVote_core` |
| `voteTwice` | no check that the slot already has a vote | 1 | 1 | `tryVote_core` |
| `voteLate` | also vote after t_s + Δ | 1 | 1 | `tryVote_core` |
| `voteUnjoined` | vote right after a restart | 1 | 1 | `tryVote_core` |
| `domainNoFallback` | no fallback to the whole tree | 4 | 3 | `voteDomain_eq_of_viable`, `voteDomain_eq_tree_of_not_viable`, `voterBlockTree_subset_voteDomain` |
| `domainWholeTree` | vote on any held block, also late ones | 4 | 4 | `voteDomain_eq_of_viable`, `voteDomain_eq_tree_of_not_viable`, `voteDomain_subset_tree` |
| `treeNoProposalPath` | the proposal does not bring its ancestors | 54 | 10 | `voterBlockTree_closed`, `voterBlockTree_anc`, `winner_voter_tree` |
| `mergeNothing` | ignore the votes a proposal declares | 13 | 8 | `mergedVoteView_votes_slot`, `merged_votes_of_early`, `opponents_eq_of_merged` |
| `mergeUnchecked` | count declared votes without a pool vote | 13 | 6 | `merged_declared_backing`, `merged_declared_backing_at_vote_slot`, `opponents_eq_of_merged` |
| `mergeNoEquivProof` | count a declared vote only if the pool holds it | 5 | 5 | `merged_declared_backing`, `merged_declared_backing_at_vote_slot`, `count_declared_core` |
| `mergeAnyProposal` | merge also when the slot has two proposals | 6 | 2 | `opponents_eq_of_merged`, `view_agree_window_before` |
| `mergeNoSlotTest` | support entries may name a head of the current slot | 4 | 0 |  |
| `noFreeze` | freeze the view only at the vote time | 13 | 11 | `merged_votes_of_early`, `opponents_subset_of_merged`, `carried_cover` |
| `admitThree` | keep up to three votes of a validator per slot | 11 | 2 | `admitVote_poolOK`, `admitVote_held` |
| `admitOne` | keep only one vote of a validator per slot | 11 | 1 | `admitVote_held` |
| `admitOld` | admit votes of any past slot | 11 | 6 | `admitVote_held`, `admitVote_nodup`, `mem_admitVote_pool` |
| `resolveLaterHead` | a vote may name a block of a later slot | 3 | 2 | `resolutionTime_elim`, `resolutionTime_lt_iff` |
| `payloadNoCap` | a block may declare three votes of a validator | 7 | 1 | `proposal_payload_valid_from` |
| `payloadDup` | a block may declare a vote twice | 7 | 1 | `proposal_payload_valid_from` |
| `expiryPlain` | a fast lock always lives c slots | 2 | 0 |  |
| `expiryLong` | a fast lock lives as long as a slow one | 2 | 2 | `fastExpiry_floor`, `fastExpiry_le` |
| `expiryNoCap` | no upper limit on a fast lock | 2 | 2 | `fastExpiry_floor`, `fastExpiry_le` |
| `neverExpire` | locks never expire | 26 | 26 | `fastExpiry_floor`, `fastLock_mem_updateConfirmation_of_select`, `floorWith_liveLocks` |
| `locksNotMoved` | a lock stays on a block that is no longer viable | 41 | 37 | `liveLockBlock_ancestorCandidate`, `fastLock_mem_updateConfirmation_of_select`, `floorWith_liveLocks` |
| `noAnchor` | the walk starts at the finalized block, not at the lock | 3 | 3 | `getAnchor_eq_deepest_union`, `getAnchor_mem_union`, `toFG_source_below_lock_or_finalized` |
| `noVeto` | a lock never vetoes a confirmation | 4 | 4 | `exists_of_conflictsWithLock`, `not_conflictsWithLock_of_anc`, `LockInv.update` |
| `unlockNoEquiv` | equivocators do not count against a lock | 2 | 2 | `opponents_subset_compl`, `unlock_compatible` |
| `unlockNever` | votes never move a lock | 7 | 3 | `floorWith_unlock`, `mem_step_locks_of_keep_view`, `unlock_compatible` |
| `unlockCurrent` | also move locks of the current slot | 7 | 4 | `floorWith_unlock`, `mem_step_locks_of_keep_view`, `unlock_compatible` |
| `addKeepsOld` | expired locks are not removed | 11 | 11 | `fastLock_mem_updateConfirmation_of_select`, `floorWith_addLocks`, `mem_step_locks_of_keep_view` |
| `confHalf` | confirm at exactly half of the voters | 25 | 6 | `getConfirmation_eq_of_upper`, `result_majority`, `update_extends_of_resolved_votes` |
| `confNoEquiv` | equivocators count as supporters | 10 | 9 | `confirmationScore_le_fastCounted`, `le_confirmationScore`, `result_majority` |
| `confLateVotes` | count votes that were resolved after t_s + 2Δ | 10 | 10 | `confirmationScore_le_fastCounted`, `le_confirmationScore`, `result_majority` |
| `recordRollback` | the record may move back to an ancestor | 11 | 7 | `updateLatestConfirmed_recAbove`, `LockInv.optimistic`, `LockInv.update` |
| `pathGenesis` | a lock on genesis is allowed | 31 | 5 | `fast_update_of_unvetoed`, `update_extends_of_resolved_votes`, `toFG_candidate_pre_within_primed_at'` |
| `fastThird` | a fast lock at a third of the committee | 4 | 2 | `FastTest.half_fastCounted`, `fast_update_of_finalized_at` |
| `vetoNotRecord` | a vetoed result still becomes the record | 8 | 3 | `updateConfirmation_latestConfirmed_of_some`, `updateConfirmation_latestConfirmed_of_veto`, `acOnTick_update_record` |
| `lockVetoed` | write locks also on vetoed blocks | 8 | 1 | `updateConfirmation_locks_of_some` |
| `noFastLock` | the update writes no fast lock | 8 | 1 | `updateConfirmation_locks_of_some` |
| `noSlowLock` | no slow locks | 8 | 1 | `updateConfirmation_locks_of_some` |
| `slowAtOnce` | a slow lock without k−1 earlier confirmations | 8 | 1 | `updateConfirmation_locks_of_some` |
| `optHalf` | optimistic confirmation at half of the committee | 5 | 1 | `optimisticSelect_pass` |
| `optNoVeto` | optimistic confirmation ignores the locks | 5 | 1 | `optimisticSelect_not_conflicts` |
| `optLate` | optimistic confirmation also after t_s + 2Δ | 5 | 1 | `optimisticSelect_time_lt` |
| `optUnjoined` | optimistic confirmation right after a restart | 5 | 1 | `optimisticSelect_joined` |
| `optNoLock` | optimistic confirmation writes no lock | 7 | 2 | `optimisticConfirmation_locks_of_some`, `LockInv.optimistic` |
| `optNoRecord` | optimistic confirmation does not move the record | 7 | 5 | `tryVote_state`, `optimisticConfirmation_latestConfirmed_of_some`, `optimisticConfirmation_locks_of_some` |
| `readRecordOnly` | the output is the record, whatever the head is | 4 | 4 | `acConfirmed_lower`, `acConfirmed_eq`, `confirmed_below_record` |
| `readHeadOnly` | the output is the head, whatever the record is | 4 | 4 | `acConfirmed_lower`, `acConfirmed_eq`, `confirmed_below_record` |
| `scoreNoEquiv` | equivocators give no score to a block | 2 | 1 | `isBest_of_cover` |
| `walkNoMajority` | the walk enters any child, without a majority | 7 | 2 | `isBest_transfer`, `old_child_ineligible_of_views` |
| `walkNoProposal` | no exception for the proposal of the current slot | 7 | 2 | `isBest_transfer`, `stop_core` |
| `walkNoViableStop` | the walk may stop on a block that is not viable | 7 | 5 | `isBest_transfer`, `isBest_transfer_low`, `getHead_viableHead` |
| `tieLargest` | ties go to the larger root | 18 | 1 | `exists_isBest` |
| `proposeNoUnlock` | the proposer does not unlock | 5 | 2 | `acProposal_data`, `acProposal_head` |
| `proposeNoVotes` | the proposal declares no votes | 5 | 1 | `acProposal_data` |
| `proposeUnjoined` | propose right after a restart | 5 | 2 | `acProposal_none_iff`, `acProposal_head` |
| `proposeDupAtts` | repeat finality votes that the chain already has | 6 | 2 | `proposal_crosses`, `proposal_rows_placed_from` |
| `sourceOldLock` | finality votes may follow an old fast lock | 2 | 1 | `fgSource_eq_candidates` |
| `sourceSlowLock` | finality votes may follow a slow lock | 2 | 1 | `fgSource_eq_candidates` |
| `sourceUnjoined` | finality votes right after a restart | 3 | 3 | `acToFG_result`, `acToFG_state`, `report_of_compatible_candidate_of_run` |
| `sourceNoViable` | no test that a viable tree exists | 2 | 1 | `fgSource_eq_candidates` |
| `deepUnaged` | a deep source needs no age | 2 | 1 | `fgSource_eq_candidates` |
| `deepGenesis` | genesis may be a deep source | 2 | 1 | `fgSource_eq_candidates` |
| `finPairAlways` | send the finality pair without asking the record | 5 | 2 | `aggregation`, `finalityPair_spec` |
| `finPairNoPending` | no finality pair for an older pending height | 5 | 1 | `finalityPair_spec` |
| `permitTimeout` | finality pair also after a timeout at that height | 5 | 2 | `not_slashable_of_tracks`, `row_of_report_at` |
| `heightNoLock` | sign a height although locked on another block | 2 | 2 | `createAtt_eq_none`, `heightPair_some` |
| `heightRepeat` | sign again for the same entry | 2 | 2 | `createAtt_eq_none`, `heightPair_some` |
| `heightNoTimeout` | never sign a timeout | 2 | 1 | `createAtt_eq_none` |
| `justifyFree` | justify without a finalized predecessor | 4 | 2 | `justifies_iff`, `justify_of_target_pending` |
| `timeoutNow` | time out at once | 4 | 2 | `timesOut_iff`, `step_entry` |
| `timeoutNever` | never time out | 4 | 2 | `timesOut_iff`, `step_entry` |
| `keepPending` | keep two pending heights | 5 | 4 | `invariant_step`, `step_cases`, `heightEvents_cases` |
| `noPrune` | keep finalized heights as pending | 1 | 1 | `finalizePrune_eq` |
| `attOldRefused` | refuse finality votes from older heights | 5 | 3 | `step_shape`, `rows_prog`, `proposal_crosses` |
| `slotNotIncreasing` | a child may have an older slot | 1 | 1 | `stateTransition_eq_some` |
| `viableNoJust` | a viable block need not extend the justified one | 15 | 13 | `isViable_iff`, `isViable_of_entries_below`, `viable_descendant` |
| `viableTopOnly` | only blocks at the greatest height are viable | 15 | 14 | `isViable_iff`, `cache_acceptance`, `isViable_of_entries_below` |
| `viableAll` | every block is viable | 15 | 11 | `isViable_iff`, `cache_acceptance`, `isViable_of_entries_below` |
| `finNoViable` | accept a finalization without a viable descendant | 3 | 1 | `updateFinality_F` |
| `finNotBelowJ` | accept a finalization that is not below the justified block | 3 | 2 | `updateFinality_spec`, `updateFinality_F` |
| `justNotAboveF` | accept a justification that does not extend the finalized block | 3 | 3 | `updateFinality_spec`, `updateFinality_F`, `hj_updateFinality` |
| `keepRivals` | accept blocks that do not extend the finalized one | 5 | 3 | `honest_block_accepted_from`, `onBlock_eq_some`, `OnBlockLaw.stock` |
| `noBlockAtts` | finality votes in blocks do not enter the pool | 5 | 2 | `onBlock_eq_some`, `OnBlockLaw.stock` |
| `blockFuture` | accept blocks of future slots | 33 | 7 | `onBlock_chain`, `onBlock_cuts`, `NInv.onBlock` |
| `relayNoWrapper` | no signed forwarding of accepted blocks | 11 | 5 | `queueAccepted_forwards_mono`, `pendingReady_queueAccepted`, `queueAccepted_forward_origin` |
| `relayNoParent` | forward a block without its parent | 11 | 4 | `pendingReady_queueAccepted`, `queueAccepted_forward_origin`, `queueAccepted_of_parent` |
| `relayNoVotes` | no signed forwarding of votes | 13 | 4 | `queues_empty`, `apply_voteForward_obj`, `apply_voteForward_fresh` |
| `relayNoGossip` | no unsigned relay of blocks and finality votes | 25 | 1 | `relayIf_eq` |
| `relayNoVotesPoll` | votes are queued for forwarding but not sent | 1 | 1 | `pollBatch_snd` |
| `relayNoBlocksPoll` | blocks are queued for forwarding but not sent | 1 | 1 | `pollBatch_snd` |
| `relayBadAtts` | finality votes are not relayed | 2 | 1 | `processOne_eq` |
| `heldNoOrder` | release held finality votes before the tick step | 2 | 2 | `pollBatch_fst`, `pollBatch_snd` |
| `restartNoWait` | a restarted node is active at once | 20 | 9 | `not_joined_of_restartTime`, `joined_awake`, `vote_slot_ne_of_exec` |
| `restartDropLocks` | a restart loses the locks | 2 | 2 | `acRestart_state`, `acRestart_eq_stamp` |
| `restartDropRecord` | a restart loses the confirmed record | 2 | 2 | `acRestart_state`, `acRestart_eq_stamp` |
| `restartKeepPool` | a restart keeps the votes | 5 | 6 | `acRestart_state`, `step_pool_cap`, `admission_slots` |
| `restartKeepStamps` | a restart keeps the arrival times of blocks | 1 | 1 | `acRestart_eq_stamp` |
| `restartKeepSaved` | a restart keeps the saved confirmations | 3 | 3 | `acRestart_state`, `acRestart_eq_stamp`, `saved_step` |
