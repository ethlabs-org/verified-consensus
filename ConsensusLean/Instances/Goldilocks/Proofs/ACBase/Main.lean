module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Unlock
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Resolution
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.LiveChain
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # Goldilocks milestone ACBase

`ACBase` (for every AC parameter set) and `LocalRunReachable` from `Lemmas/AC/`. -/

namespace Consensus.Goldilocks.AC

/-- **ACBase** at the AC parameters `sp`. -/
theorem acBaseAt (sp : ACParams) : ACBaseAt sp where
  slotArithmetic := slot_arithmetic sp
  lockExpiry := ProtocolBlocks.lock_expiry sp
  joinedFrom := ProtocolBlocks.joined_from sp
  joinedAwake := fun FGP H U tr h => joined_awake sp FGP H U tr h
  poolCap := fun FGP self U hU A Φ t₀ h =>
    pool_cap sp FGP self U hU (voteStart_initial _) A Φ t₀ h
  admissionSlots := admission_slots sp
  stampStable := stamp_stable sp
  blockAddsOnlyOwnVote := block_adds_only_own_vote sp
  stampParent := fun FGP self U hU A Φ t₀ h =>
    stamp_parent sp FGP self U hU (voteStart_initial _) A Φ t₀ h
  resolutionStable := resolution_stable sp
  supportInTree := support_in_tree sp
  supportersAntitone := supporters_antitone sp
  opponentsMonotone := opponents_monotone sp
  majorityChain := majority_chain sp
  optimisticChain := optimistic_chain sp
  mergedOpponents := merged_opponents sp
  liveLocksChain := live_locks_chain sp
  locksMoveBack := locks_move_back sp
  unlockIdempotent := unlock_idempotent sp
  unlockNoFallback := unlock_no_fallback sp
  candidatesChain := candidates_chain sp
  lockToTip := lock_to_tip sp
  interfaceRequirements := interface_requirements sp
  restartState := restart_state sp
  joinedKeepsVotes := joined_keeps_votes sp
  oneVotePerSlot := fun FGP H U tr h => one_vote_per_slot sp FGP H U tr h
  proposalPayloadValid := proposal_payload_valid sp

/-- **ACBase.** -/
theorem acBase : ACBase := acBaseAt

end Consensus.Goldilocks.AC

end
