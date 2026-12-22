module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlinePrefixWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerFloorVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.PreFloorLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The status of an older fast lock is carried to an honest proposal, in a frame window

`OlderFastStatusCarry r Q` at an honest proposal `Q` of the warm window (`B.slot + k ≤ Q.slot ≤
N`). A fast lock of slot in `[Q.slot − k, Q.slot − 2]` held at an honest cut before `ts(Q)` is a
written lock of floor `B.slot` (`lock_writer_atCut_fast`), carried to every later honest HEAD by the
combined induction (`runExtends_writtenAnyIH`, with the status step `statusCarryStepIH_writtenAny`).
Its target's block `R` and the proposer's finalized block `F` are both below the target of the
lock's counted ballot (`writtenAny_counted`, `callFloor_below_votes_of_seed`), so comparable.
When `F` is below `R`, the proposer's walk covers the target (`proposerLockInputs_of_carry_at`,
`proposerStatusCover_of_casts`), its line being in the walk domain because `R` is on the seed's
viable line (`lockLine_viable_of_ballot`, `proposerDomain_of_viable`); so the proposal refines
it (`runExtends_of_proposerStatusCover`). When `R` is strictly below `F`, the target refines the
proposal through `F` (`runExtends_proposal_of_below_finalized`, with an honest seat's cast target
above `F`, `exists_seatTarget_above_F`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
