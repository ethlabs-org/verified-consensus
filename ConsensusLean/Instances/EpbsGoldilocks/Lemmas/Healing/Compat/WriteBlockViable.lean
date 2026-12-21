module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteInputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

/-! # The current-slot block of an optimistic write is viable in the write's call frames

`WriteBlockViable` (part (b) of `WriteLineViable`): a current-slot honest block `C` above the
selected node `x`, held by the writer from the write's entry on, is a viable head of every later
erased call frame of the event, and `x` is rooted there. The drained line viability at the cut
after the event (`honestTargetsOnLine_of_drained`) holds in every reachable sub-store of that
cut's store (`viableHead_of_line`); the call stores are such sub-stores, and their finalized block
is below the cut's (`fgBeforeCall_F_anc`), hence below `x`'s block when the cut's is. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
