module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Readers of a recovered batch

A recovered batch start (`RecoveredBatchStart`) places the Healthy GST no later than the
catch-up window before the batch. An honest reader ready at any later represented read was
awake since that GST, so it is already ready at the batch start and is covered by the batch's
`AlignedStart` pin agreement. This is the reduction of D1 to the aligned pins. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

end Consensus.EpbsGoldilocks

end
