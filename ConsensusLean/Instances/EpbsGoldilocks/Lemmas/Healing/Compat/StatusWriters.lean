module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # The status carry with the fast first-successor cover from the writers

`statusCarryStep_of_drained_admissible` and `statusCarry_all_of_drained_admissible`
(StatusDrained.lean) with two inputs discharged: the fast sources' first-successor cover
`StatusFirstCountFast` from a writing read of each fast source (`statusFirstCountFast_of_writers`),
and the committee fault bound `CommitteeHonestHalf` from Healthy at slots from the GST's on
(`committeeHonestHalf_of_healthy_gst`). The caller fact for both is `g ≤ ts σ`. The named inputs
left are `StatusDomainInput` and `SlowFirstRead`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
