module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.JointRule.Headline
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.JointRule.Handover

public section

/-! # ePBS Goldilocks with the joint handover is correct -/

namespace Consensus.EpbsGoldilocks
open Goldilocks.JointRule

/-- **`EpbsJointCorrect` holds.** -/
theorem epbsJointCorrect : EpbsJointCorrect :=
  epbs_with joint_handsOver (by decide) joint_settles

end Consensus.EpbsGoldilocks
end
