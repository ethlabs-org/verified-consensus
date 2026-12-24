module
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.JointRule.Handover
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main

public section

/-! # Goldilocks with the joint handover is correct -/

namespace Consensus.Goldilocks.JointRule
open TableRule

/-- **`GoldilocksJointCorrect` holds.** -/
theorem goldilocksJointCorrect : GoldilocksJointCorrect :=
  goldilocks_with joint_handsOver (by decide) joint_settles

end Consensus.Goldilocks.JointRule
end
