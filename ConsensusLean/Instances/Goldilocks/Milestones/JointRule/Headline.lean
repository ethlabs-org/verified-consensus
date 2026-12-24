module
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Spec
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Goldilocks

@[expose] public section

/-! # Goldilocks with the joint handover is correct (statement) -/

namespace Consensus.Goldilocks.JointRule
open TableRule

/-- **Goldilocks with the joint handover is correct while its validator set changes**, in the form
certified for dynasties and with the same deadline. Not certified. -/
def GoldilocksJointCorrect : Prop := GoldilocksWith joint 3

end Consensus.Goldilocks.JointRule
end
