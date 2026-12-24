module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Spec

@[expose] public section

/-! # ePBS Goldilocks with the joint handover is correct (statement) -/

namespace Consensus.EpbsGoldilocks
open Goldilocks.JointRule

/-- **ePBS Goldilocks with the joint handover is correct while its validator set changes**, in the
form certified for dynasties and with the same deadline. Not certified. -/
def EpbsJointCorrect : Prop := EpbsWith joint 3

end Consensus.EpbsGoldilocks
end
