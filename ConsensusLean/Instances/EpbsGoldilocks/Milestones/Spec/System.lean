module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Milestones.SysOf

@[expose] public section

/-! # The ePBS family as a system -/

namespace Consensus.EpbsGoldilocks

noncomputable abbrev epbsSystem (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :=
  Model.sysOf epbsSchema (epbsFamily ep) V

end Consensus.EpbsGoldilocks

end
