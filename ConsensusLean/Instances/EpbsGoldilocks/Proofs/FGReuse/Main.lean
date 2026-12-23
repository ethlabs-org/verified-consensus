module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.ProtocolBlocks.Proofs.FGSafety.Main

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n)

/-- The ePBS clock uses the shared FG chain engine, including its accountable-safety result. -/
theorem fg_safety : FG.FGSafetyAt (clock ep p hn).toParams.fg :=
  ProtocolBlocks.FG.fg_safety _

end Consensus.EpbsGoldilocks

end
