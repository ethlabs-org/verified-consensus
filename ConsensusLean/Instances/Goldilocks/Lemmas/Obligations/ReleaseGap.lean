module
public import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ReleaseGap

public section

/-! # The release gap in the contract arithmetic: the shared lemmas under their short names -/

namespace Consensus.Goldilocks.Obligations

export ProtocolBlocks (releaseFinalSlots releaseFinalSlots_eq releaseFinalSlots_budget
  fgSlots_releaseGap_signGap_le releaseGap_signGap_δt two_le_releaseFinalSlots
  release_final_delivery)

end Consensus.Goldilocks.Obligations
