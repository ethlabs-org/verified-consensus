module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

public section

/-! # FG viability without a post-reset justification

An opening above the snapshot height needs to dominate crossed high entries, not
to justify the reset height. A crossing may be either a justification or a timeout.
-/

namespace Consensus.EpbsGoldilocks

open Goldilocks
open Goldilocks.Store

variable {P : Params} {ACP : Type} {genesis : ACP} {st : Store P ACP}

end Consensus.EpbsGoldilocks

end
