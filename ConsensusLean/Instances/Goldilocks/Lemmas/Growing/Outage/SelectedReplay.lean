module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StoreExecution

public section

/-! # Native replay provider for selected outage assembly

Only assembly reads concrete replay evidence. The outage premise package and its
consumers use the resulting frame, cache, source-entry and counted-crossing facts.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)
open Consensus.ProtocolBlocks

end Consensus.Goldilocks.Compose.Growing

end
