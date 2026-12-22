module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Assembly
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main

public section

/-! # ePBS with dynasties is correct -/

namespace Consensus.EpbsGoldilocks

/-- **ePBS with dynasties is correct** (`EpbsDynastyCorrect`): `epbsDynastyCorrect_of` on the
regime proofs, which hold for every quorum rule (`Correct.regimeProofs`). -/
theorem epbsDynastyCorrect : EpbsDynastyCorrect :=
  epbsDynastyCorrect_of fun _ ht _ _ _ _ hn _ hv hc => Correct.regimeProofs ht hn hv hc

end Consensus.EpbsGoldilocks
end
