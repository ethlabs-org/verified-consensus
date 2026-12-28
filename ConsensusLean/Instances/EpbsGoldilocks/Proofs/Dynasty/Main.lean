module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.TableRule.Epbs
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation

public section

/-! # ePBS Goldilocks with dynasties is correct

The certified theorem. It holds for every policy that hands over and settles
(`Proofs/TableRule/Main`), and dynasties do. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- **`EpbsDynamicCorrect` holds.** -/
theorem epbsDynamicCorrect : EpbsDynamicCorrect :=
  epbs_with dynasty_handsOver (by decide) dynasty_settles

/-- **The two facts about blocks** hold with dynasties. -/
theorem epbsDynasty_blockFacts : EpbsBlockFacts dynasty := epbs_blockFacts dynasty_forward

end Consensus.EpbsGoldilocks
end
