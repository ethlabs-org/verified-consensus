module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Dynamic
public import ConsensusLean.Instances.Goldilocks.Milestones.DynastyRule.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation
import ConsensusLean.Instances.Goldilocks.Proofs.TableRule.Main

public section

/-! # Goldilocks with dynasties is correct

The certified theorem, and the older headline. Both hold for every policy that hands over and
settles (`Proofs/TableRule/Main`), and dynasties do (`Lemmas/DynastyRule/Rotation`). -/

namespace Consensus.Goldilocks
open TableRule DynastyRule

/-- **`GoldilocksDynamicCorrect` holds.** -/
theorem goldilocksDynamicCorrect : GoldilocksDynamicCorrect :=
  goldilocks_with dynasty_handsOver (by decide) dynasty_settles

/-- **`GoldilocksDynastyCorrect` holds.** -/
theorem DynastyRule.goldilocksDynastyCorrect : GoldilocksDynastyCorrect := fun S A =>
  have h := goldilocks_split dynasty_handsOver (by decide) dynasty_settles (withDynasties S) rfl
    A.healthy
  ⟨h.1.table, fun V _ _ hn E rho hv => h.2 V hn E rho hv.toStructuralValid⟩

end Consensus.Goldilocks
end
