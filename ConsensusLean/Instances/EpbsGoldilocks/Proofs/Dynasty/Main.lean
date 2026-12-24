module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Dynasty.Headline
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.TableRule.Main
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Rotation

public section

/-! # ePBS Goldilocks with dynasties is correct

The certified theorem, and the older headline. Both hold for every policy that hands over and
settles (`Proofs/TableRule/Main`), and dynasties do. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- **`EpbsDynamicCorrect` holds.** -/
theorem epbsDynamicCorrect : EpbsDynamicCorrect :=
  epbs_with dynasty_handsOver (by decide) dynasty_settles

/-- **ePBS with dynasties is correct** (`EpbsDynastyCorrect`). -/
theorem epbsDynastyCorrect : EpbsDynastyCorrect := fun ep =>
  have h := epbs_split dynasty_handsOver (by decide) dynasty_settles (withDynasties ep) rfl
  ⟨fun ht => (h.1 ht).table, fun V _ _ hn E rho hv =>
    .of_groups hv (h.2 V hn E rho hv.toStructuralValid)
      (.inl ⟨⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
        ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩⟩)⟩

end Consensus.EpbsGoldilocks
end
