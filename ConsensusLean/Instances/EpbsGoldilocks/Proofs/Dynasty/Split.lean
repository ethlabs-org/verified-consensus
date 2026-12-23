module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Dynasty.Headline
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.Assembly
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main

public section

/-! # ePBS with dynasties is correct -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule Goldilocks.DynastyRule

/-- ePBS with dynasties is correct, with the guarantees in the groups of a fixed validator set:
`epbsDynasty_split_of` on the regime proofs, which hold for every quorum rule
(`Correct.regimeProofs`). -/
theorem epbsDynasty_split (ep : EpbsParams) :
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    let N := epbsHost (withDynasties ep)
    (3 * ep.fgSlots ≤ ep.timeout →
      Split.Correct (epbsTxs (withDynasties ep)) L K dynasty (Goldilocks.DynastyRule.deadline K)
        N) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) (E : Env V)
      (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.StructuralValid →
      AlwaysRun rho (epbsTxs (withDynasties ep) (pubOf E))
        (SharedAccountable K dynasty (N (pubOf E) hn) rho) :=
  epbsDynasty_split_of (fun _ ht _ _ _ _ hn _ hv hc => Correct.regimeProofs ht hn hv hc)
    (fun _ _ _ _ _ rho hs _ h => epbs_always rho hs h) ep

/-- **ePBS with dynasties is correct** (`EpbsDynastyCorrect`). -/
theorem epbsDynastyCorrect : EpbsDynastyCorrect := fun ep =>
  have h := epbsDynasty_split ep
  ⟨fun ht => (h.1 ht).table, fun V _ _ hn E rho hv =>
    .of_groups hv (h.2 V hn E rho hv.toStructuralValid)
      (.inl ⟨⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
        ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩⟩)⟩

end Consensus.EpbsGoldilocks
end
