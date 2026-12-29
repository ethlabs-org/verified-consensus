module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.FinalMonotone
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Always.Main

public section

namespace Consensus.EpbsGoldilocks.Correct

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Accountable safety of the finalized ledger on the unrestricted system: `epbs_finalAccountable`,
read through the system's views, which tag every object with its environment. -/
theorem finalAccountable_unrestricted [ep.Stock] : ∀ g,
    (epbsSystem ep V).schema.output .final = some g →
    (epbsSystem ep V).Holds (fun _ => True)
      (fun r => (epbsSystem ep V).AccountablySafe r (epbsContract ep).params.α g 0) := by
  classical
  intro g hg r hv _
  refine (epbs_finalAccountable r.2 (Run.ExecutionValid.toStructuralValid hv) g hg).imp_left
    fun h u v i j hi hj hu hw => (h u v i j hi hj hu hw).imp_right fun hc =>
      hc.trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_))
  have view (w : V) (m : Nat) : {o | (⟨r.1, o⟩ : (epbsSystem ep V).Obs) ∈
      (epbsSystem ep V).view r w m} = r.2.ViewIdx w m :=
    Set.ext fun _ => ⟨by rintro ⟨_, h, he⟩; cases he; exact h, fun h => ⟨_, h, rfl⟩⟩
  unfold Consensus.convicted at hx ⊢
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change r.2.Slashable ({o | (⟨r.1, o⟩ : (epbsSystem ep V).Obs) ∈ (epbsSystem ep V).view r u i} ∪
    {o | (⟨r.1, o⟩ : (epbsSystem ep V).Obs) ∈ (epbsSystem ep V).view r v j}) x
  rw [view, view]
  exact (Finset.mem_filter.mp hx).2

theorem finalAccountable [ep.Stock] : FinalAccountable ep V :=
  fun g hg r hv ha => finalAccountable_unrestricted g hg r hv ha

end Consensus.EpbsGoldilocks.Correct

end
