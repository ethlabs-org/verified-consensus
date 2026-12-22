module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.RegimeProofs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable

public section

/-! # The premises of the regime proofs, at the stock quorum rule -/

namespace Consensus.EpbsGoldilocks
open Model FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **At the stock rule, the healthy regime gives `HealthyFacts`.** -/
theorem healthyFacts_of_healthy [ep.Stock] {E : Env V} (hn : 1 ≤ (pubOf E).n)
    {rho : Model.Run (epbsFamily ep) E} (hv : rho.ExecutionValid) (hc : ¬ rho.HashCollision)
    {g : Time} (h : Healthy (epbsLeaders ep) (epbsAdvert ep) rho g) : HealthyFacts hn rho g := by
  have h' := (healthy_iff Correct.epbsLeaders_observes rho g).2 h
  rw [← Correct.epbsLeaders_progress] at h'
  exact healthyFacts_iff.2 ⟨h.1, h.2.1.2, h.2.2.1, h.2.2.2,
    healthy_quorumFacts (r := (⟨E, rho⟩ : (epbsSystem ep V).Run)) ⟨hv, hc⟩ h' hn⟩

end Consensus.EpbsGoldilocks
end
