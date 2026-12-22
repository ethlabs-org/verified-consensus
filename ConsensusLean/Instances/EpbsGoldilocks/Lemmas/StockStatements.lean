module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeldHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts

public section

/-! # The milestone statements from those for any quorum rule

At the stock rule the trusted regimes give the premises of `Lemmas/RegimePremises`. So each
statement of `Lemmas/RegimeStatements` implies the milestone statement of its name. The trusted
`DrainedAt` gives `DrainedFrom` at the trusted `resetHeight`. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

theorem healthyFor_of_healthy [ep.Stock] (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    HealthyFor r g :=
  ⟨h.1, healthy_quorumFacts hc h, h.2.1.2, h.2.2.1, h.2.2.2⟩

theorem runHealthy_of_healthy [ep.Stock] (hc : CleanRun r)
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    RunHealthy r g :=
  ⟨hc, healthyFor_of_healthy hc h⟩

theorem runSleepy_of_sleepy [ep.Stock] (hc : CleanRun r)
    (h : (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r) :
    RunSleepy r :=
  ⟨hc, faultyShort_iff.2 (sleepy_faultyFail hc h), h⟩

/-- The trusted `DrainedAt` gives the premise of the proofs at the trusted height. -/
theorem drainedFrom_of_drainedAt [ep.Stock] (hc : CleanRun r) {a z : Time} {u : Nat}
    (h : DrainedAt ep r g a u z) : DrainedFrom r g (resetHeight r g) a u z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨p, b⟩ := resetPremisesAt_of_upTo hc.1 h3.2.1.1 h6 h4
  exact ⟨h1, h2, healthyFor_of_healthy hc h3, p, h5, h6, b⟩

theorem AnyRule.ResetHealBudgetSupply.stock [ep.Stock] (N : AnyRule.ResetHealBudgetSupply ep V) :
    EpbsGoldilocks.ResetHealBudgetSupply ep V := by
  intro r g cap X hcap hT hh S K heal hp hz
  have hcut : resetCut r g ≤ r.2.horizon := (resetCut_le_heal hT X cap).trans hz
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := N r g cap X hcap hT (runHealthy_of_healthy hh.1 hh.2.2) _
    (resetBound_resetHeight hh.1.1 hh.2.2.2.1.1 hcut) hp hz
  refine ⟨a, isReset_iff.2 h1, h2, h3, fun u z hu hs hzz => ?_, h5⟩
  obtain ⟨d1, d2, -, d4, d5, d6, -⟩ := h4 u z hu hs hzz
  exact ⟨d1, d2, hh.2.2, resetPremisesUpTo_iff.2 d4, d5, d6⟩

theorem AnyRule.HealthyReadPoint.stock [ep.Stock] (N : AnyRule.HealthyReadPoint ep V) :
    EpbsGoldilocks.HealthyReadPoint ep V where
  healed r g a i B z hc _ hB hd := N.healed r g _ a i B z hc hB (drainedFrom_of_drainedAt hc hd)
  proposal r g a i B z hc _ hB hr hd :=
    N.proposal r g _ a i B z hc hB hr (drainedFrom_of_drainedAt hc hd)
  finalized r g X hT hh := by
    intro S K hp s hs hpost duties T hT' hTz
    obtain ⟨i, B, -, -, hB, hBs, -, -, hne, hrd, -, hfin⟩ :=
      anchorWindow_iff.1 (N.finalized r g X hT (runHealthy_of_healthy hh.1 hh.2.2) hp) s hs hpost
        (hT'.trans hTz) duties
    exact ⟨i, B, hB.1, hBs, hne, hrd, hfin T hT' hTz⟩

theorem AnyRule.OutageReadPoint.stock [ep.Stock] (N : AnyRule.OutageReadPoint ep V) :
    EpbsGoldilocks.OutageReadPoint ep V where
  protection r _ T b₀ b₁ hv hx _ ho :=
    N.protection r T b₀ b₁ ⟨hv, hx⟩ (faultyShort_iff.2 (outage_faultyFail ⟨hv, hx⟩ ho)) ho

theorem AnyRule.RegimeService.stock [ep.Stock] (N : AnyRule.RegimeService ep V) :
    EpbsGoldilocks.RegimeService ep V where
  healthy r g hv hx _ hh := N.healthy r g hv hx (healthyFor_of_healthy ⟨hv, hx⟩ hh)
  sleepy r hv hx _ := N.sleepy r hv hx
  outage r T b₀ b₁ hv hx _ := N.outage r T b₀ b₁ hv hx
  admission r gst s hv hx hh := N.admission r gst s hv hx (healthyFor_of_healthy ⟨hv, hx⟩ hh)

theorem AnyRule.SleepyLayer1.stock [ep.Stock] (N : AnyRule.SleepyLayer1 ep V) :
    EpbsGoldilocks.SleepyLayer1 ep V where
  frames r h := N.frames r (runSleepy_of_sleepy h.1 h.2.2)
  EventSafety r h := N.EventSafety r (runSleepy_of_sleepy h.1 h.2.2)
  OutputProvenance := N.OutputProvenance
  Extension r h := N.Extension r (runSleepy_of_sleepy h.1 h.2.2)
  SourceProvenance := N.SourceProvenance
  ProposalCoverage r h := N.ProposalCoverage r (runSleepy_of_sleepy h.1 h.2.2)

end Consensus.EpbsGoldilocks

end
