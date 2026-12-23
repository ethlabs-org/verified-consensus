module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OutageService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Admission
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The network service premise from the run model

`RegimeService` from its four fields, each proved from the run model: Healthy service
(`regimeService_healthy`), pre-stop Sleepy service (`regimeService_sleepy`), outage service
(`regimeService_outage`) and HEAD admission (`admissionService`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The network service premise holds of every valid run.** -/
theorem regimeService_of_valid : AnyRule.RegimeService ep V :=
  ⟨regimeService_healthy, regimeService_sleepy, regimeService_outage, admissionService⟩

/-- Full participation gives each honest receiver a call at GST + Δ, strictly before
the first event at or after GST + 2Δ. The floor at that call is no later than the
cutoff floor, so Healthy block service applies using the cutoff ancestry. -/
theorem healthyService_of_regime (service : AnyRule.RegimeService ep V)
    (r : (epbsSystem ep V).Run) (g z : Time) (healthy : RunHealthy r g) (hz : z ≤ r.2.horizon) :
    NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
      ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
        evtTime r i ≤ max g 0 := by
  obtain ⟨⟨hv, hnc⟩, hh⟩ := healthy
  have net := service.healthy r g hv hnc hh
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x i m hx hm y j hy hc hj hd
    exact net.message x i m hx hm y j hy hc (hj.trans hz) hd
  · intro x i B hx hB y j hy hc hj hd hF
    exact net.block x i B hx hB y j hy hc (hj.trans hz) hd hF
  · intro x i a hx ha y j hy hc hj hd
    exact net.signedRow x i a hx ha y j hy hc (hj.trans hz) hd
  · intro x i B hx hB hi y j hy hj hF
    let t := max g 0 + r.1.ΔAC
    have hΔ := r.1.ΔAC_pos
    have hgt : max g 0 ≤ t := le_add_of_nonneg_right hΔ.le
    have htt : t < max g 0 + 2 * r.1.ΔAC := by dsimp [t]; linarith
    have he := List.getElem?_eq_getElem hj.1
    have hjz : evtTime r j ≤ r.2.horizon := by
      rw [evtTime_of_getElem he]
      exact (hv.in_horizon _ (List.mem_of_getElem? he)).2
    have htz := htt.le.trans (hj.2.1.trans hjz)
    have hyt := honestAt_of_le htt.le hy
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total y t ((le_max_right g 0).trans hgt) htz hyt (hh.awake y t hgt htz hyt))
    have hpt : evtTime r p = t := evtTime_of_getElem hp
    have hpj := lt_of_evtTime_lt hv (List.getElem?_eq_some_iff.mp hp).1
      (hpt ▸ htt.trans_le hj.2.1)
    have hjcut : r.2.point.HonestAt y (r.2.cutTime j) := by
      apply honestAt_of_le _ hy
      cases j with
      | zero => simp [Model.Run.cutTime]; linarith [le_max_right g (0 : Time)]
      | succ j => exact (hj.2.2 j (Nat.lt_succ_self j)).le
    have hFp := ((Family.F_anc_le hv y hpj.le).mono
      (store_subset_honestBlocks hv hj.1.le hjcut)).trans hF
    have hmax : max (evtTime r i) g = max g 0 := by
      apply le_antisymm (max_le hi.le (le_max_left g 0))
      exact max_le (le_max_right _ _) ((evtTime_nonneg hv i).trans (le_max_left _ _))
    have hdp : deadline r y p (max (evtTime r i) g) r.1.ΔAC = evtTime r p := by
      rw [hmax, deadline_eq_of_healthy hv hh y p le_rfl, hpt]
    obtain ⟨k, hk, ha, -⟩ := net.block x i B hx (.inl hB) y p (hpt.symm ▸ hyt)
      (Family.tick_isCall hv hp) (hpt.symm ▸ htz) hdp.le hFp
    exact ⟨k, hk.trans_lt hpj, ha⟩
  · intro y i _ hR _
    obtain ⟨t, ht⟩ := Family.restart_event hv hR
    rw [evtTime_of_getElem ht]
    exact restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? ht)

/-- Healthy service, catch-up at two delays and the restart bound all follow from the regime. -/
theorem drainedFrom_of_window [ep.Stock] {r : (epbsSystem ep V).Run} {g a z : Time} {u : Nat}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (h : DrainWindow ep r g a u z) : DrainedFrom r g (resetHeight r g) a u z := by
  obtain ⟨ht, hg, hh, hr, ha, he, hd, hz⟩ := h
  obtain ⟨net, catchUp, restarts⟩ := healthyService_of_regime regimeService_of_valid r g z
    (runHealthy_of_healthy ⟨hv, hnc⟩ hh) hz
  exact drainedFrom_of_drainedAt ⟨hv, hnc⟩
    ⟨ht, hg, hh, ⟨net, hr, ha, he, catchUp, restarts⟩, hd, hz⟩

end Consensus.EpbsGoldilocks

end
