module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Reads
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyRows
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OfflineRows
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # ePBS Goldilocks continues after healing

A hand-over at or after the horizon is the healthy regime. Before the horizon, the run is sleepy
from an honest proposal whose slot closes before the heal point (`exists_start`), and the proofs of
the sleepy regime apply from that proposal on. -/

namespace Consensus.EpbsGoldilocks

open Model Blocks Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  {rho : Model.Run (epbsFamily ep) E}

/-- **Continued liveness of a run that hands over within its horizon** (the field `continuedLive` of
`ContinuedRun`): transactions get in from the heal point through the horizon. -/
theorem handover_txLive [ep.Stock] (ht : 3 * ep.fgSlots ≤ ep.timeout) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsLeaders ep) (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {out : epbsSchema.Id}
    (hout : epbsSchema.output cap = some out) {X : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) out
      (healFrom (epbsAdvert ep) rho cap X g) (delays rho ((epbsAdvert ep).params.latency cap X)) := by
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hΔ := E.ΔAC_pos
  have hcap' : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  obtain rfl : out = .confirmed := by
    rcases hcap' with rfl | rfl <;> exact (Option.some.inj hout).symm
  have hready : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho cap X g := by
    have hk := resetCoeff_fits ep X cap ht
    have hc : (20 : Time) ≤ ((epbsContract ep).params.heal cap X : Time) := by
      exact_mod_cast (by omega : 20 ≤ (epbsContract ep).params.heal cap X)
    have hm := mul_le_mul_of_nonneg_right hc hΔ.le
    have h1 : (1 : Time) ≤ E.ΔAC := hΔ
    change max g 0 + 19 * E.ΔAC + 1 ≤
      max g 0 + ((epbsContract ep).params.heal cap X : Time) * E.ΔAC
    linarith
  have hr0 : max g 0 ≤ readyFrom (epbsAdvert ep) rho g := by
    change max g 0 ≤ max g 0 + 19 * E.ΔAC + 1
    linarith
  have hprog : (system ep V).prog (progress ep V) (epbsContract ep) cap X
      (readyFrom (epbsAdvert ep) rho g) r.2.horizon r := by
    rcases hcap' with rfl | rfl <;> exact hled
  obtain ⟨i, B, s, -, hs, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start resetHealBudgetSupply ht hv hc h hT hcap hheal
      (PatternRecurrence.mono hled le_rfl (hheal.trans hT))
  refine txLive_of_start sleepyReadInputs sleepy svc
    ((sysOf_delivers_iff (F := epbsFamily ep) rho _ _).2 h.sync)
    ((le_max_right g 0).trans (hr0.trans hready)) ((le_max_left g 0).trans (hr0.trans hready))
    ?_ hready hcap' hprog
  rw [hs]
  change 4 * E.ΔAC * (B.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  change 4 * E.ΔAC * (B.slot : Int) ≤ _
  linarith

/-- **ePBS Goldilocks continues after healing.** -/
theorem epbs_continues : EpbsContinues := by
  intro ep hq ht V _ _ E rho hs
  have : ep.Stock := ⟨hq⟩
  by_cases hbad : rho.Forgery ∨ rho.HashCollision
  · exact .inr hbad
  have hc : ¬ rho.HashCollision := fun h => hbad (.inr h)
  refine or_failure_of_valid hs fun hv _ => ⟨?_, ?_⟩
  · intro cap out hcap hout X g T h hheal hled
    rcases le_total rho.horizon T with hT | hT
    · exact ((healthyCorrect ht V E rho hs).resolve_right hbad).healedSafe cap out hcap hout X g
        (h.healthy_past hT) hled
    · exact handover_readySafe resetHealBudgetSupply ht hv hc h hT hcap hout hheal hled
  · intro cap out hcap hout X g T h hheal hled
    rcases le_total rho.horizon T with hT | hT
    · exact ((healthyCorrect ht V E rho hs).resolve_right hbad).healthyLive cap out hout X g
        (h.healthy_past hT) hled
    · exact handover_txLive ht hv hc h hT hcap hout hheal hled

end Consensus.EpbsGoldilocks

end
