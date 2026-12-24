module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Reads
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.HandoverOccurs
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
      (healFrom (epbsAdvert ep) rho cap X g) (delays rho
      ((epbsAdvert ep).params.latency cap X)) := by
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
theorem epbs_continues : EpbsContinues := fun _ hq ht =>
  have : EpbsParams.Stock _ := ⟨hq⟩
  .of_healthy (healthyCorrect ht) (handover_readySafe resetHealBudgetSupply ht) (handover_txLive ht)

/-- **The hand-over regime of ePBS occurs** (`HandoverOccurs.of_causal`): a slot has one leader, the
committees have one size, and a node's releases never conflict. -/
theorem epbs_handover_occurs : EpbsHandoverOccurs := fun ep _ _ _ _ hn =>
  .of_causal ⟨rfl, rfl, rfl⟩ (by change (0 : ℚ) < 1 / 3; norm_num) (fun _ _ => rfl)
    (fun _ => .sized ep.headSeats) (fun _ _ => rfl)
    (fun rho hv hc x ⟨_, ho, _, ho', hs, hs', h⟩ =>
      have ⟨_, _, _, hi⟩ := rho.released_of_causal hc ho hs
      have ⟨_, _, _, hj⟩ := rho.released_of_causal hc ho' hs'
      releases_not_conflict rho hv hi hj h) hn

end Consensus.EpbsGoldilocks

end
