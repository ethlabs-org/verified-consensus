module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Reads
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Model.HandoverOccurs
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters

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
`ContinuedRun`), if good slots recur: transactions get in from the heal point through the
horizon. -/
theorem handover_txLive [ep.Stock] (ht : HealTimeout ep) (hv : rho.ExecutionValid)
    (hc : ¬ rho.HashCollision) {g T : Time}
    (h : Handover (epbsAdvert ep) rho g T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {X N : ℕ+}
    (hheal : healFrom (epbsAdvert ep) rho cap X g ≤ T)
    (hled : LedOn (epbsLeaders ep) (epbsAdvert ep) rho cap X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) (hgood : GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho g) rho.horizon) :
    (reads rho).TxLive (delays rho (epbsAdvert ep).params.catchUp) .confirmed
      (healFrom (epbsAdvert ep) rho cap X g) (delays rho (4 * N + 12)) := by
  have hΔ := E.ΔAC_pos
  have hr := readyFrom_le_healFrom (rho := rho) cap g X
  have hr0 : 0 ≤ readyFrom (epbsAdvert ep) rho g := by
    change 0 ≤ max g 0 + delays rho (epbsAdvert ep).params.catchUp + 1
    linarith [le_max_right g 0,
      show 0 ≤ delays rho (epbsAdvert ep).params.catchUp from
        mul_nonneg (Int.natCast_nonneg _) hΔ.le]
  obtain ⟨i, B, s, -, hs, -, -, -, hsh, sleepy, svc⟩ :=
    exists_start resetHealBudgetSupply ht hv hc h hT hcap hheal
      (PatternRecurrence.mono hled le_rfl (hheal.trans hT))
  refine txLive_of_goodSlots hv sleepy svc ?_ (hr0.trans hr) (by rwa [max_eq_left hr0]) hgood
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hΔ.le))
  rw [hs]
  change 4 * E.ΔAC * (B.slot : Int) + 6 * E.ΔAC + 2 ≤ _ at hsh
  linarith

/-- **ePBS Goldilocks continues after healing.** -/
theorem epbs_continues : EpbsContinues := by
  intro ep hq h3 L K V _ _ E rho hs
  have : EpbsParams.Stock _ := ⟨hq⟩
  by_cases hbad : rho.Forgery ∨ rho.HashCollision
  · exact .inr hbad
  have ht := HealTimeout.of_three h3
  have healthy := (healthyCorrect (by omega) ht.six V E rho hs).resolve_right hbad
  refine or_failure_of_valid hs fun hv hc => ?_
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst T,
      Handover K rho gst T → healFrom K rho cap X gst ≤ T →
      LedOn L K rho cap X (readyFrom K rho gst) (healFrom K rho cap X gst) →
        (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap X gst) := by
    intro cap out hcap hout X g T hh hheal hled
    rcases le_total rho.horizon T with hT | hT
    · exact healthy.1 cap out hcap hout X g (hh.healthy_past hT) hled
    · exact handover_readySafe resetHealBudgetSupply ht hv hc hh hT hcap hout hheal hled
  refine ⟨safe, fun N => ⟨fun cap out hcap hout X g T hh => safe cap out hcap hout X g T hh.1,
    fun cap out hcap hout X g T hh hheal hled => ?_⟩⟩
  rcases le_total rho.horizon T with hT | hT
  · exact (healthy.2 N).healthyLive cap out hout X g ⟨hh.1.healthy_past hT, hh.2⟩ hled
  · have live := handover_txLive ht hv hc hh.1 hT hcap hheal hled hh.2
    have hcap' : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
    rcases hcap' with rfl | rfl <;> obtain rfl := Option.some.inj hout <;> exact live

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
