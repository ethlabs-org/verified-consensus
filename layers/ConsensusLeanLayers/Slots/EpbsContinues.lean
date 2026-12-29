module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Continuation
import ConsensusLeanLayers.Slots.Certified
import ConsensusLeanLayers.Slots.EpbsHealthyProof
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsSound
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Convicted
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Handover
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # ePBS continues after healing, from the layers

`epbsContinues` proves `EpbsContinues` word for word, as `TodayRunContinues` does for Goldilocks:
the proof of a healthy run, which needs everybody awake only until the renewal (`Service`), with
the quorums of a run that hands over (`quorate_handover`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus Model Blocks EpbsGoldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- **The quorums of a run that hands over.** The faulty are fewer than half at the end, fewer than a third are convicted, and as long as the run is healthy the honest are enough. -/
theorem quorate_handover (hc : Clean r) {gst T : Time} (h : Handover (epbsAdvert ep) r.2 gst T) (hT : T ≤ r.2.horizon) : Quorate r T := by
  have : ep.Stock := ⟨hc.quorum⟩
  have hΔ := r.1.ΔAC_pos
  have hrun := fgLocalRun r Fintype.card_pos hc.exec hc.digests
  have half : 2 * (r.2.faultyAt r.2.horizon).card < Fintype.card V := by
    refine World.few_faulty (p := r.2.point) (c := delays r.2 (epbsAdvert ep).params.catchUp) (W := delays r.2 (epbsAdvert ep).params.ahead)
      (mul_nonneg (Int.natCast_nonneg _) hΔ.le) Finset.subset_union_left Finset.subset_union_right (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (h.sleepy r.2.horizon hT le_rfl))
    exact_mod_cast Finset.card_union_le _ _
  have count : ∀ t, (honestAt r.2 t)ᶜ.ncard = (r.2.point.faultyAt t).card := fun t =>
    (congrArg (fun A => Set.ncard Aᶜ) (Set.ext fun _ => mem_honestAt r.2)).trans (honestKeys_compl_ncard r t)
  refine ⟨noneAlone_of hc ?_, Goldilocks.honestPass_stock (fun i => hrun.time_nonneg i) fun t _ ht => ?_, fun hy hz => ?_, Goldilocks.sameEntry_stock _ _ _⟩
  · rw [show (honest r)ᶜ = ↑(r.2.faultyAt r.2.horizon) from Set.ext fun v => not_not, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    omega
  · refine le_of_eq_of_le (congrArg (3 * ·) (count t)) ?_
    have h1 : ((r.2.faultyAt T).card : ℚ) < 1 / 3 * (Fintype.card V : ℚ) := h.healthy.1
    have h2 : 3 * ((r.2.faultyAt T).card : ℚ) < Fintype.card V := by linarith
    have h3 : 3 * (r.2.faultyAt T).card < Fintype.card V := by exact_mod_cast h2
    have h4 := Nat.mul_le_mul_left 3 (Finset.card_le_card (r.2.faultyAt_mono ht))
    change 3 * (r.2.faultyAt t).card ≤ Fintype.card V - 1
    omega
  · exact certsAgreeWith_of_convictedBelow h.convicted hy hz

/-- The certified timeout is long enough. -/
private theorem one_of_three {ep : EpbsParams} (h : 3 * ep.fgSlots ≤ ep.timeout) : ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout := by
  have := ep.two_le_fgSlots
  omega

/-- **ePBS continues after healing**, from the layers. -/
theorem epbsContinues : EpbsContinues := by
  intro ep hq ht L K V _ _ E rho hs
  by_cases hbad : rho.Forgery ∨ rho.HashCollision
  · exact .inr hbad
  have healthy := ((epbsCorrect.2 ep hq).2.2.2 ht V E rho hs).resolve_right hbad
  refine or_failure_of_valid hs fun hv hd => ?_
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun v => isEmptyElim v⟩, fun _ =>
      ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨fun u => isEmptyElim u, fun v => isEmptyElim v⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v => isEmptyElim v⟩⟩
  have hc : Clean (⟨E, rho⟩ : (epbsSystem ep V).Run) := ⟨⟨hv.toStructuralValid, hv.unforged, hd⟩, hq⟩
  have safe : ∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst T, Handover K rho gst T → healFrom K rho cap X gst ≤ T → LedOn L K rho cap X (readyFrom K rho gst) (healFrom K rho cap X gst) →
      (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap X gst) := fun cap out hcap hout X gst T h hheal hled => by
    rcases le_total rho.horizon T with hT | hT
    · exact healthy.1 cap out hcap hout X gst (h.healthy_past hT) hled
    obtain rfl : out = .confirmed := by cases cap <;> first | exact absurd rfl hcap | exact (Option.some.inj hout).symm
    exact healed_safe hc.toFaithful (quorate_handover hc h hT) (one_of_three ht) hcap (.of_handover rfl (by change 5 ≤ 6; omega) h hT) (fun _ => hheal) hled
  refine ⟨safe, fun N => ⟨fun cap out hcap hout X gst T h => safe cap out hcap hout X gst T h.1, fun cap out hcap hout X gst T h hheal hled => ?_⟩⟩
  rcases le_total rho.horizon T with hT | hT
  · exact (healthy.2 N).healthyLive cap out hout X gst ⟨h.1.healthy_past hT, h.2⟩ hled
  have key := healthy_live hc.toFaithful (quorate_handover hc h.1 hT) (one_of_three ht) hcap (.of_handover rfl (by change 5 ≤ 6; omega) h.1 hT) (fun _ => hheal) (PatternRecurrence.mono hled le_rfl (hheal.trans hT)) h.2 (ready_heal cap X gst)
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) E.ΔAC_pos.le))
  cases cap with
  | final => exact absurd rfl hcap
  | available => cases hout; exact key
  | stable => cases hout; exact key

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.EpbsRun.epbsContinues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.epbsContinues
end
