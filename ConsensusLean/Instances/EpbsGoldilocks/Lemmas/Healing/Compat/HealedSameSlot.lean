module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Confirmations of one slot are comparable after the reset

`SameSlotConfirmationsComparable` (HealedSources) under `DrainedFrom`, for confirmation events
after `g + 6Δ`. Each confirmation event is a recorded tally of its slot `m` at the event, so a
`SlotRead`: a regular tally read at `ts(m+1) + 2Δ`, or an optimistic tally read in
`[ts(m), ts(m) + 2Δ)`. Two of them are comparable by `SlotRead.comparable`, with the relays of the
network service and the committee bound at the horizon. Every comparison is of nodes, at the refined
level; none goes through a payload status split. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A confirmation event is a recorded read of its slot**: a tally of slot `m` at the event,
confirming the output (`tallyRead_timing` gives its time). -/
theorem ConfirmedEventAt.read (hv : (epbsSystem ep V).Valid r) {v : V} {i p m : Nat}
    {x : Node} (h : ConfirmedEventAt r v i p x m) :
    i < r.2.events.length ∧ ∃ q ∈ Reads.talliesAt r v i, q.slot = m ∧
      Compat.Confirms (Family.params (Reads.atCut r v i)) q x :=
  let ⟨e, he, ℓ, hc, h⟩ := confirmedEventAt_iff.mp h
  SlottedConfirmation.read hv (slottedConfirmation_iff.mpr
    ⟨e, he, ℓ, hc, h.imp id fun ⟨hm, h⟩ => ⟨hm.symm, h⟩⟩)

/-- The output of a regular read confirmation, as `RegularRead`. -/
theorem regularRead_of_confirms {v : V} {i : Nat} (hi : i < r.2.events.length)
    (hon : r.2.point.HonestAt v (evtTime r i)) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v i) (hk : q.kind = .regular) {m : Nat} (hqm : q.slot = m)
    {x : Node} (hc : Compat.Confirms (Family.params (Reads.atCut r v i)) q x) :
    RegularRead r v i q m x :=
  SlotRead.regular ⟨hi, hon, hq, hqm, hc⟩ hk

/-- **Two honest reads of one slot `m ≥ ts⁻¹(g)` by `z` confirm comparable nodes.** Each read is a
recorded tally of slot `m` at an event by `z` of a node honest at it; a regular one is at
`ts(m+1) + 2Δ ≤ z`, after the relay deadline `ts(m) + 3Δ`, and an optimistic one at or after
`ts(m)`, before the horizon. -/
theorem sameSlotReads_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z) {m : Nat} (hg : g ≤ 4 * r.1.ΔAC * m)
    {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hi₁ : i₁ < r.2.events.length) (hon₁ : r.2.point.HonestAt v₁ (evtTime r i₁))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hqm₁ : q₁.slot = m)
    (hc₁ : Compat.Confirms (Family.params (Reads.atCut r v₁ i₁)) q₁ x₁)
    (hz₁ : evtTime r i₁ ≤ z)
    (hi₂ : i₂ < r.2.events.length) (hon₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hqm₂ : q₂.slot = m)
    (hc₂ : Compat.Confirms (Family.params (Reads.atCut r v₂ i₂)) q₂ x₂)
    (hz₂ : evtTime r i₂ ≤ z) :
    NodesComparable r x₁ x₂ := by
  have hnet : NetService r g z := hD.reset.net
  have r₁ : SlotRead r v₁ i₁ q₁ m x₁ := ⟨hi₁, hon₁, hq₁, hqm₁, hc₁⟩
  have r₂ : SlotRead r v₂ i₂ q₂ m x₂ := ⟨hi₂, hon₂, hq₂, hqm₂, hc₂⟩
  have relay {v w i j q Q x y} (h : SlotRead r v i q m x) (h' : SlotRead r w j Q m y)
      (hz : evtTime r j ≤ z) (hk : Q.kind = .regular) :
      ∀ a ∈ q.heads.support, HoldsOrEquivocates Q.heads a := by
    have ht := ((tallyRead_timing hv h'.lt h'.tally).1 hk).1
    rw [h'.slot] at ht
    exact h.relayed (regularRelayed_of_netService hv hnet) (optimisticRelayed_of_netService hv hnet)
      h' hg (by linarith [r.1.ΔAC_pos]) hk
  refine r₁.comparable hv hnc r₂ (relay r₁ r₂ hz₂) (relay r₂ r₁ hz₁) fun h _ =>
    ⟨_, (evtTime_bounds hv hi₁).2, (evtTime_bounds hv hi₂).2, ?_⟩
  have ht := ((tallyRead_timing hv hi₁ hq₁).2 h).1
  rw [hqm₁] at ht
  exact committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hD.healthy hg) m le_rfl
    (ht.trans (evtTime_bounds hv hi₁).2)

/-- A confirmation event after `g + 6Δ` is of a slot `m` with `g ≤ ts(m)`. -/
theorem ConfirmedEventAt.gst_le (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hb : g + 6 * r.1.ΔAC ≤ b) {v : V} {i p m : Nat} {x : Node}
    (h : ConfirmedEventAt r v i p x m) (hbi : b < evtTime r i) : g ≤ 4 * r.1.ΔAC * m := by
  obtain ⟨hi, q, hq, hqm, hc⟩ := h.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · linarith [(T.1 hk).1]
  · linarith [(T.2 hk).2, r.1.ΔAC_pos]

/-- **Confirmations of one slot after `g + 6Δ` are comparable under `DrainedFrom`**, for any
premise `P` (it is not used): `sameSlotReads_comparable` on their recorded reads. -/
theorem sameSlotConfirmationsComparable_of_drained (hv : (epbsSystem ep V).Valid r)
    [Nonempty V] (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z) (hb : g + 6 * r.1.ΔAC ≤ b) (P : Node → Nat → Prop) :
    SameSlotConfirmationsComparable r b z P := by
  refine sameSlotConfirmationsComparable_iff.mpr
    fun v₁ i₁ p₁ x₁ v₂ i₂ p₂ x₂ m h₁ h₂ hb₁ hz₁ hon₁ _ _ hz₂ hon₂ _ => ?_
  obtain ⟨hi₁, q₁, hq₁, hqm₁, hc₁⟩ := h₁.read hv
  obtain ⟨hi₂, q₂, hq₂, hqm₂, hc₂⟩ := h₂.read hv
  exact sameSlotReads_comparable hv hnc hD (h₁.gst_le hv hb hb₁) hi₁ hon₁ hq₁ hqm₁ hc₁ hz₁
    hi₂ hon₂ hq₂ hqm₂ hc₂ hz₂

end Consensus.EpbsGoldilocks

end
