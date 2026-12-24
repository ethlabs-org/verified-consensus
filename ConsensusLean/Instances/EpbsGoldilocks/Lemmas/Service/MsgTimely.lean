module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

/-! # The first message call meets its own deadline, and the Healthy rows

`msgCall_before_deadline` bounds a recipient's message call by the deadline at the reading call.
`ServedBy` measures the processing call against the deadline at the processing call itself,
which is earlier when a restart falls between them. The first message call of `m` meets it: were
it at or after its own deadline, `msgCall_before_deadline` at that call would give an earlier
one. With the relay row (`acceptedBy_of_delivers`) this gives the message and block rows of
`NetService` for a Healthy run. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A timely message call before a reading call.** For a delivery with
`dl a = max a g + Δ − 1`, an honest send or admission of `m` at `τ`, and a call `j` of `y` at or
after `deadline r y j (max τ g) Δ`, `y` made a message call of `m` at an event `k < j` before the
deadline at `k`. -/
theorem msgCall_timely (hv : (epbsSystem ep V).Valid r) {dl : Time → Time}
    {cut g : Time} (hd : r.2.log.Delivers r.2.point dl cut)
    (hdl : ∀ a, 0 ≤ a → dl a = max a g + r.1.ΔAC - 1) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hsa : SendOrAdmitAt r x i m) {y : V} {j : Nat} {t : Time} (hj : r.2.SendsAt y j t)
    (hy : r.2.point.HonestAt y t)
    (hD : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ t)
    (hcut : deadline r y j (max (evtTime r i) g) r.1.ΔAC - 1 ≤ cut) :
    ∃ k < j, MsgCallAt r y k m ∧
      evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  classical
  obtain ⟨k₁, hk₁j, hcall₁, -⟩ := msgCall_before_deadline hv hd hdl hx hsa hj hy hD hcut
  have hex : ∃ k, MsgCallAt r y k m := ⟨k₁, hcall₁⟩
  let k₀ := Nat.find hex
  have hcall₀ : MsgCallAt r y k₀ m := Nat.find_spec hex
  have hk₀ : k₀ ≤ k₁ := Nat.find_min' hex hcall₁
  have hjt : evtTime r j = t := (sendsAt_time hj).1
  have hjl : j < r.2.events.length := (sendsAt_time hj).2
  refine ⟨k₀, by omega, hcall₀, ?_⟩
  by_contra hlate
  have hlate : deadline r y k₀ (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k₀ := not_lt.mp hlate
  obtain ⟨ℓ, ⟨-, e, he, -⟩, -⟩ := hcall₀
  obtain ⟨t₀, hev⟩ := reader_event_of_deadline hv (List.ne_nil_of_mem he) hlate
  have hs₀ : r.2.SendsAt y k₀ t₀ := hev
  have ht₀ : evtTime r k₀ = t₀ := (sendsAt_time hs₀).1
  have hle : t₀ ≤ t := by
    rw [← ht₀, ← hjt]; exact evtTime_mono hv (by omega) hjl
  obtain ⟨k', hk', hcall', -⟩ := msgCall_before_deadline hv hd hdl hx hsa hs₀
    (honestAt_of_le hle hy) (ht₀ ▸ hlate)
    ((sub_le_sub_right (Family.deadline_mono hv (by omega : k₀ ≤ j) _ _) 1).trans hcut)
  exact Nat.find_min hex hk' hcall'

/-- **Message row of `NetService` from Healthy.** -/
theorem netService_message_of_valid (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hh : HealthyFor r g) :
    ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, MsgCallAt r y k m ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  intro x i m hx hsa y j hy hc hd
  obtain ⟨t, hev⟩ := reader_event_of_deadline hv hc.2 hd
  have hjt := (sendsAt_time (t := t) hev).1
  obtain ⟨k, hkj, hcall⟩ := msgCall_timely hv (psync_of_healthy hh) (fun _ _ => rfl) hx hsa hev
    (hjt ▸ hy) (hjt ▸ hd) ((sub_le_self _ zero_le_one).trans (hd.trans (evtTime_bounds hv hc.1).2))
  exact ⟨k, hkj.le, hcall⟩

/-- **Block row of `NetService` from Healthy.** An own block is accepted at its call
(`ownBlockAt_accepted`). -/
theorem netService_block_of_valid (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time} (hh : HealthyFor r g) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  intro x i B hx hB y j hy hc hd hF
  have hdl (a : Time) (ha : g ≤ a) : max a g + r.1.ΔAC - 1 = a + r.1.ΔAC - 1 := by
    rw [max_eq_left ha]
  obtain ⟨k, p, e, hkp, he, hce, ht⟩ := acceptedBy_of_delivers hv hnc (psync_of_healthy hh)
    hdl hx (hB.elim id (ownBlockAt_accepted hv))
    (le_max_left _ _) (le_max_right _ _) hy (List.length_pos_iff.mpr hc.2) hd
    ((sub_le_self _ zero_le_one).trans (hd.trans (evtTime_bounds hv hc.1).2)) hF
  have hmem := List.mem_of_getElem? he
  refine ⟨k, ?_, ⟨lt_length_of_mem_eventLog hmem, e, hmem, hce⟩, ht⟩
  rcases hkp with h | ⟨-, h⟩ <;> omega

end Consensus.EpbsGoldilocks

end
