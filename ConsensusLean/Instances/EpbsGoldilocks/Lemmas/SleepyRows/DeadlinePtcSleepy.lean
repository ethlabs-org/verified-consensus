module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry

/-! # The deadline replay's PTC comparisons on the Sleepy path (R8, R9)

The eighth and ninth conjuncts of `DeadlineReplayCompare` for a Sleepy run served through its
horizon: a slot-`k` PTC ballot that the caster pooled before the freeze `ts(k) + 3Δ` counts in the
proposer's read at `ts(k+1)`, and every slot-`k` PTC ballot of the proposer's read counts in the
caster's cast input. This is the healthy `deadline_ptc_of_castState` (Transfer/DeadlineHeads.lean)
with the AC service from time `0` in place of the network service from the GST: the PTC relay
(`ptc_counts_of_service`, the `ACServiceBefore` form of `ptc_counts_of_send`) serves the ballot at
an entry before the deadline, and the entry's pool reaches the next cut (a restart entry's pool is
empty). The proposer restarts before its awake window (`ready_restart_le`); the caster has joined at
its cast, so it restarts by `ts(k)`. The cast need not be the duty tick: the live direction only
needs the cast event's AC entry (`head_cast_sends`), so no Sleepy `deadline_cast_is_tick` is needed.
-/

public section

namespace Consensus.EpbsGoldilocks

open Family Model AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- The PTC pool after any logged entry of an event is in the pool at the next cut: a restart's
entry leaves an empty pool. -/
private theorem entry_ptc_cut (hv : (epbsSystem ep V).Valid r) {y : V} {k p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : (eventLog r y k)[p]? = some e) :
    ∀ x ∈ e.acPost.ptc, x ∈ (Reads.atCut r y (k + 1)).node.ac.ptc := by
  intro x hx
  have hm := List.mem_of_getElem? he
  rcases event_cases r y k with ⟨-, h⟩ | hs | ⟨w, hev⟩
  · rw [h] at hm; cases hm
  · obtain ⟨t, ht⟩ := sends_iff.mp hs
    have h0 := (evtTime_bounds hv hs.lt_length).1
    rw [show evtTime r k = t by rcases ht with h | ⟨_, h⟩ <;> exact evtTime_of_getElem h] at h0
    exact (PtcFrame.event y h0 ht).ppost e hm x hx
  · unfold eventLog at hm
    simp only [hev, ite_true, CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart,
      List.map_cons, List.map_nil, List.mem_singleton] at hm
    subst hm
    cases hx

private theorem timeOk_atCut' (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) : TimeOk (evtTime r i) (Reads.atCut r y i) :=
  let hb := poolBound_iff.mp (poolBound_atCut hv y hi (poolInv hv y i))
  timeOk_iff.mpr ⟨hb.1, hb.2.1⟩

private theorem silent_ptc {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ PtcEntry a e := by
  intro hE
  obtain ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩ := ptcEntry_iff.mp hE
  · exact (silent_iff.mp h ℓ hℓ).1 _ hcall
  · rw [(silent_iff.mp h ℓ hℓ).2] at hem; cases hem

/-- **The PTC relay under the AC service** (`ptc_counts_of_send` with `ACServiceBefore` from time
`0`). A PTC ballot `a` sent or admitted by an honest node at event `i` counts for an honest node
`y` at an AC entry of its event `k` at or after the relay deadline, before the slot `a.slot + 2`,
when `y` restarts only up to the start of `a`'s slot. -/
theorem ptc_counts_of_service (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hsvc : ACService r g b) {x : V} {i : Nat} {a : PtcVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.ptc a))
    {y : V} {k q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))}
    (hy : r.2.point.HonestAt y (evtTime r k)) (he : (eventLog r y k)[q]? = some e)
    (hℓ : e.cut = .ac ℓ) (hdb : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ b)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k)
    (hk2 : evtTime r k < 4 * r.1.ΔAC * (a.slot + 2 : Nat))
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    (Reads.atCut r y k).node.ac.ptc.counts a := by
  have hkl : k < r.2.events.length := by
    by_contra! hn
    simp [eventLog, List.getElem?_eq_none hn] at he
  obtain ⟨-, -, k', p', e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.ptc a) hx hs y k q e ℓ hy he hℓ hdb hd
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (hlt.trans_le hd) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  have hslot_le : ∀ t, 0 ≤ t → t ≤ evtTime r k →
      (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
    intro t ht0 htk
    by_contra hcon
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
      ((a.slot : Int) + 2)).2 (by omega)
    have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 2) : Int) ≤ t := h1
    have h3 : ((a.slot + 2 : Nat) : Int) = (a.slot : Int) + 2 := by push_cast; ring
    rw [h3] at hk2
    linarith
  have hmem := List.mem_of_getElem? he'
  have hpost := entry_ptc_cut hv he'
  -- the ballot counts at the cut after `k'`
  have hcnt : (Reads.atCut r y (k' + 1)).node.ac.ptc.counts a := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | ⟨u, hu⟩ | ⟨-, -, hret⟩
    · have hE : PtcEntry a e' := ptcEntry_iff.mpr ⟨ℓ', hℓ', Or.inl hcall⟩
      obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry hmem fun hS => silent_ptc hS a hE)
      have ht : evtTime r k' = t := by
        rcases hev with hev | ⟨o, hev⟩ <;> exact evtTime_of_getElem hev
      have hb := timeOk_atCut' hv y hk'l
      rw [ht] at hb
      have ht0 : 0 ≤ t := (timeOk_iff.mp hb).1.trans (timeOk_iff.mp hb).2
      have hwin := hslot_le t ht0 (ht ▸ evtTime_mono hv hk'k hkl)
      exact (PtcFrame.event y ht0 hev).phit hb (ptcInv_iff.mp (ptcInv hv y k')).1 a hwin e' hmem hE
    · exact Or.inl (List.mem_map.mpr ⟨_, hpost _ hu, rfl⟩)
    · exact counts_mono hret fun z hz => hpost z (List.mem_filter.mp hz).1
  obtain ⟨j₀, hk'j₀, hj₀k⟩ : ∃ j₀, k' + 1 = j₀ ∧ j₀ ≤ k := ⟨k' + 1, rfl, hk'lt⟩
  subst hk'j₀
  -- a ballot of `a`'s slot pooled after `k'`, stamped at an event before
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y (k' + 1)).node.ac.ptc, x₀.1.slot = a.slot := by
    rcases hcnt with hm | ⟨a₁, hm₁, -, -, -, h₁, -⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm
      exact ⟨x₀, hx₀, rfl⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm₁
      exact ⟨x₀, hx₀, h₁⟩
  have hP₀ := ptcInv_iff.mp (ptcInv hv y (k' + 1))
  obtain ⟨hx₀n, hx₀l⟩ := ptcSlotOk_iff.mp hP₀.2.1 x₀ hx₀
  obtain ⟨e₁, hej, hse', hxe⟩ := hP₀.2.2 x₀ hx₀
  have hSx : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y (k' + 1))) hx₀n a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hx₀l)
  exact counts_mono hcnt (ptc_persist hv y hj₀k fun j h1 h2 =>
    hse'.no_restart hv (hSx.trans hxe) hrs (hej.trans_le h1) h2)

/-- **R8 and R9 of the Sleepy deadline replay.** At an honest deadline cast of the slot of a held
proposal `Q`, on any cast input `A` that keeps the cut's PTC pool and is kept into the next cut: a
slot-`k` PTC ballot of `A` stamped before the freeze counts in the proposer's read, and every
slot-`k` PTC ballot of the proposer's read counts in `A` (the eighth and ninth conjuncts of
`DeadlineReplayCompare`). -/
theorem deadlinePtc_sleepy {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hP : SleepyProposal r s₀ i Q) (hk : Q.slot = k + 1) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)} (hc : DeadlineCast r Q y j q h)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A)
    (hpre : (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
      t < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) → P.ptc.counts v) ∧
    (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) := by
  intro P
  have hv := hP.run.clean.1
  have hsvc := hP.service
  have hΔ := r.1.ΔAC_pos
  have R := hP.reader hk
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
  have hcast : ((k + 1 : Nat) : Time) = (k : Time) + 1 := by push_cast; ring
  have h2 : ((k + 2 : Nat) : Time) = (k : Time) + 2 := by push_cast; ring
  have hgst := R.gst_le
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    rw [← hk]; exact hP.proposed.1
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := evtTime_of_getElem hi
  obtain ⟨idx, en, ℓ, hen, hℓ⟩ := R.call
  -- the cast event and its AC entry
  obtain ⟨⟨-, hjl, ec, hec, ℓc, hℓc, -⟩, hjt, -, -⟩ := head_cast_sends hv hc.tally hc.emits
  obtain ⟨qc, hqc⟩ := List.mem_iff_getElem?.mp hec
  have hjt' : evtTime r j = 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC := by
    rw [hjt, hc.time, hk]; rfl
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hc.honest
  have hrsY : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ 4 * r.1.ΔAC * k := by
    intro l hl hR
    have := head_cast_restarts hv hc.tally hc.emits l hl hR
    rwa [hc.slot, hk, Nat.add_sub_cancel] at this
  have hpost := (castState_iff.mp hCS).2.2.2.2.2.2.2.2.1
  refine ⟨fun w t hw hwk htf => ?_, fun w t hw hwk => ?_⟩
  · -- the caster's frozen ballot reaches the proposer's read
    obtain ⟨e, hej, hse, het⟩ := pool_ptc_admitted hv (hpost hw)
    have hye := honestAt_of_le (evtTime_mono hv (show e ≤ j by omega) hjl) hyj
    rw [Family.freeze_succ] at htf
    have hd := (deadline_le (τ := max (evtTime r e) s₀.gst) (δ := r.1.ΔAC) R.restarts).trans
      (add_le_add_left (max_le (max_le (het ▸ htf.le) (hgst.trans (by linarith)))
        (show _ ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC by linarith)) _)
    have hd := hd.trans (show _ ≤ evtTime r i by rw [hit, hcast]; linarith)
    have hcnt := ptc_counts_of_service hv hsvc hye hse R.honest hen hℓ
      (hd.trans (evtTime_bounds hv R.lt_length).2) hd (by rw [hit, hwk, h2, hcast]; nlinarith)
      (hwk ▸ R.restarts)
    have hi0 : (0 : Time) ≤ 4 * r.1.ΔAC * (k + 1 : Nat) := by positivity
    exact counts_mono hcnt (ptc_sub_proposalRead _ i hi0)
  · -- the proposer's ballot reaches the caster's input
    obtain ⟨e, hei, hse, het⟩ := pool_ptc_admitted hv (proposalRead_sub_ptc hv hi _ hw)
    have hd := hc.due hv (max_le ((evtTime_mono hv (show e ≤ i by omega) R.lt_length).trans_eq
      (proposed_evtTime hP.proposed)) (hP.run.start.gst.trans (slotStart_le hP.after.le)))
    have hve := honestAt_of_le (evtTime_mono hv (show e ≤ i by omega) R.lt_length) R.honest
    have hcnt := ptc_counts_of_service hv hsvc hve hse hyj hqc hℓc
      (hd.trans (evtTime_bounds hv hjl).2) hd (by rw [hjt', hwk, h2, hcast]; nlinarith)
      (hwk ▸ hrsY)
    exact counts_mono hcnt fun z hz => hpre hz

end Consensus.EpbsGoldilocks

end
