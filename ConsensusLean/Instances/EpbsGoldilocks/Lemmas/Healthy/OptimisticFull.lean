module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The optimistic FULL read: the payload side

G4(b) conjunct 3 reads `⟨b, FULL⟩` in the slot-`(s+1)` batch. Beyond the beacon read (conjunct 2),
a FULL node needs its payload ready at the reader: an envelope binding `b` held, and a sample of
its payload. `PromptRelease` has `b`'s honest builder release the binding envelope in the
proposal's first delay; the builder holds it after the release
(`event_holds_released_envelope`), so it was admitted by then (`envelope_admitted`) and its
payload was stamped; after the GST it reaches every honest reader within a delay
(`envelope_held_before_of_max`), and the reader holds its payload stamp within a further delay of
its wake (`sample_before_max`). Stock Goldilocks has no payload and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A prompt release is an honest admission of the binding envelope**: for `b` not rooted at
genesis (which carries no payload), `b`'s builder sends or admits an envelope binding `b` at an
event at most `ts(b.slot) + Δ`, honest then, and `b`'s payload is available from the release on:
the builder stamped it on receiving its own envelope. -/
theorem promptRelease_admitted (hv : (epbsSystem ep V).Valid r)
    {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hgb : b.root ≠ ep.genesisRoot) :
    ∃ (P : Envelope (Fintype.card V)) (i : Nat) (u : Time), P.Binds b id ∧
      SendOrAdmitAt r (r.2.key b.acPayload.bid.builder) i (.envelope P) ∧
      r.2.point.HonestAt (r.2.key b.acPayload.bid.builder) (evtTime r i) ∧
      evtTime r i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC ∧ availFromSamples r (payloadId b) u ∧
      u ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  obtain ⟨P, o, u, -, hu, hhon, hrel, hm, ha, hb⟩ := hPR
  obtain ⟨i, hi, ho⟩ := hrel
  have hti : evtTime r i = u := by
    rcases hi with h | ⟨x, h⟩ <;> exact evtTime_of h
  have hil : i < r.2.events.length := by
    rcases hi with h | ⟨x, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hheld := event_holds_released_envelope r hm ha hi ho (hb.2.2.1.trans_ne hgb)
  obtain ⟨τ, hτ⟩ := hheld
  obtain ⟨w, hw⟩ := envelope_stamped r.2 hv _ (Nat.succ_le_of_lt hil) _ hτ
  have hcut : r.2.cutTime (i + 1) = u := hti
  have hav : availFromSamples r (payloadId b) u :=
    ⟨_, i + 1, w, Nat.succ_le_of_lt hil, hcut ▸ hhon,
      ((payloadId_of_binds hb).trans (envelopePayload_eq P)) ▸ hw,
      hcut ▸ sample_time_le_cut r.2 hv _ (Nat.succ_le_of_lt hil) hw⟩
  obtain ⟨i', hi', hs⟩ := envelope_admitted hv _ ⟨τ, hτ⟩
  have hle : evtTime r i' ≤ evtTime r i := evtTime_le_evtTime hv (by omega) hil
  exact ⟨P, i', u, hb, hs, fun hf => hhon (r.2.point.faultyAt_mono (hti ▸ hle) hf),
    (hle.trans hti.le).trans hu, hav, hu⟩

/-- **A promptly released payload is ready at an honest reader** a delay after the later of its
wake and `ts(b.slot) + 2Δ`. Let the GST be at most `ts(b.slot) + Δ`, and `y` be honest at a call
`k` at or after `ts(b.slot) + 2Δ` within the service horizon `z`, not restarted after
`ts(b.slot) + Δ`, and honest and awake from `w ≥ 0` through `d := max w (ts(b.slot) + 2Δ) + Δ ≤
horizon`. Then at a cut of `y` in `[w, d)`, `y` holds an envelope binding `b` and a sample of its
payload: `b`'s payload is ready there. -/
theorem payload_ready_of_release (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hgb : b.root ≠ ep.genesisRoot) (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    (hk : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w
      (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, w ≤ r.2.cutTime j ∧
      r.2.cutTime j < max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r y j).node.ac.holds (Reads.atCut r y j).node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨P, i, u, hb, hs, hx, hiT, hav, hu⟩ := promptRelease_admitted hv hPR hgb
  have h2 : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC = 4 * r.1.ΔAC * b.slot + r.1.ΔAC + r.1.ΔAC := by
    ring
  rw [h2] at hH hHon hAwake ⊢
  exact payload_ready_of_admitted hv (relayed_of_valid hv).1 hnet hb hs hx hiT hav hu hg hy hc hz
    hrs (by linarith)
    hw hH hHon hAwake

/-- **A promptly released payload is ready at every read from a delay after the later of the
reader's wake and `ts(b.slot) + 2Δ`**: `payload_ready_of_release` and `readyPayload_persist`. -/
theorem payload_ready_at_read (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hgb : b.root ≠ ep.genesisRoot) (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    (hk : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w
      (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    {u : Time} (hu : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ u) :
    ReadyPayload b (localAt ep r y u).node.ac.holds (localAt ep r y u).node.ac.sampled id := by
  obtain ⟨j, hj, -, hjt, hR⟩ := payload_ready_of_release hv hnet hPR hgb hg hy hc hz hrs hk hw hH
    hHon hAwake
  exact readyPayload_persist hv (Nat.le_findGreatest hj (by
    change r.2.cutTime j ≤ u
    linarith)) (Nat.findGreatest_le _) hR

/-- **⟨b, FULL⟩ is in the domain of every sub-store of an honest read store** with `b`'s payload
ready: the store-level domain premise of `base_acCall` for a FULL candidate. Under the premises
of `viableHead_of_line`, for any AC state `A'` with `b`'s payload ready, `⟨b, FULL⟩` is in `A'`'s
domain over `st`'s erased frame. -/
theorem full_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hTL : HonestTargetsOnLineBefore r (resetHeight r g) b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X)
    (A' : State (Fintype.card V)) (hR : ReadyPayload b A'.holds A'.sampled id) :
    AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
      ⟨b.root, .full⟩ := by
  obtain ⟨hX, hFX, -, hXv⟩ := viableHead_of_line hv hD hk hTL hbk hh hslot L st hst hT hx
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hXt : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, ⟨hX, hFX⟩, rfl⟩
  exact ⟨eraseBlock b, ⟨hXt, anc_erase (frame_anc hFX), eraseBlock b, hXt, hXv, .refl⟩, rfl,
    Or.inr ⟨fun _ => hR, Or.inl hXv⟩⟩

/-- **A stored block is of a slot at most the slot of every event from the cut's last one on**
(`blockSlots_atCut`): its AC block entry is of its slot, at most its stamp's, and the stamp is at
most that event's time. -/
theorem store_slot_le (hv : (epbsSystem ep V).Valid r) (y : V) {k m : Nat}
    (hm : m < r.2.events.length) (hkm : k ≤ m + 1) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) :
    B.slot ≤ (Family.params (Reads.atCut r y k)).slot (evtTime r m) := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).1 B hB
  have hs := blockSlots_iff.mp (blockSlots_atCut r y k) _ hu
  have hu' := blocks_stamp_le hv y k _ hu m hkm hm
  change B.slot ≤ _ at hs
  refine hs.trans ?_
  by_cases h0 : 0 ≤ u
  · exact ProtocolBlocks.slot_mono _ h0 hu'
  · have h' : (Family.params (Reads.atCut r y k)).slot u = 0 := by
      change Nat.findGreatest
        (fun x => (Family.params (Reads.atCut r y k)).toParams.slotTime x ≤ u) u.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp h0))]; rfl
    rw [h']
    exact Nat.zero_le _

/-- **Payload readiness persists under payload growth**: the monotonicity of the state fact `R`
that the optimistic window base takes for a FULL candidate. -/
theorem readyPayload_grows {sp : Goldilocks.AC.ACParams} (b : Beacon sp.n) {A B : State sp.n}
    (hg : AC.GrowsPayload A B) (h : ReadyPayload b A.holds A.sampled id) :
    ReadyPayload b B.holds B.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, (AC.growsPayload_iff.mp hg).1 _ hu⟩, hb, ⟨w, (AC.growsPayload_iff.mp hg).2 _ hw⟩⟩

end Consensus.EpbsGoldilocks

end
