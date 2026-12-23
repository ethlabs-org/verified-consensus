module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

/-! # The optimistic FULL read: the payload side

G4(b) optimistic FULL reads `⟨b, FULL⟩` in the slot-`(s+1)` batch. Beyond the beacon read,
a FULL node needs its payload ready at the reader: an envelope binding `b` held, and a sample of
its payload. `PromptEnvelope` supplies an honest holder by the first deadline. Its admission
and sample stamp suffice, regardless of who released it. After GST it reaches an honest reader
(`envelope_held_before_of_max`), and the reader holds its payload stamp within a further delay of
its wake (`sample_before_max`). Stock Goldilocks has no payload and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The releasing builder is one possible honest holder for a non-genesis block. -/
theorem promptEnvelope_of_release {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hgb : b.root ≠ ep.genesisRoot) : PromptEnvelope ep r b := by
  obtain ⟨P, o, u, -, hu, hhon, hrel, hm, ha, hb⟩ := hPR
  obtain ⟨i, hi, ho⟩ := hrel
  have hti : evtTime r i = u := by
    rcases hi with h | ⟨x, h⟩ <;> exact evtTime_of_getElem h
  have hil : i < r.2.events.length := by
    rcases hi with h | ⟨x, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hheld := event_holds_released_envelope r hm ha hi ho (hb.2.2.1.trans_ne hgb)
  have hcut : r.2.cutTime (i + 1) = u := hti
  exact ⟨_, i + 1, P, hil, hcut.trans_le hu, hcut ▸ hhon, hheld, hb⟩

/-- Trace the holder's envelope and sample back to an honest admission by the deadline. -/
theorem promptEnvelope_admitted (hv : (epbsSystem ep V).Valid r)
    {b : Beacon (Fintype.card V)} (hPR : PromptEnvelope ep r b) :
    ∃ (v : V) (P : Envelope (Fintype.card V)) (i : Nat) (u : Time), P.Binds b id ∧
      SendOrAdmitAt r v i (.envelope P) ∧ r.2.point.HonestAt v (evtTime r i) ∧
      evtTime r i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC ∧ availFromSamples r (payloadId b) u ∧
      u ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  obtain ⟨v, m, P, hm, hu, hhon, ⟨τ, hτ⟩, hb⟩ := hPR
  obtain ⟨w, hw⟩ := envelope_stamped r.2 hv v hm _ hτ
  have hav : availFromSamples r (payloadId b) (r.2.cutTime m) :=
    ⟨v, m, w, hm, hhon,
      ((payloadId_of_binds hb).trans (envelopePayload_eq P)) ▸ hw,
      sample_time_le_cut r.2 hv v hm hw⟩
  obtain ⟨i, hi, hs⟩ := envelope_admitted hv v ⟨τ, hτ⟩
  have hle : evtTime r i ≤ r.2.cutTime m := by
    cases m with
    | zero => omega
    | succ j => exact evtTime_mono hv (Nat.le_of_lt_succ hi) hm
  exact ⟨v, P, i, _, hb, hs, fun hf => hhon (r.2.point.faultyAt_mono hle hf),
    hle.trans hu, hav, hu⟩

/-- **A promptly held payload is ready at an honest reader** a delay after the later of its
wake and `ts(b.slot) + 2Δ`. Let the GST be at most `ts(b.slot) + Δ`, and `y` be honest at a call
`k` at or after `ts(b.slot) + 2Δ` within the service horizon `z`, not restarted after
`ts(b.slot) + Δ`, and honest and awake from `w ≥ 0` through `d := max w (ts(b.slot) + 2Δ) + Δ ≤
horizon`. Then at a cut of `y` in `[w, d)`, `y` holds an envelope binding `b` and a sample of its
payload: `b`'s payload is ready there. -/
theorem payload_ready_of_envelope (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptEnvelope ep r b)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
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
  obtain ⟨_, P, i, u, hb, hs, hx, hiT, hav, hu⟩ := promptEnvelope_admitted hv hPR
  have h2 : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC = 4 * r.1.ΔAC * b.slot + r.1.ΔAC + r.1.ΔAC := by
    ring
  rw [h2] at hH hHon hAwake ⊢
  exact payload_ready_of_admitted hv (relayed_of_valid hv).1 hnet hb hs hx hiT hav hu hg hy hc hz
    hrs (by linarith)
    hw hH hHon hAwake

/-- **A promptly held payload is ready at every read from a delay after the later of the
reader's wake and `ts(b.slot) + 2Δ`**: `payload_ready_of_envelope` and `readyPayload_persist`. -/
theorem payload_ready_at_read (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptEnvelope ep r b)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    (hk : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w
      (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    {u : Time} (hu : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ u) :
    ReadyPayload b (localAt ep r y u).node.ac.holds (localAt ep r y u).node.ac.sampled id := by
  obtain ⟨j, hj, -, hjt, hR⟩ := payload_ready_of_envelope hv hnet hPR hg hy hc hz hrs hk hw hH
    hHon hAwake
  exact readyPayload_persist hv (Nat.le_findGreatest hj (by
    change r.2.cutTime j ≤ u
    linarith)) (Nat.findGreatest_le _) hR

/-- **⟨b, FULL⟩ is in the domain of every sub-store of an honest read store** with `b`'s payload
ready: the store-level domain premise of `base_acCall` for a FULL candidate. Under the premises
of `viableHead_of_line`, for any AC state `A'` with `b`'s payload ready, `⟨b, FULL⟩` is in `A'`'s
domain over `st`'s erased frame. -/
theorem full_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat}
    {z : Time}
    (hD : DrainedFrom r g rh a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hvk : HonestCut r v k) (hTL : HonestTargetsOnLineBefore r (resetCut r g) rh b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : rh + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X)
    (A' : State (Fintype.card V)) (hR : ReadyPayload b A'.holds A'.sampled id) :
    AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
      ⟨b.root, .full⟩ := by
  obtain ⟨hX, hFX, -, hXv⟩ := viableHead_of_line hv hD hvk hTL hbk hh hslot L st hst hT hx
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
