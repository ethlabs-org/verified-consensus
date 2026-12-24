module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticReads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The reader's clock at a read after its slot-`m` update

At the read cut `endCut u` the reader's clock is between its update tick `t_m + 6Δ` and `u`:
it ticks then, and every later event of it before the cut is in `[t_m + 6Δ, u]`. Every block of its
frame was stamped at one of its events, so the block's slot is at most the clock's slot
(`frame_block_slot_le_clock`), and a resolved split with a child in the frame is older
(`resolved_split_slot_lt`). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A node's clock at a cut after one of its events is within the bounds of its event times from
that event on**: a tick or restart sets the clock to its time, and so does a delivery's receive duty
(`Family.atCut_time_of_sends`). -/
private theorem clock_between (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat} {lo hi : Time}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k)
    (hev : ∀ i, j ≤ i → i < k → ∀ e, r.2.events[i]? = some e → e.node = y →
      lo ≤ e.time ∧ e.time ≤ hi) :
    lo ≤ (Reads.atCut r y k).time ∧ (Reads.atCut r y k).time ≤ hi := by
  induction k, Nat.succ_le_of_lt hjk using Nat.le_induction with
  | base =>
    have hb := hev j le_rfl hjk e he hn
    change lo ≤ (Reads.atCut r y (j + 1)).time ∧ (Reads.atCut r y (j + 1)).time ≤ hi
    cases e with
    | tick w t =>
      obtain rfl : w = y := hn
      exact time_succ (hev j le_rfl hjk) (Or.inr ⟨_, he⟩)
    | deliver w o t =>
      obtain rfl : w = y := hn
      rw [Family.atCut_time_of_sends hv (Or.inr ⟨o, he⟩)]
      exact hb
    | restart w t =>
      obtain rfl : w = y := hn
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he, Run.step]
      simp only [Function.update_self]
      exact hb
  | succ i hi ih =>
    exact time_succ (hev i (by omega) (by omega))
      (Or.inl (ih (by omega) fun i' h1 h2 => hev i' h1 (by omega)))

/-- **A node's clock at a later cut is at least the time of each of its earlier events.** -/
theorem clock_ge_of_event (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k) :
    e.time ≤ (Reads.atCut r y k).time := by
  refine (clock_between hv he hn hjk (hi := r.2.horizon) fun i hi _ e' he' _ => ?_).1
  have := evtTime_mono hv hi (List.getElem?_eq_some_iff.mp he').1
  rw [evtTime_of_getElem he, evtTime_of_getElem he'] at this
  exact ⟨this, ((show r.2.ExecutionValid from hv).in_horizon _ (List.mem_of_getElem? he')).2⟩

/-- **The reader's clock at any cut after its slot-`m` update tick** is in `[t_m + 6Δ, u]` when
each of its events between the tick and the cut is at most `u`. -/
theorem readClock_at (hv : (epbsSystem ep V).Valid r) {y : V} {g m k : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hgk : g < k)
    (hdu : updateTime r m ≤ u)
    (hev : ∀ j, g < j → j < k → ∀ e, r.2.events[j]? = some e → e.node = y → e.time ≤ u) :
    updateTime r m ≤ (Reads.atCut r y k).time ∧ (Reads.atCut r y k).time ≤ u := by
  refine clock_between hv hk rfl hgk fun i hi hik e he hn => ⟨?_, ?_⟩
  · rw [← time_of_tick hk, ← evtTime_of_getElem he]
    exact evtTime_mono hv hi (List.getElem?_eq_some_iff.mp he).1
  · rcases hi.eq_or_lt with rfl | hgi
    · rw [hk] at he; cases he; exact hdu
    · exact hev i hgi hik e he hn

/-- **The reader's clock at a read after its slot-`m` update is in `[t_m + 6Δ, u]`**, hence in
the read window `[t_m + 6Δ, t_m + 10Δ)`. -/
theorem readClock (hv : (epbsSystem ep V).Valid r) {y : V} {g m : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) :
    updateTime r m ≤ (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time ∧
      (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time <
        updateTime r m + 4 * r.1.ΔAC := by
  have hgK := event_lt_endCut (List.getElem?_eq_some_iff.mp hk).1 (time_of_tick hk ▸ hdu)
  exact (readClock_at hv hk hgK hdu fun j _ hj e he _ =>
    evtTime_of_getElem he ▸ evtTime_le_of_lt_endCut' hv hj).imp_right (·.trans_lt hud)

/-- A block of the read frame has slot at most the reader's clock slot. -/
theorem frame_block_slot_le_clock (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    D.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (Family.frame_header_retained r y k D hD)
  have hBS := blockSlots_iff.mp (blockSlots_atCut r y k) e he
  obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hk
  change 0 ≤ (Reads.atCut r y k).time at h0
  have hstamp : 0 ≤ e.2 ∧ e.2 ≤ (Reads.atCut r y k).time := by
    rcases block_entry_inserted r hv y k e he with he0 | ⟨j, hj, hjt, D', -, hacc⟩
    · change e ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at he0
      rw [List.mem_singleton.mp he0]
      exact ⟨le_rfl, h0⟩
    · obtain ⟨-, e', he', -⟩ := hacc
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he'
      obtain ⟨ev, hev, hn⟩ := eventLog_node hp
      have hle := clock_ge_of_event hv hev hn hj
      rw [← evtTime_of_getElem hev] at hle
      rw [hjt]
      exact ⟨evtTime_nonneg hv j, hle⟩
  exact hBS.trans (ProtocolBlocks.slot_mono _ hstamp.1 hstamp.2)

/-- A resolved node of the read frame with an outgoing frame edge is older than the read
clock's slot. -/
theorem resolved_split_slot_lt (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {C : Beacon (Fintype.card V)}
    (hC : C ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) {st : Status}
    (hst : st ≠ .pending) {w : Node}
    (hcw : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) ⟨C.root, st⟩ w)
    (hne : (⟨C.root, st⟩ : Node) ≠ w) :
    C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
  rcases Relation.ReflTransGen.cases_head hcw with h | ⟨u, hu, -⟩
  · exact absurd h hne
  obtain ⟨B, hB, hBr, ⟨hp, -, -⟩ | ⟨-, D, hD, -, hbind⟩⟩ := hu
  · exact absurd hp hst
  obtain rfl : B = C := hR hB hC hBr
  exact lt_of_lt_of_le hbind.2.1 (frame_block_slot_le_clock hv hk hD)

end Consensus.EpbsGoldilocks

end
