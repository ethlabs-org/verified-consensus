module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadExtension
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip

/-! # The two windows of a later read
 Let a ready reader read at a cut `k`, after a read at `i` whose record it selected as a
confirmation of slot `s` (`LaterRead`). If `k` is after the slot-1 update, it is in the update
window of some slot `m` (`readWindow_of_readyCut`).
* If `s ≤ m`, every honest ballot of slot `m + 1` is above the record
  (`SleepyFrom.confirmed_le_vote`), so the score view covers the earlier read
  (`UpdateWindow.cover`).
* If `s > m`, the record is an optimistic selection of its own slot: a regular one happens at the
  update of slot `s`, after every event of the reader before `k`. The read is before the cutoff of
  slot `s + 1` (`SameSlotRead`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **A later read after the slot-1 update is covered by its score view, or reads in the window of
the record's own slot.** -/
theorem LaterRead.window_or_sameSlot_of_late {r : (epbsSystem ep V).Run} {s₀ : Start} {y : V}
    {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s) (hT : 10 * r.1.ΔAC ≤ r.2.cutTime k) :
    ReadWildcardCover r y k (confirmedReadAtCut r y i) ∨ SameSlotRead r y k j₀ s := by
  have ⟨hv, hnc⟩ := h.run.clean
  obtain ⟨m, g, hg, hgk, hRead, hum, hmu, hjoin, ht1, ht2, hbef⟩ :=
    readWindow_of_readyCut hv h.later hT
  rcases le_or_gt s m with hsm | hsm
  · refine .inl (UpdateWindow.cover ⟨hg, hRead, hum, hmu, hjoin, hgk, h.later.1, le_rfl, ht1, ht2⟩
      h.run h.service (h.slot_le.trans (by omega)) ?_ h.rooted fun a j ha has => ?_)
    · exact (finalized_pending_runExtends hv hnc hgk.le h.cut).trans
        (runExtends_of_honestCut hv h.cut ((rawFrame_wellFormed r y k).2.2.2 _ h.rooted))
    · exact h.le_record.trans
        (h.run.confirmed_le_vote h.service h.honest h.slot_le h.selected ha (by omega))
  have hs := slotStart_le (E := r.1) (Nat.succ_le_of_lt hsm)
  unfold updateTime at hmu ht2 hbef
  push_cast at hs
  refine .inr ⟨h.selected.own_slot hv ?_, by linarith, by linarith⟩
  obtain ⟨e, he, -⟩ := slottedConfirmation_iff.mp h.selected
  obtain ⟨ev, hev, hn⟩ := eventLog_node he
  have := hbef j₀ h.lt_later ev hev hn
  rw [← evtTime_of_getElem hev] at this
  linarith

end Consensus.EpbsGoldilocks

end
