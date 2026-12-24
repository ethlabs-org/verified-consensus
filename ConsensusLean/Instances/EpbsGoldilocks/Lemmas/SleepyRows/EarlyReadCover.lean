module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadHeadCoverProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # A later read before the slot-1 update

The record of a later read is of a positive slot (`LaterRead.slot_pos`): a confirmation of slot 0
names the genesis block, which every finalized block covers. So a read before the slot-1 update
`t_2 + 2Δ` is in the window of the record's own slot, and every later read is in one of the two
windows (`LaterRead.window_or_sameSlot`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- A stored block of slot 0 is the genesis block. -/
private theorem genesis_of_slot_zero (y : V) (k : Nat) {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Reads.atCut r y k).node.fg.tree) (h0 : D.slot = 0) : D.root = ep.genesisRoot := by
  obtain ⟨hr, hBound, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  rcases AC.slot_lt_of_store_anc hBound ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hD)
    with heq | hlt
  · exact (congrArg Goldilocks.Block.root heq).symm
  · omega

/-- **The record of a later read is of a positive slot.** -/
theorem LaterRead.slot_pos {y : V} {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s) :
    0 < s := by
  have hv := h.run.clean.1
  have hj1 := honestCut_of_le hv h.lt_later h.cut
  by_contra! hs
  obtain rfl : s = 0 := by omega
  -- the record is the genesis node, below the finalized block at `i`
  suffices hg : (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ from
    h.not_floor h.le (h.le_record.trans (hg ▸ genesis_le_store hv h.earlier.honest
      (rawFrame_wellFormed r y i).2.2.1.1))
  obtain ⟨e, he, ℓ, hℓ, ⟨Q, hQ, -, hQs, hsel⟩ | ⟨hs, U, -, hsel⟩⟩ :=
    slottedConfirmation_iff.mp h.selected
  · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
    obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv y j₀ hj1.1 Q
      ((mem_talliesAt_iff hv).mpr ⟨q, e, he, tallyDelta_eq e ▸ hQ⟩)).2 hB
    have hD0 : D.slot ≤ 0 := h.selected.block_slot_le h.run h.service h.slot_le h.honest
      (honestBlocks_of_cut hv hj1 hD) hBr
    exact (Node.mk.injEq ..).mpr ⟨hBr.symm.trans (genesis_of_slot_zero y _ (D := D) hD
      (Nat.le_zero.mp hD0)), hst.resolve_right (by omega)⟩
  · simp only [Confirmation.optimisticSelect] at hsel
    split at hsel
    · rename_i hgate
      exact absurd hgate.2.1 (by omega)
    · contradiction

/-- **A later read is covered by its score view, or reads in the window of the record's own
slot.** -/
theorem LaterRead.window_or_sameSlot {y : V} {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s) :
    ReadWildcardCover r y k (confirmedReadAtCut r y i) ∨ SameSlotRead r y k j₀ s := by
  rcases lt_or_ge (r.2.cutTime k) (10 * r.1.ΔAC) with hE | hT
  swap
  · exact h.window_or_sameSlot_of_late hT
  have hv := h.run.clean.1
  have hs : 10 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    have := slotStart_le (E := r.1) h.slot_pos
    push_cast at this
    linarith
  have hclock : (Reads.atCut r y k).time ≤ r.2.cutTime k := by
    obtain ⟨-, -, ht, -, -⟩ := Family.key_time_queuedHeads r hv y h.later.1
    cases k <;> exact ht
  have hk := hE.trans_le hs
  exact .inr ⟨h.selected.own_slot hv ((cutTime_le hv h.lt_later h.later.1).trans_lt hk), hk.le,
    hclock.trans_lt hk⟩

end Consensus.EpbsGoldilocks

end
