module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # The earlier read is a target of the output walk at the later cut

The earlier read `x` is above the start, compatible with every node confirmed from it on and in the
walk domain (`LaterRead.domain`). If it is resolved, its block is older than the read clock's slot
(`LaterRead.older`): either `x` is strictly below the record, so it has a child in the read frame
(`resolved_split_slot_lt`), or it is the resolved record, whose block is older than the selection's
slot (`Confirmation.Candidate`), at most the clock's slot. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- A resolved record's honest block is older than its selection's slot. -/
private theorem record_resolved_slot_lt (hclean : CleanRun r) {y : V} {j₀ q s : Nat}
    {c : Node} (hy : HonestCut r y (j₀ + 1)) (hS : SlottedConfirmation r y j₀ q s c)
    (hres : c.status ≠ .pending) {C : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r)
    (hCr : C.root = c.root) : C.slot < s := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  have hjl : j₀ < r.2.events.length := hS.event_lt_length
  obtain ⟨e, he, ℓ, hc, h⟩ := slottedConfirmation_iff.mp hS
  -- the candidate's block, an erasure of an honest block
  obtain ⟨B, hBerase, hBr, hBs⟩ : ∃ B : Beacon (Fintype.card V), (∃ B₀ ∈ HonestBlocks r,
      B = eraseBlock B₀) ∧ B.root = c.root ∧ B.slot < s := by
    rcases h with ⟨q', hq', -, hqs, hsel⟩ | ⟨hs, U, -, hsel⟩
    · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
      have hqT : q' ∈ Reads.talliesAt r y j₀ :=
        (mem_talliesAt_iff hv).mpr ⟨q, e, he, by rw [tallyDelta_eq]; exact hq'⟩
      obtain ⟨B₀, hB₀, rfl⟩ := (tally_frame_retained r.2 hv y j₀ hjl q' hqT).2 hB
      exact ⟨_, ⟨B₀, store_subset_honestBlocks hv hy.1 hy.2 hB₀, rfl⟩, hBr,
        hqs ▸ hst.resolve_left hres⟩
    · unfold Confirmation.optimisticSelect at hsel
      dsimp only at hsel
      split at hsel
      · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
        rw [acCall_frame_eq_replay he hc] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        exact ⟨_, ⟨B₀, store_subset_honestBlocks hv hy.1 hy.2
          ((fgBeforeCall_tree_bounds y j₀ q).2 hB₀.1), rfl⟩, hBr, hs ▸ hst.resolve_left hres⟩
      · cases hsel
  obtain ⟨B₀, hB₀, rfl⟩ := hBerase
  obtain rfl : B₀ = C := hinj hB₀ hC (hBr.trans hCr.symm)
  exact hBs

namespace LaterRead

variable {y : V} {i k j₀ q s : Nat}

/-- **The block of a resolved earlier read is older than the clock's slot at the later cut.** -/
theorem older (h : LaterRead r s₀ y i k j₀ q s) (hst : (confirmedReadAtCut r y i).status ≠ .pending)
    {C : Beacon (Fintype.card V)}
    (hC : C ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hCr : C.root = (confirmedReadAtCut r y i).root) :
    C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  have hclean := h.run.clean
  have hv := hclean.1
  by_cases hxc : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed
  · -- the resolved record: its block is older than the selection's slot
    have hCs := record_resolved_slot_lt hclean (honestCut_of_le hv h.lt_later h.cut) h.selected
      (hxc ▸ hst) (honestBlocks_of_cut hv h.cut hC.1) (hCr.trans (congrArg Node.root hxc))
    -- the selection's slot is at most the read clock's slot
    obtain ⟨e, he, -⟩ := slottedConfirmation_iff.mp h.selected
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    have hle := evtTime_of_getElem hev ▸ clock_ge_of_event hv hev hn h.lt_later
    obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y h.later.1
    have hsk : (s : Int) ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time :=
      (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0 _).mp
        ((slottedConfirmation_time hv h.selected).1.trans hle)
    omega
  -- strictly below the record: the record's path leaves the read through a child
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hcS : ∃ Y ∈ (Reads.atCut r y k).node.fg.tree,
      Y.root = (Reads.atCut r y i).node.ac.latestConfirmed.root := by
    obtain ⟨hfx, hf | hr⟩ := confirmedReadAtCut_record_or_floor r y i
    · refine (h.not_floor h.le ?_).elim
      rw [hf]
      exact ⟨_, honestBlocks_of_cut hv h.earlier.honest (rawFrame_wellFormed r y i).2.2.1.1, .refl⟩
    · obtain ⟨Y, hY, hYr⟩ := root_of_extends ⟨_, (rawFrame_wellFormed r y i).2.2.1, rfl⟩
        (hfx.trans hr)
      exact ⟨Y, Family.fg_blocks_mono hv y h.le hY.1, hYr⟩
  have hx : (⟨C.root, (confirmedReadAtCut r y i).status⟩ : Node) = confirmedReadAtCut r y i := by
    rw [hCr]
  refine resolved_split_slot_lt hv h.later.1 hC hst (hx.symm ▸ ?_) (hx.symm ▸ hxc)
  exact extends_of_eraseFrame (runExtends_to_frame_of_held hclean hreach
    (fun _ hB => honestBlocks_of_cut hv h.cut hB) h.rooted hcS h.le_record)

/-- **The earlier read is a target of the output walk at the later cut.** -/
theorem walkTarget (h : LaterRead r s₀ y i k j₀ q s) :
    WalkTarget r s₀ y k (confirmedReadAtCut r y i) :=
  ⟨h.run, h.cut, h.earlier.clock_past h.run.clean.1 h.le h.later, h.earlier.above,
    fun _ => h.compatible, h.domain, fun hst _ hC hCr => h.older hst hC hCr⟩

end LaterRead

end Consensus.EpbsGoldilocks

end
