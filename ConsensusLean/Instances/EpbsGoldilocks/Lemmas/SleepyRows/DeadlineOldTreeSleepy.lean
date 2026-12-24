module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Sleepy service gives the guarded inclusion and rules out any pre-freeze
stamp for extra old blocks. The proposal's parent rules out a current-slot descendant. -/
theorem deadlineOldTree_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem) :
    SleepyDeadlineFamily ep V DeadlineOldTree := by
  refine sleepyDeadlineFamily_iff.mpr fun {r st i B} hP =>
    ⟨fun {y j q h k p} hc ⟨hk, hp, hpk⟩ => ?_⟩
  have hBq := deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem hP) hc
  have ⟨hq, hh, hs, ht, hy, _⟩ := hc
  have clean := hP.run.clean
  have hv := clean.1
  have hB := hP.proposed
  have hBP := hP.honest
  have hti := proposed_evtTime hB
  have hil := (List.getElem?_eq_some_iff.mp hB.1).1
  have hvi : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := hP.ready.2.2.1
  obtain ⟨⟨-, hjl, -⟩, hjt, -⟩ := head_cast_sends hv hq hh
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hcoh := honestBlocks_coherent clean
  have hPH := deadline_proposer_frame_honest hv hBP hk hp hpk
  have hQH := cast_frame_honest hv hq hh hy
  refine ⟨deadline_sub_cast_of_relay clean hBP hk hp hpk hq hh hs hy hBq
      fun X l hl hacc c hcl => ?_, ?_,
    fun _ => deadline_frames_root_inj clean hBP hk hp hpk hq hh hy⟩
  · have hli := evtTime_mono hv hl.le hil
    exact relayed_mem hv hP.service (honestAt_of_le hli hvi) hacc hjy hcl (hc.due hv
      (max_le (hli.trans_eq hti) (hP.run.start.gst.trans (slotStart_le hP.after.le))))
  intro X hX hXs hXp hFX
  have hpX : Goldilocks.Anc (HonestBlocks r) p.frame.F X := by
    by_cases hF : q.frame.F ∈ p.frame.tree
    · have hFP := deadline_proposer_frame_ok hk hBP hp hpk
      exact (Goldilocks.Anc.mono hPH (hFP.rooted.2 _ hF)).trans
        (Goldilocks.Anc.mono hQH ((deadline_cast_frame_ok hv hq hh).rooted.2 X hX))
    · exact Goldilocks.Anc.mono hQH (hFX hF)
  -- `X` is not in the proposer's store, which would have it in the proposer's frame
  have hpf := deadline_proposer_frame_eq hB hk hp hpk
  set v := r.2.key B.proposer
  set fg := (Reads.atCut r v i).node.fg
  have hci : HonestCut r v i := proposer_honestCut hv hBP
  have hstore : fg.tree ⊆ HonestBlocks r := fun Z hZ =>
    (store_honest_erased hv hci hZ).2 ▸ (store_honest_erased hv hci hZ).1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hpF : p.frame.F = fg.F := by
    rw [hpf]
    exact (store_honest_erased hv hci (Goldilocks.Store.cache_invariants _ _ _ fg hr).1).2
  have hxnot (hXt : X ∈ fg.tree) : False := hXp <| by
    rw [hpf]
    exact ⟨X, ⟨hXt, ProtocolBlocks.anc_of_anc_universe hr hcoh hstore (hpF ▸ hpX) hXt⟩,
      (store_honest_erased hv hci hXt).2⟩
  constructor
  · -- a pre-freeze stamp is of a block that service brings to the proposer
    intro A _ hA
    unfold State.targetStamp
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
    refine le_of_not_gt fun hstamp => ?_
    obtain ⟨e, he, hroot, hlt⟩ := AC.stamp_lt_iff.mp hstamp
    refine (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)).not_gt hlt
    suffices late : ∀ e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks, e.1.root = X.root →
        Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (k + 1) ≤ e.2 from
      (hA e he).elim (late e · hroot) (late (eraseBlock e.1, e.2) · hroot)
    intro f hf hroot'
    by_contra! hlate
    rcases block_entry_inserted r hv y (j + 1) f hf with h0 | ⟨a, ha, htime, D, hD, hacc⟩
    · obtain rfl := List.mem_singleton.mp h0
      have hGt : (Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload ∈ fg.tree :=
        Family.fg_blocks_mono hv v (Nat.zero_le i) (ite_eq_left_of_eq_true _ _ (eq_true rfl))
      exact hxnot (hcoh.1 (hQH hX) (hstore hGt) hroot'.symm ▸ hGt)
    · have hDt := store_honest_erased hv (v := y) ⟨hjl, hjy⟩
        (held_atCut_mono y (show a + 1 ≤ j + 1 by omega) (Family.accept_tree hv hacc))
      have hDX : D = X := hcoh.1 (hDt.2 ▸ hDt.1) (hQH hX) (by rw [← hroot', ← hD]; rfl)
      subst hDX
      obtain ⟨u, e', hue, -, -, hfg⟩ := proposal_call_logged hB (by omega)
      rw [hk] at hfg hti
      have hfg' : fgBeforeCall r v i u = fg := hfg.trans (proposalRead_fg_eq_atCut r v i k)
      change _ = 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) at hti
      rw [htime, Family.freeze_succ] at hlate
      change evtTime r a < 4 * r.1.ΔAC * k + 3 * r.1.ΔAC at hlate
      push_cast at hti
      have hdl : deadline r v i (max (evtTime r a) st.gst) r.1.ΔAC ≤ evtTime r i := by
        have hgst := hP.run.gst_le_deadline (show st.slot ≤ k by have := hP.after; omega)
        have h0 := evtTime_nonneg hv a
        have hΔ := r.1.ΔAC_pos
        have := (Family.deadline_le (τ := max (evtTime r a) st.gst) (δ := r.1.ΔAC) fun w hw hR =>
          ready_restart_le hv hP.ready hR (evtTime_mono hv hw hil)).trans (add_le_add_left
            (max_le (max_le hlate.le (hgst.trans (by linarith)))
              (max_le (h0.trans hlate.le) (by linarith))) _)
        linarith
      exact hxnot (hfg' ▸ relayed_mem hv hP.service
        (honestAt_of_le (evtTime_mono hv (by omega) hjl) hjy) hacc hvi
        (List.getElem?_eq_some_iff.mp hue).1 hdl (hfg'.symm ▸ hpF ▸ hpX))
  · -- a slot-`k + 1` block above `X` is the proposal, whose parent the proposer held
    intro C hC hCs hXC
    have hCB := slot_succ_tree_unique r hv hk hB hq hh (ht ▸ hBP.2) C hC hCs
    obtain ⟨C₀, -, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hC
    rw [eraseBlock_idem] at hCB
    subst hCB
    rcases (Goldilocks.Anc.mono hQH hXC).cases_tail with hXB | ⟨Y, hXY, hYB⟩
    · rw [← hXB, hk] at hXs; omega
    obtain ⟨S, hS, hpar, -⟩ := proposal_parent_in_store hBP hk hp hpk
    obtain rfl := hcoh.1 hYB.1 (hstore hS) (Option.some.inj (hYB.2.2.symm.trans hpar))
    rcases (ProtocolBlocks.anc_of_anc_universe hr hcoh hstore hXY hS).cases_head with
      rfl | ⟨Z, hXZ, -⟩
    exacts [hxnot hS, hxnot hXZ.1]

end Consensus.EpbsGoldilocks

end
