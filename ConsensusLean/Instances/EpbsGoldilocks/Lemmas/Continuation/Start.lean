module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.CutRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Continuation.Opening
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The start of a run that was healthy up to a time

Let a run be healthy from `g` up to `T`: the run cut short at `T` (`cutAt`) is drained at an honest
proposal `B` whose slot closes by `T`. Then the whole run starts at `B` (`StartsAt`), whatever
happens after `T`, if the certificates that honest nodes hold agree. The healed proofs apply to the
cut run, and each fact is about events by `T`, or follows from one about such events:

* the votes of `B`'s slot are cast by `T`;
* a lock of an earlier slot was written by `T`, also if a node still holds it later;
* a finality vote signed before the slot after `B` is one of the cut run;
* a store that justifies nothing above the reset height finalizes below every block above that
  height, and `B` is one. This store may be read after `T`, and only here the agreement of the
  certificates is used. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A run that was healthy up to `T` starts at its opening.** -/
theorem startsAt_of_cut (hclean : CleanRun r)
    (hagree : ∀ y z i j, HonestCut r y i → HonestCut r z j →
      (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg) {T g aR : Time}
    (h0 : 0 ≤ T) (hT : T ≤ r.2.horizon) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal (cutAt r T) i B)
    (hD : DrainedFrom (cutAt r T) g (heldHeight (cutAt r T) g) aR B.slot T)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ T) :
    StartsAt r ⟨B.slot, B.root, max g 0, heldHeight (cutAt r T) g⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have hc' := cutAt_clean hclean h0 hT
  have hv' := hc'.1
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have hΔ := r.1.ΔAC_pos
  have htime : evtTime (cutAt r T) i = slotStart r B.slot := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * (cutAt r T).1.ΔAC ≤ evtTime (cutAt r T) i := htime.symm ▸ margin
  have deadline' : evtTime (cutAt r T) i + 6 * (cutAt r T).1.ΔAC ≤ T := htime.symm ▸ deadline
  change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ T at deadline
  have hcoh := heldBlocks_coherent hv hnc
  have held (y : V) (j : Nat) : (Reads.atCut r y j).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨y, j, h⟩
  have hBH : B ∈ HonestBlocks r := honestBlocks_cut_subset hv
    (honestProposal_mem_honestBlocks hv' hc'.2 hB (proposed_slot_pos hB.1))
  have hhigh : HighAt r (heldHeight (cutAt r T) g) B.root := highAt_of_cut hv
    (highAt_proposal_of_drained hv' hc'.2 hD hB le_rfl (by
      change 4 * r.1.ΔAC * (B.slot : Int) ≤ T; linarith))
  refine ⟨(le_add_of_nonneg_right (by linarith)).trans margin, ?_, ?_, ?_, ?_, ?_⟩
  · intro a j ha has
    have hj := emittedAt_lt_length hv ha
    have ht : evtTime r j ≤ T := by
      have h := (emittedAt_time hv ha).2
      change evtTime r j ≤ _ at h
      rw [show a.slot = B.slot from has] at h
      linarith
    have hj' := lt_cutAt_length hv hj ht
    have h := emitted_opening_target hv'
      (openingHeadUnanimous_of_drained hc' hB margin' deadline' hD) ((emittedAt_cut hv hj').mpr ha)
      has (by rw [evtTime_cut hv hj']; exact ht)
    rw [h]
    exact ⟨B, hBH, .refl⟩
  · intro y j hy l hl hlt hlive
    obtain ⟨k, hkj, p, w, hw, L, hL, hLs, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv j hy l hl
    have hk := hkj.trans_le hy.1
    have ht : evtTime r k ≤ T := by
      have hs : ((l.slot : Int) + 1) ≤ B.slot := by exact_mod_cast hlt
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * r.1.ΔAC by linarith)
      have h := (slottedConfirmation_time hv hw).2
      push_cast at h
      rcases h with h | h <;> nlinarith
    have hk' := lt_cutAt_length hv hk ht
    have hon : r.2.point.HonestAt y (evtTime r k) := fun hf => hy.2 (r.2.point.faultyAt_mono
      (cutTime_le hv (Nat.succ_le_of_lt hkj) hy.1) hf)
    -- follow the lock back in the cut run, where the healed proof applies
    have hk'' : HonestCut (cutAt r T) y (k + 1) := by
      refine ⟨hk', ?_⟩
      rw [cutTime_cut hv hk']
      exact hon
    rw [← atCut_cut hv hk'] at hL
    obtain ⟨m, hmk, p', w', hw', M, hM, hMs, hLM, hMw⟩ :=
      lockOrigin_slotted_held_atCut hv' (k + 1) hk'' L hL
    have hm := hmk.trans_le hk''.1
    have hon' : (cutAt r T).2.point.HonestAt y (evtTime (cutAt r T) m) := fun hf =>
      hk''.2 (r.2.point.faultyAt_mono (cutTime_le hv' (Nat.succ_le_of_lt hmk) hk''.1) hf)
    refine hlL.trans (runExtends_of_cut hv (T := T) (hLM.trans ?_))
    have hs : M.slot = l.slot := hMs.trans hLs
    exact opening_old_lock hc' hB margin' deadline' hD hon' (hMs.symm ▸ hw') hM hMw
      (hs ▸ hlt) (hs ▸ hlive)
  · intro y j a hs hy hh ht
    have hj : j < r.2.events.length := by obtain ⟨_, hj, -⟩ := hs; exact hj
    have hj' := lt_cutAt_length (T := T) hv hj (by
      change evtTime r j < 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) at ht
      push_cast at ht; linarith)
    have hs' := (signAt_cut hv hj').mpr hs
    have hy' : (cutAt r T).2.point.HonestAt y (evtTime (cutAt r T) j) := by
      rw [evtTime_cut hv hj']; exact hy
    refine runExtends_of_cut hv (T := T) (opening_old_row hc' hB deadline' hD hs' hy' ?_ hh (by
      rw [evtTime_cut hv hj']; exact ht))
    refine lt_of_not_ge fun hle => absurd ?_ (not_le.mpr hh)
    exact (signAt_height_le_post hs').trans (hmax_le_heldHeight
      (evtTime_nonneg hv' j) hle (Nat.le_findGreatest hj' le_rfl) hy')
  · intro hn st hst hj
    obtain ⟨x, k, hk, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hhigh
    obtain ⟨hR, y, n, t, hnl, ht0, htb, hle, hy, hsub⟩ := honestStore_iff.mp hst
    have hyn : HonestCut r y n := by
      refine ⟨hnl, fun hf => hy (r.2.point.faultyAt_mono ?_ hf)⟩
      cases n with
      | zero => exact ht0
      | succ n => exact hle n (Nat.lt_succ_self n)
    have hR' := reachable_atCut (r := r) x k
    have h := ProtocolBlocks.F_anc_of_hj_lt_of_safe hR hR' hcoh (hsub.trans (held y n)) (held x k)
      ((hagree y x n k hyn ⟨hk, hx⟩).of_subset hR hR' (reachable_atCut y n) hR' hsub fun _ h => h)
      hX (hj.trans_lt hXh)
    have hsX : (Reads.atCut r x k).node.fg.tree ⊆ HonestBlocks r :=
      store_subset_honestBlocks hv hk hx
    have hF : st.F ∈ HonestBlocks r := ⟨y, n, t, hnl, ht0, hle, hy,
      hsub (Goldilocks.Store.cache_invariants _ _ _ _ hR).1⟩
    exact hXr ▸ runExtends_pending_of_anc (honestChildBinds hv hnc) hF
      (Goldilocks.Anc.mono hsX h) .pending
  · intro y j hy X hX hXr
    have hXH := store_subset_honestBlocks hv hy.1 hy.2 hX
    exact height_lt_of_highAnchor hv hnc hXH (hXr.symm ▸ hhigh) .refl hX

end Consensus.EpbsGoldilocks

end
