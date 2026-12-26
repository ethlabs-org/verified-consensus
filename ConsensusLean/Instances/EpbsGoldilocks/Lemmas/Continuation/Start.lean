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

Let a run be healthy from `g` and drained at an honest proposal `B` whose slot closes in the run.
Then it starts at `B` (`startsAt_of_drained`), if the certificates that honest nodes hold agree.

If a run was healthy only up to `T`, this holds of the run cut short at `T` (`cutAt`), and the whole
run then starts at `B` too, whatever happens after `T` (`startsAt_of_cut`). Each fact is about
events by `T`, or follows from one about such events:

* the votes of `B`'s slot are cast by `T`;
* a lock of an earlier slot was written by `T`, also if a node still holds it later;
* a finality vote signed before the slot after `B` is one of the cut run;
* a store that justifies nothing above the reset height finalizes below every block above that
  height, and `B` is one (`low_of_high`). This store may be read after `T`, and only here the
  agreement of the certificates is used. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **An honest store that justifies nothing above the height of an honest block finalizes at or below
the block**, if the certificates that honest nodes hold agree. -/
private theorem low_of_high (hclean : CleanRun r)
    (hagree : ∀ y z i j, HonestCut r y i → HonestCut r z j →
      (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg) {H : Nat}
    {B : Beacon (Fintype.card V)} (hhigh : HighAt r H B.root) (hn : 0 < (Model.pubOf r.1).n)
    (st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V)))
    (hst : HonestStore r r.2.horizon st) (hj : st.hj ≤ H) :
    RunExtends r ⟨st.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have held (y : V) (j : Nat) : (Reads.atCut r y j).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨y, j, h⟩
  obtain ⟨x, k, hk, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hhigh
  obtain ⟨hR, y, n, t, hnl, ht0, htb, hle, hy, hsub⟩ := honestStore_iff.mp hst
  have hyn : HonestCut r y n := by
    refine ⟨hnl, fun hf => hy (r.2.point.faultyAt_mono ?_ hf)⟩
    cases n with
    | zero => exact ht0
    | succ n => exact hle n (Nat.lt_succ_self n)
  have hR' := reachable_atCut (r := r) x k
  have h := ProtocolBlocks.F_anc_of_hj_lt_of_safe hR hR' (heldBlocks_coherent hv hnc)
    (hsub.trans (held y n)) (held x k)
    ((hagree y x n k hyn ⟨hk, hx⟩).of_subset hR hR' (reachable_atCut y n) hR' hsub fun _ h => h)
    hX (hj.trans_lt hXh)
  have hsX : (Reads.atCut r x k).node.fg.tree ⊆ HonestBlocks r :=
    store_subset_honestBlocks hv hk hx
  have hF : st.F ∈ HonestBlocks r := ⟨y, n, t, hnl, ht0, hle, hy,
    hsub (Goldilocks.Store.cache_invariants _ _ _ _ hR).1⟩
  exact hXr ▸ runExtends_pending_of_anc (honestChildBinds hv hnc) hF
    (Goldilocks.Anc.mono hsX h) .pending

/-- **A healthy run starts at its opening.** -/
theorem startsAt_of_drained (hclean : CleanRun r)
    (hagree : ∀ y z i j, HonestCut r y i → HonestCut r z j →
      (Reads.atCut r y i).node.fg.CertsAgreeWith (Reads.atCut r z j).node.fg) {g aR : Time}
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hD : DrainedFrom r g (heldHeight r g) aR B.slot r.2.horizon)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ r.2.horizon) :
    StartsAt r ⟨B.slot, B.root, max g 0, heldHeight r g⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have hΔ := r.1.ΔAC_pos
  have htime : evtTime r i = slotStart r B.slot := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i := htime.symm ▸ margin
  have deadline' : evtTime r i + 6 * r.1.ΔAC ≤ r.2.horizon := htime.symm ▸ deadline
  change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ r.2.horizon at deadline
  have hBH := honestProposal_mem_honestBlocks hv hnc hB (proposed_slot_pos hB.1)
  have hhigh : HighAt r (heldHeight r g) B.root :=
    highAt_proposal_of_drained hv hnc hD hB le_rfl (by
      change 4 * r.1.ΔAC * (B.slot : Int) ≤ r.2.horizon; linarith)
  refine ⟨(le_add_of_nonneg_right (by linarith)).trans margin, fun a j ha has => ?_, ?_, ?_,
    low_of_high hclean hagree hhigh, ?_⟩
  · have h := (emittedAt_time hv ha).2
    rw [emitted_opening_target hv (openingHeadUnanimous_of_drained hclean hB margin' deadline' hD)
      ha has (by
        change evtTime r j ≤ _ at h
        rw [show a.slot = B.slot from has] at h
        linarith)]
    exact ⟨B, hBH, .refl⟩
  · intro y j hy l hl hlt hlive
    obtain ⟨m, hmj, p, w, hw, M, hM, hMs, hlM, hMw⟩ := lockOrigin_slotted_held_atCut hv j hy l hl
    have hon : r.2.point.HonestAt y (evtTime r m) := fun hf => hy.2 (r.2.point.faultyAt_mono
      (cutTime_le hv (Nat.succ_le_of_lt hmj) hy.1) hf)
    exact hlM.trans (opening_old_lock hclean hB margin' deadline' hD hon (hMs.symm ▸ hw) hM hMw
      (hMs.symm ▸ hlt) (hMs.symm ▸ hlive))
  · intro y j a hs hy hh ht
    have hj : j < r.2.events.length := by obtain ⟨_, hj, -⟩ := hs; exact hj
    refine opening_old_row hclean hB deadline' hD hs hy ?_ hh ht
    refine lt_of_not_ge fun hle => absurd ?_ (not_le.mpr hh)
    exact (signAt_height_le_post hs).trans (hmax_le_heldHeight
      (evtTime_nonneg hv j) hle (Nat.le_findGreatest hj le_rfl) hy)
  · intro y j hy X hX hXr
    have hXH := store_subset_honestBlocks hv hy.1 hy.2 hX
    exact height_lt_of_highAnchor hv hnc hXH (hXr.symm ▸ hhigh) .refl hX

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
  have hΔ := r.1.ΔAC_pos
  have cut {y : V} {j : Nat} (h : HonestCut (cutAt r T) y j) : HonestCut r y j :=
    ⟨h.1.trans (cutAt_length_le hv), by have := h.2; rwa [cutTime_cut hv h.1] at this⟩
  have start := startsAt_of_drained hc' (fun y z i j hy hz => by
    rw [atCut_cut hv hy.1, atCut_cut hv hz.1]; exact hagree y z i j (cut hy) (cut hz)) hB hD margin
    deadline
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  change 4 * r.1.ΔAC * (B.slot : Int) + 6 * r.1.ΔAC ≤ T at deadline
  have hhigh : HighAt r (heldHeight (cutAt r T) g) B.root := highAt_of_cut hv
    (highAt_proposal_of_drained hv' hc'.2 hD hB le_rfl (by
      change 4 * r.1.ΔAC * (B.slot : Int) ≤ T; linarith))
  refine ⟨start.gst, ?_, ?_, ?_, low_of_high hclean hagree hhigh, ?_⟩
  · intro a j ha has
    have h := (emittedAt_time hv ha).2
    change evtTime r j ≤ _ at h
    rw [show a.slot = B.slot from has] at h
    have hj' := lt_cutAt_length (T := T) hv (emittedAt_lt_length hv ha) (by linarith)
    exact runExtends_of_cut hv (start.votes a j ((emittedAt_cut hv hj').mpr ha) has)
  · intro y j hy l hl hlt hlive
    obtain ⟨k, hkj, p, w, hw, L, hL, hLs, hlL, -⟩ := lockOrigin_slotted_held_atCut hv j hy l hl
    have hk := hkj.trans_le hy.1
    have ht : evtTime r k ≤ T := by
      have hs : ((l.slot : Int) + 1) ≤ B.slot := by exact_mod_cast hlt
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * r.1.ΔAC by linarith)
      have h := (slottedConfirmation_time hv hw).2
      push_cast at h
      rcases h with h | h <;> nlinarith
    have hk' := lt_cutAt_length hv hk ht
    rw [← atCut_cut hv hk'] at hL
    refine hlL.trans (runExtends_of_cut hv (T := T) (start.locks y (k + 1) ⟨hk', ?_⟩ L hL
      (hLs.symm ▸ hlt) (hLs.symm ▸ hlive)))
    rw [cutTime_cut hv hk']
    exact fun hf => hy.2 (r.2.point.faultyAt_mono (cutTime_le hv (Nat.succ_le_of_lt hkj) hy.1) hf)
  · intro y j a hs hy hh ht
    have hj : j < r.2.events.length := by obtain ⟨_, hj, -⟩ := hs; exact hj
    have hj' := lt_cutAt_length (T := T) hv hj (by
      change evtTime r j < 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) at ht
      push_cast at ht; linarith)
    exact runExtends_of_cut hv (start.rows y j a ((signAt_cut hv hj').mpr hs)
      (by rw [evtTime_cut hv hj']; exact hy) hh (by rw [evtTime_cut hv hj']; exact ht))
  · intro y j hy X hX hXr
    have hXH := store_subset_honestBlocks hv hy.1 hy.2 hX
    exact height_lt_of_highAnchor hv hnc hXH (hXr.symm ▸ hhigh) .refl hX

end Consensus.EpbsGoldilocks

end
