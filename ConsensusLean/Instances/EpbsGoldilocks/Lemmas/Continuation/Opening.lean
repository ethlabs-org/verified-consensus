module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PreDrainLow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # What an opening of a healed run leaves behind

Let `B` be an honest proposal of a drained run (`DrainedFrom` at `B.slot`). Two facts about the time
before `B`, besides the unanimous votes of its slot (`openingHeadUnanimous_of_drained`):

* `opening_old_lock`: a lock of an earlier slot, at the end of the event that wrote it, names a node
  at or below `B` if it can still be live at `B.slot`;
* `opening_old_row`: a finality vote above the reset height, signed after the reset cut and before
  the slot after `B` by a validator then honest, is for a block at or below `B`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat} {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **A lock from before the opening is at or below it.** -/
theorem opening_old_lock (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z)
    {y : V} {j p : Nat} {w : Node} {L : Lock} (hon : r.2.point.HonestAt y (evtTime r j))
    (hw : SlottedConfirmation r y j p L.slot w)
    (hL : L ∈ (Reads.atCut r y (j + 1)).node.ac.locks) (hLw : RunExtends r L.target w)
    (hlt : L.slot < B.slot) (hlive : B.slot < L.slot + ep.k) :
    RunExtends r L.target ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have unanimous := openingHeadUnanimous_of_drained hclean hB margin deadline hD
  have htime := proposed_evtTime hB.1
  have margin' : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := htime ▸ margin
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hgk := gstSlot_add_le_of_drained hD
  have hDdt := drainedFrom_drainTime hD
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hconf : ConfirmedEventAt r y j p w L.slot := by
    obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp hw
    refine confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, ?_⟩
    rcases h with ⟨q, hq, hk, hs, hx⟩ | ⟨hm, U, hU, hx⟩
    · exact Or.inl ⟨q, hq, hk, hs, hx⟩
    · exact Or.inr ⟨hm.symm, U, hU, hx⟩
  obtain ⟨hts, hte⟩ := slottedConfirmation_time hv hw
  have hjz : evtTime r j ≤ z := by
    have h1 := hmono (Nat.succ_le_of_lt hlt)
    simp only [slotStart, Nat.cast_succ, mul_add, mul_one] at h1 deadline'
    push_cast at hte
    rcases hte with h | h
    · linarith
    · rw [h]; linarith
  rcases le_or_gt (evtTime r j) (slotStart r (drainTime ep r aR)) with hpre | hpost
  · have hrc : resetCut r g < evtTime r j := by
      have h1 : resetCut r g < slotStart r L.slot := by
        change 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) <
          4 * r.1.ΔAC * (L.slot : Time)
        have : (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < L.slot := by
          exact_mod_cast (show (max g 0 / (4 * r.1.ΔAC)).toNat + 3 < L.slot by omega)
        nlinarith
      exact h1.trans_le hts
    obtain ⟨F, hF, -⟩ := id hLw
    exact preDrain_lock_below_opening hclean hB margin deadline hD unanimous
      (l := L) hon hrc hpre hlive hlt hw rfl hL ⟨F, hF, .refl⟩ hLw
  · have carried := carriedOn_confLock_drained hv hnc hDdt (gst_margin_of_drained hDdt).le
      (le_add_of_nonneg_right zero_le_one)
    obtain ⟨a₀, j₀, ha₀, ha₀s, ha₀t, ha₀z⟩ :=
      opening_cast_of_drained hclean hB margin' deadline' hD unanimous
    have hC := (carriedOn_iff.mp carried) y j p w L.slot hconf hpost hjz hon trivial
    have hkz : r.2.cutTime (j₀ + 1) ≤ z := by
      change 4 * r.1.ΔAC * B.slot + 6 * r.1.ΔAC ≤ z at deadline'
      linarith
    exact hLw.trans (ha₀t ▸ hC.2.1 a₀ j₀ ha₀ (ha₀s ▸ hlt) hkz)

omit [DecidableEq V] in
private theorem slot_lt_of_anc {S : Set (Beacon (Fintype.card V))} (hS : Goldilocks.Coherent S)
    {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc S X Y) : X = Y ∨ X.slot < Y.slot := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hp ih =>
    have h := hS.2 _ hp.1 _ hp.2.1 hp.2.2
    exact Or.inr (ih.elim (fun he => he ▸ h) fun hl => hl.trans h)

/-- **A finality vote from between the reset and the end of the opening's slot is at or below the
opening.** -/
theorem opening_old_row (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z) (hD : DrainedFrom r g rh aR B.slot z)
    {y : V} {j : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r y j a)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hrc : resetCut r g < evtTime r j)
    (hh : rh < a.h) (ht : evtTime r j < 4 * r.1.ΔAC * (B.slot + 1 : Nat)) :
    RunExtends r ⟨a.T, .pending⟩ ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have hΔ := r.1.ΔAC_pos
  have htime := proposed_evtTime hB.1
  have hpos := proposed_slot_pos hB.1
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hcoh := heldBlocks_coherent hv hnc
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g (4 * r.1.ΔAC)
    (by linarith))
  obtain ⟨X, hX, hXr, -⟩ := signAt_entry_post hs
  obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hs
  obtain ⟨-, -, -, he, -, l, -, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
    highLock_of_release hv hnc (highSourceFloor_of hv hnc hD hF) hsend ho hm hh
      fun he => by
        have h : evtTime r j = t := evtTime_of_getElem he
        rwa [← h, max_eq_right hrc.le]
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hXH : X ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hjl, hy⟩ hX
  obtain rfl : X = T := hcoh.1 (honestBlocks_subset_held hXH) hT (hXr.trans hTr.symm)
  have hXs : X.slot ≤ B.slot := by
    refine Nat.le_of_lt_succ ((store_slot_le hv y hjl le_rfl hX).trans_lt ?_)
    by_contra! hn
    have h0 : 0 ≤ evtTime r j := resetCut_nonneg.trans hrc.le
    have := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y (j + 1))) h0
      ((B.slot + 1 : Nat) : Int)).mpr (by exact_mod_cast hn)
    exact absurd ht (not_lt.mpr this)
  have heads := heads_target_proposal_of_drained hv hnc hD hB le_rfl (by linarith)
  have hcmp := highLock_rootsComparable_of_drained_heads hv hnc hD hB le_rfl heads
    (by simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at deadline' ⊢
        linarith) hl hjl
    (show evtTime r j ≤ z by change slotStart r B.slot + _ ≤ z at deadline'
                             push_cast at ht
                             change slotStart r B.slot + _ ≤ z at deadline'
                             simp only [slotStart, mul_add, mul_one] at deadline' ht
                             linarith)
  have hXB : Goldilocks.Anc (FGProjection.RunCuts.HeldBlocks r) X B := by
    rcases rootsComparable_iff.mp hcmp L hL hLr B (honestBlocks_subset_held hBH) rfl with h | h
    · exact hTL.trans h
    · rcases anc_comparable_of_common hcoh.1 hTL h with h | h
      · exact h
      · rcases slot_lt_of_anc hcoh h with rfl | h
        · exact .refl
        · exact absurd h (not_lt.mpr hXs)
  -- the path from `B` down to `X` stays in a store of an honest node
  obtain ⟨w, k, t', hk, h0, hkt, hw, hBk⟩ := id hBH
  have hsub : (Reads.atCut r w k).node.fg.tree ⊆ HonestBlocks r :=
    fun D hD => ⟨w, k, t', hk, h0, hkt, hw, hD⟩
  have h := (store_anc_of_held_anc hcoh hXB hBk).mono hsub
  exact hXr ▸ runExtends_pending_of_anc (honestChildBinds hv hnc) hXH h .pending

end Consensus.EpbsGoldilocks

end
