module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotTick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section
namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A drained report's low lock does not need to be recent relative to the proposal.
Its counted ballot is later than the reset seed and extends both lines. The lock
cannot be above the seed, which would place it above the reset height at its holder. -/
private theorem low_lock_anc_proposal [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u i j : Nat}
    {B L : Beacon (Fintype.card V)} {l : Lock} {x : V} (hd : DrainedFrom r g rh aR u z)
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hz : slotStart r B.slot ≤ z)
    (hBH : B ∈ HonestBlocks r) (hj : j + 1 ≤ r.2.events.length) (hjz : evtTime r j ≤ z)
    (hx : r.2.point.HonestAt x (evtTime r j))
    (hl : JointLock r (u - 2) l (j + 1)) (hL : L ∈ (Reads.atCut r x (j + 1)).node.fg.tree)
    (hLr : L.root = l.target.root) (hlow : ¬ HighAt r rh l.target.root) :
    Anc (HonestBlocks r) L B := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub {v n} : (Reads.atCut r v n).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨v, n, h⟩
  have hLH := store_subset_honestBlocks hv hj hx hL
  have hdpos : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hF := committeeHonestHalf_of_healthy_gst hv hd.healthy (g_le_floor g _ hdpos)
  have hg := gstSlot_add_le_of_drained hd
  rw [toNat_max_ediv g _ hdpos] at hg
  obtain ⟨seed, n, hseed, hn, hnz, hns, -⟩ := highSeed_of_drained_held hv hnc hd hF
  obtain ⟨v, m, hm, hvm, S, hS, hSr, hSH⟩ := highAt_iff.mp (highLock_iff.mp hseed).2
  have hSHon := store_subset_honestBlocks hv hm hvm hS
  have hdr := hd.drain
  unfold drainTime at hdr
  have hk2 := ep.two_le_k
  obtain ⟨c, jc, hjc, hc, hcs, hAbove, -⟩ := countedBallot_joint hv (hF.mono (by omega)) hl
  have hls := jointLock_slot_ge hl
  have hseedAbove := highCarry_at hv hnc hd hF (by omega) le_rfl seed n hseed hn hnz
    c jc hc ((cutTime_le hv (Nat.succ_le_of_lt hjc) hj).trans hjz) (by omega)
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc
    (runExtends_pending_of_ballotAbove hv hnc hAbove)
    (runExtends_pending_of_ballotAbove hv hnc hseedAbove)) with h | h
  · exact (honest_anc_of_runExtends hv hnc h hLH hLr hSHon hSr).trans
      (honest_anc_of_runExtends hv hnc (runExtends_proposal_of_drained hv hnc hd hB hu hz hseed
        hn hnz (by omega)) hSHon hSr hBH rfl)
  · have hSL := store_anc_of_held_anc hcoh
      ((honest_anc_of_runExtends hv hnc h hSHon hSr hLH hLr).mono honestBlocks_subset_held) hL
    have hrx := reachable_atCut (r := r) x (j + 1)
    rw [ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r := r) v m) hrx hcoh.1 hsub hsub hS
      (anc_mem_left hSL hL)] at hSH
    exact (hlow (highAt_iff.mpr ⟨x, j + 1, hj, hx, L, hL, hLr,
      hSH.trans_le (Healing.h_le_of_store_anc hrx hSL)⟩)).elim

/-- A drained report crosses the actual signed parent of the later proposal. A low lock below the
report is below the proposal (`low_lock_anc_proposal`), and so is a high one two or more slots
older (`runExtends_proposal_of_drained`). A high fast lock of the predecessor slot is comparable
with the proposal, also in the exact attest-duty state, and too old to be above it. -/
theorem finalCrossedParent_of_run {g aR z : Time} : FinalCrossedParent r g rh aR z := by
  apply finalCrossedParent_of_strict_report_ancestry
  intro u x j q Φ E C _ i B run hd hx hrep hC hCE hheld hu _ hB hrelay hz
  have : Nonempty V := ⟨x⟩
  obtain ⟨hv, hnc⟩ := run.clean
  have hj : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := hrep
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hΔ := r.1.ΔAC_pos
  have hjB : evtTime r j < slotStart r B.slot := by linarith
  have hjz := hjB.le.trans hz
  have slot_lt {s : Nat} (h : slotStart r s ≤ evtTime r j) : s < B.slot := by
    by_contra! hle
    exact (h.trans_lt hjB).not_ge
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by linarith))
  have hus := (slot_lt hu).le
  obtain ⟨s, k, hs, his, hDB, hBH, hcut, hy, hzi⟩ :=
    proposal_setup_of_drained hv hnc hd hB hus hz
  obtain ⟨l, hl, L, hL, hLr, hCL⟩ := report_jointLock hv hrep hx hC hCE
  have hLcut := (fgBeforeCall_tree_bounds (r := r) x j q).2 hL
  have hLH := store_subset_honestBlocks hv hj hx hLcut
  refine ⟨slot_lt (slotStart_le_of_held hv hj hheld), hCL.trans ?_⟩
  have hslot : u ≤ (Family.params (Reads.atCut r x j)).slot (evtTime r j) := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r x j))
      (evtTime_bounds hv hj).1 (u : Int)).mp hu
  have hlu : JointLock r (u - 2) l (j + 1) := hl.mono (Nat.sub_le_sub_right hslot 2)
  by_cases hhigh : HighAt r rh l.target.root
  swap
  · exact low_lock_anc_proposal hv hnc hd hB hus hz hBH hj hjz hx hlu hLcut hLr hhigh
  have hg := gstSlot_add_le_of_drained hd
  rw [toNat_max_ediv g _ (Int.mul_pos (by decide) hΔ)] at hg
  have hhl := highLock_iff.mpr
    ⟨hlu.mono (show (g / (4 * r.1.ΔAC)).toNat + 3 ≤ u - 2 by omega), hhigh⟩
  have below (h : RunExtends r l.target ⟨B.root, .pending⟩) : Anc (HonestBlocks r) L B :=
    honest_anc_of_runExtends hv hnc h hLH hLr hBH rfl
  have hls : l.slot ≤ s := jointLock_slot_le_of_cutTime hv hlu hj (by rwa [← hs])
  rcases hls.lt_or_eq with h2 | rfl
  · exact below (runExtends_proposal_of_drained hv hnc hd hB hus hz hhl hj hjz (by omega))
  have hcmp : NodesComparable r ⟨B.root, .pending⟩ l.target := by
    rcases jointLock_iff.mp (highLock_iff.mp hhl).1 with h |
      ⟨v, j', t, pre, post, hjj, he, hw, hds, hvt, hlt, hf, _⟩
    · obtain ⟨-, v, hvn, hl, hf, -⟩ := honestFastLock_iff.mp h
      exact nextSlotFastCarry_iff.mp (nextSlotFastCarry_of_drained hv hnc hDB hB.1 hs his hBH hcut
        hy hzi) v _ hj hvn hjB l hl hf hs.symm
    · obtain rfl := Nat.succ.inj hjj
      exact tickPreLock_comparable hv hnc hDB hB.1 hs his hBH hcut hy hzi he hw hds hvt
        ((evtTime_of_getElem he).symm.trans_lt hjB) hlt hf hs.symm
  rcases nodesComparable_iff.mp hcmp with h | h
  · exact ((slot_lt (slotStart_le_of_held hv hj hL)).not_ge
      ((honest_anc_of_runExtends hv hnc h hBH rfl hLH hLr).slot_le
        ((heldBlocks_coherent hv hnc).mono honestBlocks_subset_held)).1).elim
  · exact below h

end Consensus.EpbsGoldilocks
