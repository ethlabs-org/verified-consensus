module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A slotted confirmation is a confirmation event of its slot. -/
theorem SlottedConfirmation.confirmedEventAt {y : V} {i p m : Nat} {w : Node}
    (h : SlottedConfirmation r y i p m w) : ConfirmedEventAt r y i p w m := by
  obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp h
  exact confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, h.imp_right fun ⟨hm, h⟩ => ⟨hm.symm, h⟩⟩

set_option linter.unusedVariables false in
/-- The target of a pre-drain lock is below the opening if the writer's end cut holds a lock
of its slot above it and below the logged result. A high written target is a reset source; a low
target is below the seed. The possibly vetoed suffix of the raw result is not carried. -/
theorem preDrain_lock_below_opening (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {v : V} {j p : Nat} {w : Node} {l L : Lock}
    (hon : r.2.point.HonestAt v (evtTime r j)) (hcut : resetCut r g < evtTime r j)
    (hpre : evtTime r j ≤ slotStart r (drainTime ep r aR))
    (hexp : B.slot + 1 ≤ l.slot + ep.k) (hm : l.slot < B.slot)
    (hw : SlottedConfirmation r v j p l.slot w) (hLm : L.slot = l.slot)
    (hL : L ∈ (Reads.atCut r v (j + 1)).node.ac.locks)
    (hlL : RunExtends r l.target L.target) (hLw : RunExtends r L.target w) :
    RunExtends r l.target ⟨B.root, .pending⟩ := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨v⟩
  have hΔ := r.1.ΔAC_pos
  have hdr := hD.drain
  have hgk := gstSlot_add_le_of_drained hD
  rw [proposed_evtTime hB.1] at margin deadline
  rw [← hLm] at hexp hm hw
  have hj : j < r.2.events.length := hw.event_lt_length
  have hz : evtTime r j ≤ z := by
    have h : slotStart r (drainTime ep r aR) ≤ slotStart r B.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdr) (by linarith)
    linarith
  -- an honest opening cast: a reset source of an older slot is below it
  obtain ⟨a, k, ha, has, hat, hak⟩ :=
    opening_cast_of_drained hclean hB margin deadline hD unanimous
  have haz := hak.trans (show slotStart r B.slot + r.1.ΔAC ≤ z by linarith)
  refine runExtends_trans hlL (hat ▸ ?_)
  by_cases hhigh : HighAt r rh L.target.root
  · have hg : (g / (4 * r.1.ΔAC)).toNat ≤ (max g 0 / (4 * r.1.ΔAC)).toNat :=
      Int.toNat_le_toNat (Int.ediv_le_ediv (by linarith) (le_max_left g 0))
    exact resetSource_below_ballot hv hnc hD (resetSources_iff.mpr ⟨highSourceLock_iff.mpr
      ⟨sourceLock_iff.mpr (Or.inr ⟨hj, v, hon, hL, by omega⟩), hhigh⟩, hj, hz⟩) ha haz (has ▸ hm)
  -- a low target is comparable with the seed through the confirmation's supporter, so below it
  have hts : 4 * r.1.ΔAC * (L.slot : Time) ≤ evtTime r j := by
    obtain ⟨-, q, hq, hqm, hc⟩ := hw.confirmedEventAt.read hv
    have T := tallyRead_timing hv hj hq
    rw [hqm] at T
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · linarith [(T.1 hk).1]
    · exact (T.2 hk).1
  have hpost : max g 0 + 10 * r.1.ΔAC < evtTime r j := by
    have hgm : max g 0 ≤ slotStart r (L.slot - 3) :=
      g_le_ts_of_floor hΔ (by omega : (max g 0 / (4 * r.1.ΔAC)).toNat + 1 ≤ L.slot - 3)
    have hm3 : ((L.slot - 3 : Nat) : Int) = (L.slot : Int) - 3 := by omega
    simp only [slotStart, hm3, mul_sub] at hgm
    linarith
  obtain ⟨c, _, -, hc, hcs, hcz, hwc⟩ :=
    confirmation_honestSupporter hv hD le_rfl hw.confirmedEventAt hpost hz hon
  obtain ⟨S, n, hS, hn, hnz, hSs, -⟩ := highSeed_of_drained_held hv hnc hD
    (committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ (by linarith)))
  have hSm : S.slot < L.slot := by unfold drainTime at hdr; omega
  have source := hS.resetSource hn hnz
  rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc (runExtends_trans hLw hwc)
    (resetSource_below_ballot hv hnc hD source hc (hcz.trans hz) (hcs ▸ hSm))) with h | h
  · exact runExtends_trans h (resetSource_below_ballot hv hnc hD source ha haz (has ▸ hSm.trans hm))
  · exact (hhigh (highAt_of_runExtends hv hnc (highLock_iff.mp hS).2 h hj hon
      ((AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).2.2.1 L hL))).elim

end Consensus.EpbsGoldilocks

end
