module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalReadLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # Comparability of locks at the Sleepy proposal read -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The proposer's unexpired locks are comparable with a node of its read frame that is compatible
with every node confirmed from the start on**: each is below one of these. -/
theorem proposerLocks_comparable_of_sleepy (hrun : SleepyFrom r s₀)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hσ : s₀.slot < C.slot)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {x : Node} (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x)
    (hxΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root) :
    ∀ l ∈ (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node.ac).locks, C.slot ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) x l.target ∨
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) l.target x := by
  intro l hl hlive hlΦ
  let w := r.2.key C.proposer
  let T := 4 * r.1.ΔAC * (C.slot : Int)
  have hv := hrun.clean.1
  have hi := (List.getElem?_eq_some_iff.mp hC.1).1
  have hcut : HonestCut r w i := ⟨hi.le, honestAt_of_le (cutTime_le hv (Nat.le_succ i)
    (Nat.succ_le_of_lt hi)) hready.2.2.1⟩
  have hs : C.slot - 1 + 1 = C.slot := by omega
  have hlocks := Family.locks_proposalRead r hv (s := C.slot - 1) (t := T)
    (by rw [hs]) hC.1
  change l ∈ (proposalRead ep r i w T).node.ac.locks at hl
  rw [hlocks] at hl
  obtain ⟨c, hc, hlc⟩ := hrun.live_lock_from hcut (t := T)
    (Start.past_iff.mpr (.inr (slotStart_le (Nat.succ_le_of_lt hσ)))) hl (by
      rw [show T = 4 * r.1.ΔAC * ((C.slot - 1 + 1 : Nat) : Int) by rw [hs],
        Family.slot_slotStart, hs]
      exact hlive)
  have hΦ : eraseFrame (Goldilocks.Node.frame (proposalRead ep r i w T).node) =
      eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node) := by
    change eraseFrame (proposalRead ep r i w (slotStart r C.slot)).node.fg.toFrame = _
    rw [← hs, proposalRead_fg_eq_atCut]
    rfl
  rw [hΦ] at hxΦ hlΦ ⊢
  exact (CompatibleNodes.below hrun.clean (hP c hc).symm hlc).imp
    (extends_frame_of_run hrun.clean hcut hxΦ hlΦ) (extends_frame_of_run hrun.clean hcut hlΦ hxΦ)

end Consensus.EpbsGoldilocks

end
