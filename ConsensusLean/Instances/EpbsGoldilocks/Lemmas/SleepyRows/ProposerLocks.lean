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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch

/-! # Comparability of locks at the Sleepy proposal read -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- **The proposer's unexpired locks are comparable with a node of its read frame that is compatible
with every node confirmed from the start on**: each is below one of these. -/
theorem proposerLocks_comparable_of_sleepy {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1)
    {x : Node} (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x)
    (hxΦ : ∃ B ∈ (proposerFrame r i C).tree, B.root = x.root) :
    ∀ l ∈ (eraseState (proposerRead r i C).node.ac).locks, C.slot ≤ l.expiry →
      (∃ B ∈ (proposerFrame r i C).tree, B.root = l.target.root) →
      Extends (proposerFrame r i C) x l.target ∨ Extends (proposerFrame r i C) l.target x := by
  intro l hl hlive hlΦ
  have hrun := hC.run
  have hcut := (hC.reader hs).cut
  change l ∈ (proposerRead r i C).node.ac.locks at hl
  rw [Family.locks_proposalRead r hrun.clean.1 (s := s) (by rw [hs]) hC.proposed.1] at hl
  obtain ⟨c, hc, hlc⟩ := hrun.live_lock_from hcut (t := 4 * r.1.ΔAC * C.slot)
    (Start.past_iff.mpr (.inr (slotStart_le (Nat.succ_le_of_lt hC.after)))) hl (by
      rw [hs, Family.slot_slotStart, ← hs]
      exact hlive)
  rw [proposerFrame_eq hs] at hxΦ hlΦ ⊢
  exact (CompatibleNodes.below hrun.clean (hP c hc).symm hlc).imp
    (extends_frame_of_run hrun.clean hcut hxΦ hlΦ) (extends_frame_of_run hrun.clean hcut hlΦ hxΦ)

end Consensus.EpbsGoldilocks

end
