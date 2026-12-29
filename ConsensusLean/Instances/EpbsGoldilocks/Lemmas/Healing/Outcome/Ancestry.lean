module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

/-! # Honest proposals in the honest tree

A proposal is released at the start of its slot, which is positive. If the honest proposer accepted
its proposal at the event, the proposal is in the honest tree. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks (Anc)

variable {n : Nat}

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- A released proposal has the slot clock at the event's post-cut. -/
theorem proposed_evtTime {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

/-- Proposal duties never release an item at slot zero. -/
theorem proposed_slot_pos {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : 0 < B.slot := by
  obtain ⟨htick, o, ho, item, hm, ha, _⟩ := h
  exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1

/-- The store of an honest proposer after its proposal event holds honest blocks. -/
private theorem proposal_post_store_honest (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) :
    (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree ⊆ HonestBlocks r := by
  intro C hC
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have ht := proposed_evtTime hB.1
  refine ⟨r.2.key B.proposer, i + 1, evtTime r i, hi,
    ht.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).1, fun k hk => ?_,
    fun hf => hB.2 (r.2.faultyAt_mono
      (ht.le.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf), hC⟩
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) (i + 1) (by omega) hi

/-- Own acceptance at the proposal event witnesses membership in the honest
tree; honesty at the slot's first-delay cutoff suffices for the earlier cut. -/
theorem honestBlocks_of_proposal_held (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hheld : B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree) :
    B ∈ HonestBlocks r :=
  proposal_post_store_honest hv hB hheld

end Consensus.EpbsGoldilocks

end
