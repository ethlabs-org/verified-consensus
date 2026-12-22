module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Honest HEADs of a proposal's slot target the proposal

Every HEAD of an honest proposal's slot `s`, emitted by a seat honest at its cast, targets
`⟨Q, PENDING⟩` (`HeadsTargetProposal`; the warm-proposal HEAD unanimity, stock's proposal votes).
A HEAD of slot `s` is cast by `ts(s) + Δ` (`walkInput_of_head_cast`), so there are two cases.

* An early cast (before `ts(s) + Δ`) targets a block of its own slot in its frame (C-rows'
  `tryHead_early_slot`, named input `EarlyCastSlot`). That block is the proposal, the only block of
  slot `s` in an honest cast frame while the proposer is honest (`slot_succ_tree_unique`), and a
  target on a block of the HEAD's own slot is PENDING (C-rows' `emitted_target_pending`, named input
  `CurrentSlotPending`).
* A deadline cast (at `ts(s) + Δ`) targets the proposal by B's deadline replay
  (`deadline_walk_of_proposer_replay`, named input `DeadlineCastsTarget`).

The inputs are stated as their owners' conclusions, so this file builds on any branch carrying
`CastInput`, `ParentSplit` and `Ptc`. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Every honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩`** (emitted by a seat honest at its
cast, `EmittedAt`). -/
def HeadsTargetProposal (r : (epbsSystem ep V).Run) (Q : Beacon (Fintype.card V)) : Prop :=
  ∀ a j, EmittedAt r a j → a.slot = Q.slot → a.target = ⟨Q.root, .pending⟩

theorem headsTargetProposal_iff {Q : Beacon (Fintype.card V)} : HeadsTargetProposal r Q ↔
    ∀ a j, EmittedAt r a j → a.slot = Q.slot → a.target = ⟨Q.root, .pending⟩ := Iff.rfl

/-- **Named input (C-rows, `tryHead_early_slot`): an early cast targets a block of its slot.**
A HEAD recorded by a tally read before its slot's deadline targets the root of a block of the
HEAD's slot in the tally's frame. -/
def EarlyCastSlot (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r v j → q.emittedHead = some h →
    let sp := Family.params (Reads.atCut r v j)
    q.time < sp.ts (sp.slot q.time) + sp.Δ →
    ∃ T ∈ q.frame.tree, T.root = h.target.root ∧ T.slot = h.slot

theorem earlyCastSlot_iff : EarlyCastSlot r ↔
    ∀ v j (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r v j → q.emittedHead = some h →
      let sp := Family.params (Reads.atCut r v j)
      q.time < sp.ts (sp.slot q.time) + sp.Δ →
      ∃ T ∈ q.frame.tree, T.root = h.target.root ∧ T.slot = h.slot := Iff.rfl

/-- **Named input (C-rows, `emitted_target_pending`): a target on a block of the HEAD's own slot
is PENDING.** -/
def CurrentSlotPending (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → ∀ T : Beacon (Fintype.card V),
    T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree → T.root = a.target.root →
    T.slot = a.slot → a.target.status = .pending

theorem currentSlotPending_iff : CurrentSlotPending r ↔
    ∀ (a : HeadVote (Fintype.card V)) j, EmittedAt r a j → ∀ T : Beacon (Fintype.card V),
      T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree → T.root = a.target.root →
      T.slot = a.slot → a.target.status = .pending := Iff.rfl

end Consensus.EpbsGoldilocks

end
