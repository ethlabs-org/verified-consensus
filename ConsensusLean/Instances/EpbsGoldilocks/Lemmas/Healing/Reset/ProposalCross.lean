module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.ProposalHeight
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # The height of an accepted ePBS proposal (`accepted_proposal_height`) -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **A proposal accepted on a viable parent is at least `hmax - 1` and above `hj`**. At a
logged accepted block cut whose block `B` has a parent `D` held and viable in the store before
the cut, and carries every row of that store's `proposalAttestations` for `D`, and the store's
blocks on `D`'s entry test like `D`, the store after the cut puts `B` at height at least
`hmax - 1` and above `hj` of the store before. -/
theorem accepted_proposal_height {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {B D : Beacon (Fintype.card V)} (hc : e.cut = .fg (.block B true))
    (hp : B.parent = some D.root) (hD : D ∈ (fgBeforeCall r y i p).tree)
    (hv : (fgBeforeCall r y i p).IsViable D) (hsame : (fgBeforeCall r y i p).SameEntryAs D)
    (hatts : ∀ a ∈ (fgBeforeCall r y i p).proposalAttestations D, a ∈ B.fgPayload) :
    let pre := fgBeforeCall r y i p
    let post := fgBeforeCall r y i (p + 1)
    pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h := by
  intro pre post
  have hr := reachable_fgBeforeCall (r := r) y i p
  obtain ⟨pr, hpr, hσ⟩ := ProtocolBlocks.onBlock_σ (fgBeforeCall_of_accepted_block he hc)
  obtain rfl : pr = D.root := Option.some.inj (hpr.symm.trans hp)
  exact ⟨ProtocolBlocks.hmax_pred_le_of_isViable hv hσ,
    ProtocolBlocks.hj_lt_of_isViable hr hD hv hsame hatts hσ⟩

end Consensus.EpbsGoldilocks

end
