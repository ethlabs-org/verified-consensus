module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry

/-! # An honest proposal is an honest block

An honest proposal held by its proposer after the proposing event is in `HonestBlocks`
(D3's `honestBlocks_of_proposal_held`, Outcome/Ancestry.lean, in a leaf). The held premise is
lane A's `proposal_held_after` (Service/OwnHeld.lean), which `honestProposal_mem_honestBlocks`
applies for a proposal of positive slot. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest proposal of positive slot is an honest block** (`proposal_held_after`). -/
theorem honestProposal_mem_honestBlocks (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hs0 : 0 < B.slot) : B ∈ HonestBlocks r :=
  honestBlocks_of_proposal_held hv hB (proposal_held_after hv hnc hB hs0)

end Consensus.EpbsGoldilocks

end
