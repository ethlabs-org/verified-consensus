module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Instance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions

public section

/-! # Read-only proposal construction and ordinary own-block receipt -/

namespace Consensus.Goldilocks
open AC

namespace Node
variable {sp : ACParams}

/-- The proposal cut is read-only, including when no proposal is returned. -/
theorem acProposal_state (st : NodeState (goldilocksAC sp (List (FG.Att sp.n)))) (t : Time) :
    (acProposal st t).1 = st := by
  simp only [acProposal, goldilocksAC, AC.acProposal_state]

end Node
end Consensus.Goldilocks

end
