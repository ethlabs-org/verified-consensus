module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Forget registry bookkeeping, retaining the actual FG frame, AC and durable record. -/
def project (st : NodeState A R) : Goldilocks.NodeState A :=
  ⟨st.fg.toStore, st.ac, st.record⟩

theorem project_eq (st : NodeState A R) :
    project st = ⟨st.fg.toStore, st.ac, st.record⟩ := by rfl

end Consensus.Goldilocks.Dynasty.Simulation

end
