module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Healing

@[expose] public section

/-! # Restarts through a finite horizon -/

namespace Consensus.Goldilocks.Generic

variable {P : Params}

/-- Honest restarts are bounded only through the finite horizon. -/
def NoRestartUpTo (A : NodeAC P) (tr : RunTrace A) (H : Time → Set (Fin P.n)) (t b : Time) : Prop :=
  ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b → tr.time k ≤ t

end Consensus.Goldilocks.Generic

end
