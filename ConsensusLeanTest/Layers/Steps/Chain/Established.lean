module
public import ConsensusLeanTest.Layers.Steps.Chain.Run

@[expose] public section

/-! # Established blocks -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **`C` is established by slot `s`**: a result of a good slot extends it, and since then all
voters have voted for it. -/
def Run.Established (r : Run V B) (P : Parts V B) (s : Nat) (C : B) : Prop :=
  ∃ a ≤ s, r.Good P.size a ∧ (∃ v R, r.result v a = some R ∧ C ≤ R) ∧
    ∀ i, a < i → i ≤ s → (r.outcome P).AllVoteFor i C

end Consensus.Layers.Steps.Chain
end
