module
public import ConsensusLeanTest.Layers.Plain.Text
public import ConsensusLeanTest.Layers.Chain.Weight
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks

@[expose] public section

/-! # The paper level with weights

In slot `s` validator `v` has weight `w s v`, the same at all nodes. All counts are by weight. -/

namespace Consensus.Layers.Weights

open Chain Plain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, counted by weight. -/
noncomputable def goldilocks (k : Nat) (w : Nat → V → Nat) : Parts V B :=
  ⟨fun s => weight (w s), slowLocks k, oneProposal⟩

/-- **What is claimed**: the same as with one vote each. -/
def Claims (k : Nat) : Prop := ∀ (w : Nat → V → Nat) (r : Run V B),
  r.Follows (goldilocks V B k w) → (r.outcome (goldilocks V B k w)).Guarantees k k

end Consensus.Layers.Weights
end
