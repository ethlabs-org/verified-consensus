module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Chain.Weight
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks

@[expose] public section

/-! # The paper level with weights

In slot `s` validator `v` has weight `w s v`, the same at all nodes. All counts are by weight. -/

namespace Consensus.Layers.Steps.Weights

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, counted by weight. -/
noncomputable def goldilocks (k : Nat) (w : Nat → V → Nat) : Parts V B :=
  simple (fun s => weight (w s)) (slowLocks k) oneProposal

/-- **What is claimed**: the same as with one vote each. -/
def Claims (k : Nat) : Prop := ∀ (w : Nat → V → Nat) (r : Run V B),
  let P := goldilocks V B k w
  r.Follows P → r.HasHeads P ∧ (∀ g, (r.outcome P).Safe k g) ∧ (∀ g, (r.outcome P).Live k g) ∧
    (r.outcome P).Survives k k

end Consensus.Layers.Steps.Weights
end
