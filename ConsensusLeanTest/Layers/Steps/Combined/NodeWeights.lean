module
public import ConsensusLeanTest.Layers.Steps.Chain.Weight
public import ConsensusLeanTest.Layers.Steps.Node.Network
public import ConsensusLeanTest.Layers.Steps.Node.ShortLocks
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal

@[expose] public section

/-! # The node level with weights and a lock lifetime -/

namespace Consensus.Layers.Steps.NodeWeights

open Node

variable (V B : Type) [SemilatticeInf B] [OrderBot B]

/-- **The protocol**: as `Node.goldilocks`, counted by weight, and with locks that bind for `l`
slots. -/
noncomputable def goldilocks (k l : Nat) (w : Nat → V → Nat) : Parts V B :=
  ⟨fun s => weight (w s), shortKeeper k l, Chain.oneProposal⟩

/-- **What is claimed**, for `l ≤ k`. -/
def Claims (k l : Nat) : Prop := ∀ (w : Nat → V → Nat) (r : Run (goldilocks V B k l w)), r.Follows →
  (∀ g, r.outcome.Safe l g) ∧ (∀ g, r.outcome.Live l g) ∧ r.outcome.Survives k l

end Consensus.Layers.Steps.NodeWeights
end
