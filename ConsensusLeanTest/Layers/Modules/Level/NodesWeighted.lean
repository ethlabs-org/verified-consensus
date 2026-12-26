module
public import ConsensusLeanTest.Layers.Modules.Level.Nodes
public import ConsensusLeanTest.Layers.Modules.Feature.Weights

@[expose] public section

/-! # Goldilocks with nodes, weights, and a lock lifetime of its own -/

namespace Consensus.Layers.Modules.NodesWeighted

/-- The code of `Level/Nodes`, but it counts by weight and drops a lock after `l` slots. -/
noncomputable def code {V B : Type} [PartialOrder B] (weight : Nat → V → Nat) (k l : Nat) :
    Node.Code V B :=
  { (Nodes.code k : Node.Code V B) with size := weigh weight, life := l }

/-- **The claims.** -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (weight : Nat → V → Nat) (k l : Nat), 2 ≤ l → l ≤ k →
  Meets (Node.system (code (B := B) weight k l)) (Node.terms (code weight k l))

end Consensus.Layers.Modules.NodesWeighted
end
