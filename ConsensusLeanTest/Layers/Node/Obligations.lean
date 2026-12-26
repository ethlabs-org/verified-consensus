module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Chain.Outcomes
public import ConsensusLeanTest.Layers.Node.Step

@[expose] public section

/-! # Still to be proved for the step from nodes with messages to nodes that restart

Shown once, for any way of counting, locking and proposing. Nothing here depends on what the locks
are. -/

namespace Consensus.Layers.Node

open Chain

/-- **A run of the nodes is a run in slots.** -/
def NodesFollow : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run P), Counts P.size → Balloting P.ballot →
    (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → r.Follows → r.slots.Follows

/-- **The outcome is the same**, and a good slot of the network is a good slot of the chain. -/
def OutcomesAgree : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run P), Balloting P.ballot → r.Follows → r.outcome.Refines r.slots.outcome

end Consensus.Layers.Node
end
