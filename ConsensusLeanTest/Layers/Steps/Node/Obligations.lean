module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Chain.Outcomes
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Node.Step
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks

@[expose] public section

/-! # Still to be proved for the step from nodes to the paper level

The first two are shown once, for any way of counting, locking and proposing. -/

namespace Consensus.Layers.Steps.Node

open Chain

/-- **A run of the nodes is a run of the chain**, whatever the parts are. -/
def NodesFollow : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (locks : (Nat → Note V B) → Nat → Set B) (r : Run P), Counts P.size → P.keeper.Keeps locks →
    (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → r.Follows → r.paper.Follows ⟨P.size, locks, P.ballot⟩

/-- **The outcome is the same**, and a good slot of the network is a good slot of the chain. -/
def OutcomesAgree : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (locks : (Nat → Note V B) → Nat → Set B) (r : Run P), P.keeper.Keeps locks → r.Follows →
    r.outcome.Refines (r.paper.outcome ⟨P.size, locks, P.ballot⟩)

/-- The keeper of slow locks keeps slow locks. -/
def SlowKept : Prop := ∀ (V B : Type) [SemilatticeInf B] [OrderBot B] (k : Nat),
  (slowKeeper (V := V) (B := B) k).Keeps (slowLocks k)

end Consensus.Layers.Steps.Node
end
