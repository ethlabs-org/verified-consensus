module
public import ConsensusLeanTest.Layers.Modules.Node.Run

@[expose] public section

/-! # Goldilocks with nodes: the available chain

The program of `Node/Program`, where every validator counts once and the locks are slow ones: a node
keeps `k` results, locks on the highest block below all of them, and drops the lock after `k`
slots. -/

namespace Consensus.Layers.Modules.Nodes

variable {V B : Type} [PartialOrder B]

/-- The highest block below the results of the `k` slots up to `j`. -/
noncomputable def slowLock (k : Nat) (result : Nat → Option B) (j : Nat) : Option B :=
  if k ≤ j + 1 then
    Node.highest fun X => ∀ i, j < i + k → i ≤ j → ∃ R, result i = some R ∧ X ≤ R
  else none

/-- The code. -/
noncomputable def code (k : Nat) : Node.Code V B where
  size _ := Set.ncard
  keep := k
  lock := slowLock k
  life := k

/-- **The claims.** -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  Meets (Node.system (code (V := V) (B := B) k)) (Node.terms (code k))

end Consensus.Layers.Modules.Nodes
end
