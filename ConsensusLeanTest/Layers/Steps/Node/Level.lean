module
public import ConsensusLeanTest.Layers.Steps.Node.Network
public import ConsensusLeanTest.Layers.Steps.Node.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Goldilocks with slow locks, as nodes run it

Nodes with a state, messages and steps, as in `Node.Machine`. Still ideal: a fixed validator set,
one vote each, a given committee and proposer, blocks that everybody knows, and clocks that agree.
Left out: finality, fast locks, and confirmation before the end of a slot. -/

namespace Consensus.Layers.Steps.Node

open Chain

variable (V B : Type) [SemilatticeInf B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k : Nat) : Parts V B :=
  ⟨fun _ A => A.ncard, slowKeeper k, oneProposal⟩

/-- **What is claimed** on every run that follows the rules: what nodes confirm is safe, live, and
survives an outage of fewer than `k` slots. -/
def Claims (k : Nat) : Prop := ∀ r : Run (goldilocks V B k), r.Follows →
  (∀ g, r.outcome.Safe k g) ∧ (∀ g, r.outcome.Live k g) ∧ r.outcome.Survives k k

end Consensus.Layers.Steps.Node
end
