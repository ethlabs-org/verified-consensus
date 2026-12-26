module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Goldilocks with slow locks, as a paper would state it

The available chain of `Chain.Run`, with a fixed validator set and one vote each. Left out: how
nodes store and send messages, finality, fast locks, confirmation before the end of a slot, and
giving up a lock before it expires. -/

namespace Consensus.Layers.Steps.Paper

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: votes are counted by number, locks are slow, and a slot has one proposer. -/
noncomputable def goldilocks (k : Nat) : Parts V B := 
  simple (fun _ A => A.ncard) (slowLocks k) oneProposal

/-- **What is claimed**, on every run that follows the rules: there is always a head, and the output
is safe, live, and survives an outage of fewer than `k` slots. -/
def Claims (k : Nat) : Prop := ∀ r : Run V B, r.Follows (goldilocks V B k) →
  r.HasHeads (goldilocks V B k) ∧ (∀ g, (r.outcome (goldilocks V B k)).Safe k g) ∧
    (∀ g, (r.outcome (goldilocks V B k)).Live k g) ∧ (r.outcome (goldilocks V B k)).Survives k k

end Consensus.Layers.Steps.Paper
end
