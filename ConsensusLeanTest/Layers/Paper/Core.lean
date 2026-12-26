module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level in the core

The same protocol as `Paper.goldilocks`, for levels that build on it and need what the short text
leaves out. -/

namespace Consensus.Layers.Paper

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: votes are counted by number, locks are slow, and a slot has one proposer. -/
noncomputable def inCore (k : Nat) : Parts V B :=
  simple (fun _ A => A.ncard) { writes := slowLocks k } oneProposal

/-- What is claimed, on every run of the core. -/
def CoreClaims (k : Nat) : Prop := ∀ r : Run V B, r.Follows (inCore V B k) →
  (r.outcome (inCore V B k)).Guarantees k k

end Consensus.Layers.Paper
end
