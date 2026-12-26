module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Lifetime
public import ConsensusLeanTest.Layers.Modules.Feature.Weights
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with weights, a lock lifetime of its own and two proposers -/

namespace Consensus.Layers.Modules.Full

variable {V B : Type} [PartialOrder B] [OrderBot B] (weight : Nat → V → Nat) (k l : Nat)

/-- The design. Locks last `l` slots. -/
def design : Design V B := .simple (weigh weight) ((slow k).upTo l)

/-- **The claims**: safety from the start and after an outage, progress in slots with one proposer,
and survival of outages of less than `l` slots. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (weight : Nat → V → Nat) (k l : Nat), 2 ≤ l → l ≤ k →
  let D : Design V B := design weight k l
  let calm := recovering D (k + l - 2)
  Offers D (CoLed.chain (D := D)) calm (CoLed.Due calm) (fun _ => True) k l

end Consensus.Layers.Modules.Full
end
