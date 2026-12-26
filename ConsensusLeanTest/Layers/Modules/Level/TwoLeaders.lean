module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with up to two proposers in a slot -/

namespace Consensus.Layers.Modules.TwoLeaders

variable {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat)

/-- The design of the chain, as with one proposer. -/
def design : Design V B := .plain (slow k)

/-- **The claims**, with progress in slots that have one proposer. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat), 2 ≤ k →
  let D : Design V B := design k
  let calm := recovering D (2 * k - 2)
  Offers D (CoLed.chain (D := D)) calm (CoLed.Due calm) (fun _ => True) k k

end Consensus.Layers.Modules.TwoLeaders
end
