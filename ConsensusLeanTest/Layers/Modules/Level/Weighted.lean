module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Weights
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with weights -/

namespace Consensus.Layers.Modules.Weighted

variable {V B : Type} [PartialOrder B] [OrderBot B] (weight : Nat → V → Nat) (k : Nat)

/-- The design. -/
def design : Design V B := .simple (weigh weight) (slow k)

/-- **The claims**, as without weights. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (weight : Nat → V → Nat) (k : Nat), 2 ≤ k →
  let D : Design V B := design weight k
  let calm := recovering D (2 * k - 2)
  Offers D (Led.chain (D := D)) calm (Led.Due calm) (fun _ => True) k k

end Consensus.Layers.Modules.Weighted
end
