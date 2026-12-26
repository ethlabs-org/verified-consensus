module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Weights
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with fast locks and weights -/

namespace Consensus.Layers.Modules.FastWeighted

variable {V B : Type} [PartialOrder B] [OrderBot B] (weight : Nat → V → Nat)
  (committee : Nat → Set V) (k c : Nat)

/-- The design. Half of the committee is half of its weight. -/
def design : Design V B := 
  .simple (weigh weight) ((slow k).and (fast (weigh weight) committee c))

/-- **The claims**, as with fast locks alone. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (weight : Nat → V → Nat) (committee : Nat → Set V) (k c : Nat), 2 ≤ c → c ≤ k →
  let D : Design V B := design weight committee k c
  Offers D (Led.chain (D := D)) (fromStart D) (Led.Due (fromStart D))
    (FewOthers (weigh weight) committee) k k

end Consensus.Layers.Modules.FastWeighted
end
