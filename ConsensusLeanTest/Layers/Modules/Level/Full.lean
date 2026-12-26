module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Lifetime
public import ConsensusLeanTest.Layers.Modules.Feature.Weights
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with fast locks, weights, a lock lifetime of its own and two proposers -/

namespace Consensus.Layers.Modules.Full

variable {V B : Type} [PartialOrder B] [OrderBot B] (weight : Nat → V → Nat)
  (committee : Nat → Set V) (k l c : Nat)

/-- The design. Slow locks last `l` slots and fast ones `c`. -/
def design : Design V B :=
  ⟨weigh weight, ((slow k).upTo l).and (fast (weigh weight) committee c)⟩

/-- **The claims**, for runs in which all slots have been good; and survival of an outage of less
than `l` slots, if in every slot the others are fewer than half of the committee. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (weight : Nat → V → Nat) (committee : Nat → Set V) (k l c : Nat), 2 ≤ l → l ≤ k → 2 ≤ c → c ≤ k →
  let D : Design V B := design weight committee k l c
  Offers D (CoLed.chain (D := D)) (fromStart D) (CoLed.Due (fromStart D))
    (FewOthers (weigh weight) committee) k l

end Consensus.Layers.Modules.Full
end
