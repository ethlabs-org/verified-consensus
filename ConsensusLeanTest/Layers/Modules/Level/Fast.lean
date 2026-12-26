module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with slow and fast locks -/

namespace Consensus.Layers.Modules.WithFast

variable {V B : Type} [PartialOrder B] [OrderBot B] (committee : Nat → Set V) (k c : Nat)

/-- The design. -/
def design : Design V B := .plain ((slow k).and (fast (fun _ => Set.ncard) committee c))

/-- **The claims**, for runs in which all slots have been good; and survival of an outage of less
than `k` slots, if in every slot the others are fewer than half of the committee. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (committee : Nat → Set V) (k c : Nat), 2 ≤ c → c ≤ k →
  let D : Design V B := design committee k c
  Offers D (Led.chain (D := D)) (fromStart D) (Led.Due (fromStart D))
    (FewOthers (fun _ => Set.ncard) committee) k k

end Consensus.Layers.Modules.WithFast
end
