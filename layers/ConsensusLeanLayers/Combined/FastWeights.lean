module
public import ConsensusLeanLayers.Plain.Text
public import ConsensusLeanLayers.Chain.Weight
public import ConsensusLeanLayers.Chain.Combine
public import ConsensusLeanLayers.FastLocks.Rule
public import ConsensusLeanLayers.Paper.OneProposal
public import ConsensusLeanLayers.Paper.SlowLocks

@[expose] public section

/-! # The paper level with fast locks and weights -/

namespace Consensus.Layers.FastWeights

open Chain Plain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** Half of the committee is by weight too. -/
noncomputable def goldilocks (k c : Nat) (w : Nat → V → Nat) (committee : Nat → Set V) :
    Parts V B :=
  let size := fun s => weight (w s)
  let locks := (slowLocks k).and (fastLocks size committee fun j _ => j + c)
  ⟨size, locks, oneProposal⟩

/-- **What is claimed**: the same as with fast locks and one vote each. -/
def Claims (k c : Nat) : Prop := ∀ (w : Nat → V → Nat) (committee : Nat → Set V) (r : Run V B),
  let P := goldilocks V B k c w committee
  r.Follows P → (r.outcome P).Guarantees k k (recovers := False)
    (outages := ∀ s, 2 * P.size s (r.others s) < P.size s (committee s))

end Consensus.Layers.FastWeights
end
