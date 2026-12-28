module
public import ConsensusLeanLayers.Plain.Text
public import ConsensusLeanLayers.Chain.Weight
public import ConsensusLeanLayers.Paper.SlowLocks
public import ConsensusLeanLayers.ShortLocks.Rule
public import ConsensusLeanLayers.TwoProposers.Ballot

@[expose] public section

/-! # The paper level with weights, short locks and two proposers -/

namespace Consensus.Layers.Full

open Chain Plain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k l : Nat) (w : Nat → V → Nat) : Parts V B :=
  ⟨fun s => weight (w s), (slowLocks k).upTo l, twoProposals⟩

/-- **What is claimed**, for `l ≤ k`. An outage may last until slot `m + l`. -/
def Claims (k l : Nat) : Prop := ∀ (w : Nat → V → Nat) (r : Run V B),
  r.Follows (goldilocks V B k l w) → (r.outcome (goldilocks V B k l w)).Guarantees k l

end Consensus.Layers.Full
end
