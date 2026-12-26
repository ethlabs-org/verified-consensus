module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Chain.Weight
public import ConsensusLeanTest.Layers.Steps.FastLocks.Rule
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Rule
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Ballot

@[expose] public section

/-! # The paper level with weights, short locks, fast locks and two proposers -/

namespace Consensus.Layers.Steps.Full

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k l c : Nat) (w : Nat → V → Nat) (committee : Nat → Set V) :
    Parts V B :=
  let size := fun s => weight (w s)
  ⟨size, withFast size committee c (shortLocks k l), twoProposals⟩

/-- **What is claimed**, for `l ≤ k` and `c ≤ k`: as with fast locks. An outage may last until slot
`m + l`, since only slow locks last through it. -/
def Claims (k l c : Nat) : Prop :=
  ∀ (w : Nat → V → Nat) (committee : Nat → Set V) (r : Run V B),
    let P := goldilocks V B k l c w committee
    r.Follows P → r.HasHeads P ∧ (r.outcome P).Safe l 0 ∧ (r.outcome P).Live l 0 ∧
      ((∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → (r.outcome P).Survives k l)

end Consensus.Layers.Steps.Full
end
