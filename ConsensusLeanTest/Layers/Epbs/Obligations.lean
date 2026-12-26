module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Epbs.Level

@[expose] public section

/-! # Still to be proved for ePBS -/

namespace Consensus.Layers.Epbs

open Chain

/-- The ballot meets its contract. Voters go along with the proposer if they have the same
payloads. -/
def PayloadBallot : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop)
  (has : Nat → V → Set B), Balloting (payloadBallot (onPayload := onPayload) has) ∧
    ∀ s, SamePayloads has s → (payloadBallot (onPayload := onPayload) has).Smooth s

/-- Payloads that are revealed in time get in. -/
def PayloadsGetIn : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (onPayload : B → Prop) (k : Nat) (has : Nat → V → Set B) (r : Run V (Place onPayload))
  (q : r.Reading (goldilocks k has)), q.Plain → r.Follows (goldilocks k has) →
    r.Counted (goldilocks k has) → r.Resting (goldilocks k has) → r.Rooted (goldilocks k has) k →
      PayloadIn r k has

end Consensus.Layers.Epbs
end
