module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Walk.Level

@[expose] public section

/-! # Still to be proved for the level with the walk

For any way of counting, and for any locks and ballot. -/

namespace Consensus.Layers.Walk

open Chain

/-- **The walk of the level has a reading**, in which nothing sets results and heads apart, and
heads agree. -/
def WalkReads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (known : V → Nat → Set B) (Λ : Locks V B) (b : Ballot V B) (r : Run V B),
    let P := (byWalk size rank known).with Λ b
    Counts size → Knows r b known → r.Follows P →
      ∃ q : r.Reading P, q.Plain ∧ ∀ s, q.HeadsAgree s

/-- **The walk of the level always has an end.** -/
def WalkHeads : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (rank : B → Nat) (known : V → Nat → Set B) (Λ : Locks V B)
  (b : Ballot V B) (r : Run V B), let P := (byWalk size rank known).with Λ b
    rank.Injective → Knows r b known → r.Together P → r.Resting P →
      (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, (r.outcome P).hasHead v s

end Consensus.Layers.Walk
end
