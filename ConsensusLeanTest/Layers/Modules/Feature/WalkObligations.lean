module
public import ConsensusLeanTest.Layers.Modules.Feature.Walk
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What has to be proved about the walk -/

namespace Consensus.Layers.Modules.Walk

/-- **The walk passes every block with a majority** that lies above its start, also if validators
that voted twice count for no block. So the walk has a reading. -/
def Passes : Prop := ∀ (V B : Type) [PartialOrder B] (rank : B → Nat) (size : Set V → Nat),
  Measure size → (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) → (∀ X : B, {Y | Y ≤ X}.Finite) →
  ∀ (votes : Votes V B) (X C : B), X ≤ C → Majority size votes votes C →
    Relation.ReflTransGen (Step rank size votes) X C

/-- **The walk ends**, if at most half of the validators heard from voted twice. -/
def HeadExists : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (rank : B → Nat)
  (size : Nat → Set V → Nat) (ρ : LockRule V B) (l : Nat), (∀ s, Measure (size s)) →
  ρ.Backed l → ρ.Shrinks → ρ.Fits l → (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) →
  (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ r : Run V B, (∀ v j, r.locks v j = ρ r v j) → ∀ v s votes,
    2 * size s (doubles votes) ≤ size s (heard votes) → ∃ H, r.WalkHead rank size v s votes H

end Consensus.Layers.Modules.Walk
end
