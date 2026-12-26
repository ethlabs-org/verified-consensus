module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Walk.Rule
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Still to be proved for the walk

For any way of counting, and for any locks and ballot. -/

namespace Consensus.Layers.Steps.Walk

open Chain

/-- **The walk meets the contract of the simple rule**: it passes every block with a majority of
those that voted once, and nodes with the same votes of a good slot end at the same head. -/
def WalkChooses : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (known : V → Nat → Set B) (rank : B → Nat) (locks : V → (Nat → Note V B) → Nat → Set B)
  (b : Ballot V B) (r : Run V B), let P : Parts V B := ⟨byWalk size known rank, locks, b⟩
    Counts size → Knows r known → r.Counted P → r.Follows P →
      r.Chooses P ∧ r.Exact P ∧ ∀ s, r.Good size s → r.HeadsAgree P s

/-- The walk always ends. -/
def WalkEnds : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (known : V → Nat → Set B) (rank : B → Nat) (locks : (Nat → Note V B) → Nat → Set B)
  (b : Ballot V B) (r : Run V B) (life : Nat), (∀ v s, (known v s).Finite) → Locking locks life →
    r.HasHeads ⟨byWalk size known rank, fun _ => locks, b⟩

/-- **What no longer holds**: that two blocks which count as heads are on one chain. -/
def TwoCandidates : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (votes : Votes V B) (C D : B), ¬ OneChain C D ∧
    (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 votes C ∧
      (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 votes D

end Consensus.Layers.Steps.Walk
end
