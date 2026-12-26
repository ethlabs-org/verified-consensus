module
public import ConsensusLeanTest.Layers.Chain.Guide
public import ConsensusLeanTest.Layers.Chain.Laws
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Still to be proved for walks

For any way of counting, and for any blocks that a walk may cross or stop at. -/

namespace Consensus.Layers.Chain

/-- **The simple head is the end of a walk.** -/
def SimpleIsWalk : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (rank : B → Nat) (locks : Set B) (s : Nat) (S : Look V B) (H : B),
    S.resolved ⊆ S.all → Counts size → Tree B → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) →
      locks.Finite → (∀ X ∈ locks, ∀ Y ∈ locks, OneChain X Y) →
        (IsHead size locks s S H ↔ (bySupport size rank s S).IsEnd (insert ⊥ locks) H)

/-- **A walk passes every block that a majority of single votes supports**, if it may cross all
blocks below it: its children count more than all others, also when those who voted twice count for
all. This is the reason why a walk has a reading. -/
def WalkPasses : Prop := ∀ (V B : Type) [PartialOrder B] (size : Nat → Set V → Nat) (rank : B → Nat)
  (cross stop : Set B) (s : Nat) (S : Look V B) (X C H : B),
    let w := byScore size rank cross stop s S
    S.resolved ⊆ S.all → Counts size → Tree B → cross.Finite → X ≤ C →
      Majority size s S.resolved S.all C →
      (∀ D, X < D → D ≤ C → D ∈ cross) → Relation.ReflTransGen w.Step X H → w.children H = ∅ →
        Relation.ReflTransGen w.Step X C ∧ Relation.ReflTransGen w.Step C H

/-- **Two walks meet**, if they start at or below a block `C` that a majority of single votes
supports, and from `C` on the votes count the same. The second may cross only what the first may,
but all of this up to the first one's end, and both may stop at what they may cross. The last
premise is about blocks for which enough votes count. -/
def WalksMeet : Prop := ∀ (V B : Type) [PartialOrder B] (size : Nat → Set V → Nat) (rank : B → Nat)
  (cross cross' stop stop' : Set B) (s : Nat) (S S' : Look V B) (X X' C H H' : B),
    let w := byScore size rank cross stop s S
    let w' := byScore size rank cross' stop' s S'
    S.resolved ⊆ S.all → S'.resolved ⊆ S'.all → Alike {D | C ≤ D} S S' →
      Counts size → Tree B → cross.Finite → cross'.Finite → X ≤ C → X' ≤ C →
      Majority size s S.resolved S.all C → (∀ D, X < D → D ≤ C → D ∈ cross) →
        (∀ D, X' < D → D ≤ C → D ∈ cross') → C ∈ stop → C ∈ stop' →
          (∀ D, C < D → w.counts D → (D ∈ cross' → D ∈ cross) ∧ (D ∈ cross → D ≤ H → D ∈ cross') ∧
            (D ∈ cross → D ∈ stop) ∧ (D ∈ cross' → D ∈ stop')) →
            Relation.ReflTransGen w.Step X H → w.children H = ∅ →
              Relation.ReflTransGen w'.Step X' H' → w'.children H' = ∅ → H = H'

/-- **A walk has an end, and it is a block where it may stop**, if the walk may cross finitely many
blocks, and below each of them there is a way on to a block where it may stop. -/
def WalkEnds : Prop := ∀ (B : Type) [PartialOrder B] (w : Guide B) (X : B), w.cross.Finite →
  w.rank.Injective → X ∈ w.cross → (∀ D ∈ w.cross, ∃ W ∈ w.stop, D ≤ W ∧ ∀ E, D ≤ E → E ≤ W →
    E ∈ w.cross) → ∃ H, Relation.ReflTransGen w.Step X H ∧ w.children H = ∅ ∧
      H ∈ w.stop ∧ H ∈ w.cross

/-- **What no longer holds**: that two blocks which count as heads are on one chain. -/
def TwoCandidates : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (S : Look V B) (C D : B), S.resolved = S.all ∧ ¬ OneChain C D ∧
    (heard S.all).ncard < 2 * score (fun _ A => A.ncard) 0 S C ∧
      (heard S.all).ncard < 2 * score (fun _ A => A.ncard) 0 S D

/-- **Why agreement needs a premise.** With the same votes, one for each of two blocks and one
validator that voted for both, two walks end at different heads if each may cross only one of the
blocks. -/
def LimitsSplit : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (S : Look V B) (rank : B → Nat) (cross cross' : Set B) (H H' : B), S.resolved = S.all ∧ H ≠ H' ∧
    (byScore (fun _ A => A.ncard) rank cross Set.univ 0 S).IsEnd {⊥} H ∧
      (byScore (fun _ A => A.ncard) rank cross' Set.univ 0 S).IsEnd {⊥} H'

end Consensus.Layers.Chain
end
