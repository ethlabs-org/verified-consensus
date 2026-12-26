module
public import ConsensusLeanTest.Layers.Chain.Contracts
public import ConsensusLeanTest.Layers.Chain.Reading
public import ConsensusLeanTest.Layers.Walk.Level

@[expose] public section

/-! # Still to be proved for walks

For any way of counting, and for any locks and ballot. -/

namespace Consensus.Layers.Walk

open Chain

/-- **The simple head is the end of a walk.** -/
def SimpleIsWalk : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (rank : B → Nat) (locks : Set B) (s : Nat) (votes : Votes V B) (H : B),
    Counts size → Tree B → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → locks.Finite →
      (∀ X ∈ locks, ∀ Y ∈ locks, OneChain X Y) →
        (IsHead size locks s votes H ↔ (bySupport size rank s votes).IsEnd (insert ⊥ locks) H)

/-- **A walk passes every block that a majority of single votes supports**, if it may cross all
blocks below it: its children count more than all others, also when those who voted twice count for
all. This is the reason why a walk has a reading. -/
def WalkPasses : Prop := ∀ (V B : Type) [PartialOrder B] (size : Nat → Set V → Nat) (rank : B → Nat)
  (cross stop : Set B) (s : Nat) (votes : Votes V B) (X C H : B),
    let w := byScore size rank cross stop s votes
    Counts size → Tree B → cross.Finite → X ≤ C → Majority size s votes votes C →
      (∀ D, X < D → D ≤ C → D ∈ cross) → Relation.ReflTransGen w.Step X H → w.children H = ∅ →
        Relation.ReflTransGen w.Step X C ∧ Relation.ReflTransGen w.Step C H

/-- **Two walks with the same votes meet**, if they start at or below a block `C` that a majority of
single votes supports, and from `C` on both may cross the same blocks and stop at them. The last
premise is about blocks for which enough votes count. -/
def WalksMeet : Prop := ∀ (V B : Type) [PartialOrder B] (size : Nat → Set V → Nat) (rank : B → Nat)
  (cross cross' stop stop' : Set B) (s : Nat) (votes : Votes V B) (X X' C H H' : B),
    let w := byScore size rank cross stop s votes
    let w' := byScore size rank cross' stop' s votes
    Counts size → Tree B → cross.Finite → cross'.Finite → X ≤ C → X' ≤ C →
      Majority size s votes votes C → (∀ D, X < D → D ≤ C → D ∈ cross) →
        (∀ D, X' < D → D ≤ C → D ∈ cross') → C ∈ stop → C ∈ stop' →
          (∀ D, C < D → w.counts D → (D ∈ cross ↔ D ∈ cross') ∧ (D ∈ cross → D ∈ stop) ∧
            (D ∈ cross' → D ∈ stop')) →
            Relation.ReflTransGen w.Step X H → w.children H = ∅ →
              Relation.ReflTransGen w'.Step X' H' → w'.children H' = ∅ → H = H'

/-- **A walk has an end, and it is a block where it may stop**, if the walk may cross finitely many
blocks, and below each of them there is a way on to a block where it may stop. -/
def WalkEnds : Prop := ∀ (B : Type) [PartialOrder B] (w : Guide B) (X : B), w.cross.Finite →
  w.rank.Injective → X ∈ w.cross → (∀ D ∈ w.cross, ∃ W ∈ w.stop, D ≤ W ∧ ∀ E, D ≤ E → E ≤ W →
    E ∈ w.cross) → ∃ H, Relation.ReflTransGen w.Step X H ∧ w.children H = ∅ ∧
      H ∈ w.stop ∧ H ∈ w.cross

/-- **The walk of the level has a reading**, in which nothing sets results and heads apart, and
heads agree. -/
def WalkReads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (known : V → Nat → Set B) (locks : V → (Nat → Note V B) → Nat → Set B)
  (b : Ballot V B) (r : Run V B), let P : Parts V B := ⟨byWalk size rank known, locks, b⟩
    Counts size → Knows r known → r.Follows P →
      ∃ q : r.Reading P, q.Plain ∧ ∀ s, q.HeadsAgree s

/-- **What no longer holds**: that two blocks which count as heads are on one chain. -/
def TwoCandidates : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (votes : Votes V B) (C D : B), ¬ OneChain C D ∧
    (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 votes C ∧
      (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 votes D

/-- **Why agreement needs a premise.** With the same votes, one for each of two blocks and one
validator that voted for both, two walks end at different heads if each may cross only one of the
blocks. -/
def LimitsSplit : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (votes : Votes V B) (rank : B → Nat) (cross cross' : Set B) (H H' : B), H ≠ H' ∧
    (byScore (fun _ A => A.ncard) rank cross Set.univ 0 votes).IsEnd {⊥} H ∧
      (byScore (fun _ A => A.ncard) rank cross' Set.univ 0 votes).IsEnd {⊥} H'

end Consensus.Layers.Walk
end
