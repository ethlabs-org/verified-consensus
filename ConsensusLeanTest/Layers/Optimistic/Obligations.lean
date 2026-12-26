module
public import ConsensusLeanTest.Layers.Chain.Guide
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Optimistic.Level

@[expose] public section

/-! # Why optimistic confirmation is sound, and what it does

First come the laws of three quarters, which are about counting only. Then what they give on a run,
and last the examples. All of it is proved in `Check/QuickVotes`, `QuickRuns` and `QuickSame`. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed

/-- Fewer than half of the committee voted twice, as far as these votes show. -/
def FewTwice {V B : Type} (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat)
    (S : Votes V B) : Prop :=
  2 * size s (votedTwice S ∩ committee s) < size s (committee s)

/-! ## Why three quarters are enough -/

/-- **Blocks that three quarters back are on one chain**, also if they were counted at different
nodes, if fewer than half voted twice: the two sets share half of the committee, so somebody in both
voted only once. `S` holds the votes of both looks. -/
def ThreeQuartersMeet : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S S' : Look V B) (C C' : B),
    Counts size → Tree B → FewTwice size committee s (S.resolved ∪ S'.resolved) →
      ThreeQuarters size committee s S C → ThreeQuarters size committee s S' C' → OneChain C C'

/-- **Today's walk passes such a block**, from any start at or below it, once the node has all these
votes, or for each of them two others of the same validator. Who voted twice counts for all blocks,
so the block still has three quarters. A block against it has at most one quarter of single votes,
and this one more than a quarter. -/
def WalkPassesThem : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (committee : Nat → Set V) (rank : B → Nat) (cross stop : Set B)
  (s : Nat) (S : Look V B) (X C H : B), let w := byScore size rank cross stop s S
    S.resolved ⊆ S.all → Counts size → Tree B → cross.Finite → X ≤ C →
      heard S.all ⊆ committee s → FewTwice size committee s S.all →
        3 * size s (committee s) ≤
          4 * size s ((votedTwice S.all ∪ support S.resolved S.all C) ∩ committee s) →
          (∀ D, X < D → D ≤ C → D ∈ cross) → Relation.ReflTransGen w.Step X H →
            w.children H = ∅ → C ≤ H

/-- **No smaller share will do**: with one vote fewer, two blocks against each other can both have
it. -/
def ThreeQuartersTight : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B)
  (_ : OrderBot B) (S : Look V B) (C C' : B), Tree B ∧ ¬ OneChain C C' ∧ S.resolved = S.all ∧
    2 * (votedTwice S.all).ncard < Nat.card V ∧
      3 * Nat.card V ≤ 4 * ((backers S C).ncard + 1) ∧
        3 * Nat.card V ≤ 4 * ((backers S C').ncard + 1)

/-! ## What this gives on a run -/

section
variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **All optimistic locks of a slot are on one chain**, of all nodes, and one of the voters is
behind each of them. This is what the laws of locks need of them, in place of a result. -/
structure Quick.Sound (q : Quick V B) (r : Run V B) (s : Nat) : Prop where
  one : ∀ v w, ∀ L ∈ q v s 2, ∀ M ∈ q w s 2, OneChain L.block M.block
  voted : ∀ v, ∀ L ∈ q v s 2, ∃ x ∈ r.voters s, L.block ≤ r.vote s x

end

/-- It holds in every slot in which fewer than half of the committee are faulty: others that are no
voters. -/
def QuickSound : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (last : Nat → Set (Lock B) → Nat) (fits : V → Nat → B → Prop)
  (c : Count V B) (Λ Λ₀ : Locks V B) (q : Quick V B) (b : Ballot V B) (r : Run V B),
    Counts size → r.Follows (c.withQuick Λ Λ₀ q b) →
      q.Rule Λ Λ₀ size committee last fits b r →
        ∀ s, 2 * size s (r.others s \ r.voters s) < size s (committee s) → Quick.Sound q r s

/-- A slot on time is such a slot, since voters outnumber the others and both are members. -/
def OnTimeFew : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B) (r : Run V B)
  (committee : Nat → Set V), Counts P.size → (∀ s, r.voters s ∪ r.others s ⊆ committee s) →
    ∀ s, r.OnTime P.toCount s →
      2 * P.size s (r.others s \ r.voters s) < P.size s (committee s)

/-- **Without optimistic locks nothing changes**: the level is then `Combined.Today`. So the feature
restates no part of it. -/
def NoneIsToday : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat)
  (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (Φ : V → Nat → Limits B)
  (dom : V → Nat → Set B), Tree B →
    let P := goldilocks k c committee rank Φ dom fun _ _ _ => ∅
    let P' := Today.goldilocks k c committee rank Φ dom
    ∀ v s, P.holds r v s \ {⊥} = P'.holds r v s \ {⊥} ∧
      P.vetoes r v s \ {⊥} = P'.vetoes r v s \ {⊥} ∧
        ∀ S, P.binds r v s S \ {⊥} = P'.binds r v s S \ {⊥}

/-! ## The examples -/

/-- **The count of the same slot can stop below the block.** There is a run from a good start with
few others in which, in some slot,
* a node shows a block early;
* no node confirms this block when it counts the slot;
* some voter of the slot voted for a block against it;
* all voters of the next slot vote for it, and all nodes confirm it then. -/
def CountStopsBelow : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
    2 ≤ k ∧ Runs k c committee rank r f justified K honest q ∧ Today.FewOthers committee r ∧
      (∀ i, r.Good P.toCount i) ∧ ∃ s v C, v ∈ r.awake s ∧ q.Shows v s C ∧
        (∀ w ∈ r.awake s, ¬ r.Confirms P w s C) ∧
        (∃ x ∈ r.voters s, ¬ OneChain C (r.vote s x)) ∧
        (r.outcome P).AllVoteFor (s + 1) C ∧ ∀ w ∈ r.awake (s + 1), r.Confirms P w (s + 1) C

/-- **The lock matters**, two slots later. In the next slot a node still has the votes on which the
lock rests, and they lead its walk to the block anyway. But let the votes of that next slot be lost.
There is a run with few others in which a node then votes for the block because of its optimistic
lock only: from its other locks the walk ends against the block. -/
def LockMatters : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
    2 ≤ k ∧ Runs k c committee rank r f justified K honest q ∧ Today.FewOthers committee r ∧
      ∃ s, (∀ i ≤ s, r.Good P.toCount i) ∧ ∃ v ∈ r.voters (s + 2), ∃ L ∈ q v s 2,
        L.block ≤ r.vote (s + 2) v ∧
          let S := r.view P.ballot v (s + 1)
          ∀ H ∈ P.heads v (s + 1) {X ∈ P.binds r v (s + 1) S | ¬ L.block ≤ X} S,
            ¬ OneChain H L.block

end Consensus.Layers.Optimistic
end
