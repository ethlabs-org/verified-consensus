module
public import ConsensusLeanTest.Layers.Combined.Today

@[expose] public section

/-! # Still to be proved for today's Goldilocks on paper

The claims need nothing new: see `TodayGlue`. What is new is that all features can act in one
run. -/

namespace Consensus.Layers.Today

open Chain Finality Framed

/-- **The rules do not exclude each other.** There is a run with an outage before which a block was
confirmed, with few others and fewer than a third of offenders, in which
* a slot has a single proposer, and its new block is confirmed;
* a block beyond genesis is finalized;
* two nodes have different limits when they vote in one slot;
* without a majority a node has no result, and it still confirms its finalized block;
* a node gives up a fast lock;
* a voter's head is a block for which enough votes count only because one validator voted
  twice. -/
def AllAct : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    let Λ := (locks (fun _ A => A.ncard) committee k c).within fun v t => (K v t).limits f
    Runs k c committee rank r f justified K honest ∧ (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) ∧
      FewOthers committee r ∧ 3 * {v | f.Offends v}.ncard < Nat.card V ∧
      (∃ m e s, (r.outcome P).Outage k k m e ∧ (∀ i ≥ e, r.Good P.toCount i) ∧ s + k + 2 ≤ m ∧
        ∃ p Q, r.OnlyLeader s p Q ∧ ∃ v ∈ r.awake (s + 1), Q.block ≠ ⊥ ∧
          r.Confirms P v (s + 1) Q.block) ∧
      (∃ v t, ∃ b ∈ (K v t).chains, ∃ h T, T ≠ ⊥ ∧ f.final b = some (h, T)) ∧
      (∃ s, ∃ v ∈ r.awake s, ∃ w ∈ r.awake s,
        (K v (4 * s + 5)).limits f ≠ (K w (4 * s + 5)).limits f) ∧
      (∃ s, ∃ v ∈ r.awake s, let R := (K v (4 * s + 6)).root
        r.result v s = none ∧ R ≠ ⊥ ∧ r.Confirms P v s R) ∧
      (∃ s, ∃ v ∈ r.awake s, ∃ L ∈ Λ.held v (r.diary P.ballot v) s, L.kind = "fast" ∧
        (givingUp P.size committee s (r.used P.ballot v s) L).block ≠ L.block) ∧
      ∃ s, ∃ v ∈ r.voters (s + 1), ∃ H, let S := r.view P.ballot v s
        r.Head P v s S H ∧ r.vote (s + 1) v = H ∧ (∃ x, votedTwice S.all = {x}) ∧
          P.size s (heard S.all) < 2 * score P.size s S H ∧
          ¬ Majority P.size s S.resolved S.all H ∧ H ∉ r.locks P v (s + 1) ∧
          H ≠ (K v (4 * s + 5)).root

/-- **The limits act too.** There is another run, in which the network was split and two blocks got
locks. Finality then rules out one of them, and
* a block beyond genesis is finalized;
* two nodes have different limits when they vote in one slot;
* a node moves a lock back because of its limits, although nobody opposes the lock;
* the walk of a node goes on to a block without a majority, because it may not stop before;
* from the next slot on all nodes confirm the same new block. -/
def LimitsAct : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (k c : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V),
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    let Λ := (locks (fun _ A => A.ncard) committee k c).within fun v t => (K v t).limits f
    Runs k c committee rank r f justified K honest ∧ FewOthers committee r ∧
      3 * {v | f.Offends v}.ncard < Nat.card V ∧ ∃ s, ∃ v ∈ r.voters (s + 1),
      (∃ b ∈ (K v (4 * s + 5)).chains, ∃ h T, T ≠ ⊥ ∧ f.final b = some (h, T)) ∧
      (∃ w ∈ r.awake s, (K v (4 * s + 5)).limits f ≠ (K w (4 * s + 5)).limits f) ∧
      (∃ L ∈ Λ.held v (r.diary P.ballot v) s,
        givingUp P.size committee s (r.used P.ballot v s) L = L ∧
          (Λ.moves v s (r.used P.ballot v s) L).block ≠ L.block) ∧
      (∃ H, r.Head P v s (r.view P.ballot v s) H ∧ H ≤ r.vote (s + 1) v ∧
        ¬ Majority P.size s (r.view P.ballot v s).resolved (r.view P.ballot v s).all H ∧
          H ∉ r.locks P v (s + 1) ∧ H ≠ (K v (4 * s + 5)).root) ∧
      ∃ C ≠ ⊥, ∀ s' > s, r.Good P.toCount s' ∧ ∀ w ∈ r.awake s', r.Confirms P w s' C

end Consensus.Layers.Today
end
