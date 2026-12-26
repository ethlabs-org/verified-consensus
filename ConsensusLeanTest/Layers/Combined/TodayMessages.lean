module
public import ConsensusLeanTest.Layers.Combined.TodayWalks

@[expose] public section

/-! # Today's Goldilocks on paper with a changing committee, all rules together

This level puts `TodaySteps` and `TodayWalks` together. Nodes learn of dynasties from blocks, count
each slot by the dynasty that they know, check their results under both neighbours, skip a slot
whose dynasty they learned too late, and walk twice if they miss a proposal.

**Good slots, in which dynasties spread in time, give all claims.** Nothing is asked of how far
nodes are apart, or by which dynasty a proposer counts. A slot is good if messages arrive within
one delay, the voters outweigh the others by each step that is in use, and what a node knows of
dynasties reaches the others within one delay too (`Spread`).

For progress a sole honest proposer is needed, as always, and one node that has counted the slot
before. If all nodes skip a slot, the next proposal can fail. -/

namespace Consensus.Layers.TodayMessages

open Chain Finality Framed ValidatorSet TodaySteps TodayWalks

variable {V B : Type} [PartialOrder B] [OrderBot B] (σ τ : Steps V)
  (high : V → (time : Nat) → Nat) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)

/-- **A run of the level.** `σ` are the steps that nodes know, by the blocks that they have, and `τ`
those that they use when they walk twice. Finality is as in `TodayWeights.Runs`. -/
structure Runs (sets : B → Set (V → Nat)) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) : Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks τ k c committee rank (fun v t => (K v t).limits f) r.domain 0)
  blocks : ByBlocks σ high
  walks : Twice σ τ k c committee rank (fun v t => (K v t).limits f) r
  finality : f.Rules (twoThirdsOfEach sets)
  tied : Tied f justified K
    ((goldilocks τ k c committee rank (fun v t => (K v t).limits f) r.domain 0).locked r) r honest
    (enough := twoThirdsOfEach sets)
  enough : ∀ T, (sets T).Nonempty → ∃ u ∈ sets T, 3 * weight u honestᶜ < 2 * weight u Set.univ

/-- **The outcome.** A slot is good if it is so by each step in use, and dynasties spread in it. -/
noncomputable def outcome (Φ : V → Nat → Limits B) (r : Run V B) : Outcome V B :=
  { TodaySteps.outcome τ k c committee rank Φ r.domain r with
    good := fun s => Under τ rank Φ r.domain r r.Good s ∧ Spread σ high r s
    onlyLeader := fun s p Q => r.OnlyLeader s p Q ∧ (τ.counters r s).Nonempty }

/-- **What is claimed**: safety, progress, survival of outages, and agreement of finality with the
output. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (σ τ : Steps V) (high : V → Nat → Nat) (sets : B → Set (V → Nat)) (committee : Nat → Set V)
    (rank : B → Nat) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B))
    (K : V → Nat → Known B) (honest : Set V),
      Runs σ τ high k c committee rank sets r f justified K honest →
        let Φ := fun v t => (K v t).limits f
        Guarantees f K (goldilocks τ k c committee rank Φ r.domain 0) r k
          (outages := FewOthers τ committee r) (frozen := True)
          (few := TodayWeights.Overlap f sets ∧ TodayWeights.FewOffend f sets)
          (o := outcome σ τ high k c committee rank Φ r)

/-! ## The level covers a real switch -/

/-- **A switch in the middle of a count.** There is a run in which every slot is good and nobody is
faulty, and in some slot `s`

* the step of the slot grows from `e` to `e + 1` after the proposer `p` has counted it and before
  the voter `w` does. A block arrived on whose chain the new dynasty starts earlier;
* `w` skips the slot, since it did not know the new dynasty at its start. Another node counts it;
* the votes of the slot are split, and the first walk of `w` misses the proposal. The second walk
  reaches it, and `w` votes for it;
* all nodes confirm the proposal in slot `s + 1`, and count this and all later slots by `e + 1`. -/
def SwitchCovered : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (σ τ : Steps V) (high : V → Nat → Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B)
  (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B),
    let Φ := fun v t => (K v t).limits f
    let P := goldilocks τ 2 2 committee rank Φ r.domain 0
    let o := outcome σ τ high 2 2 committee rank Φ r
    Runs σ τ high 2 2 committee rank (fun _ => {fun _ => 1}) r f justified K Set.univ ∧
    (∀ s, o.good s ∧ r.others s = ∅) ∧ ∃ s p w Q, o.onlyLeader s p Q ∧
      let e := σ.step p s (4 * s + 4)
      let Reach := Reaches τ 2 2 committee rank Φ r w s
      σ.step w s (4 * s + 3) = e ∧ σ.step w s (4 * s + 5) = e + 1 ∧
      w ∈ r.awake s ∧ w ∉ o.awake s ∧ (∃ x, x ∈ o.awake s) ∧
      ¬ Reach (e + 1) ∧ Reach e ∧ w ∈ r.voters (s + 1) ∧ r.vote (s + 1) w = Q.block ∧
      (∀ v, v ∈ o.awake (s + 1) ∧ r.Confirms P v (s + 1) Q.block) ∧
      ∀ s' > s, ∀ v, ∀ t ≥ 4 * s' + 3, σ.step v s' t = e + 1

end Consensus.Layers.TodayMessages
end
