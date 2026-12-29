module
public import ConsensusLeanLayers.Combined.TodayEpbsQuick
public import ConsensusLeanLayers.Optimistic.Backed

@[expose] public section

/-! # Today's ePBS on paper for any quorum rule

`Combined/TodayEpbsQuick` for any quorum rule, as `Optimistic/Backed` does it. All claims about its
runs hold for these too (`BackedRuns.toRuns` in `Check/Backed`). -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs

variable {V B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop}

/-- **A run of the level for any quorum rule.** -/
structure BackedRuns (k c : Nat) (committee : Nat → Set V) (slot rank : B → Nat)
    (r : Run V (Place onPayload)) (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (enough : Place onPayload → Set V → Prop)
    (q : Quick V (Place onPayload)) : Prop where
  ranks : rank.Injective
  chain : r.Follows (protocol slot rank k c committee (fun v t => (K v t).limits f) r P q)
  placed : Placed slot r f justified
  /-- An awake node forgets no vote of a payload committee until it has voted in the next slot. -/
  keeps : ∀ s d', d' ≤ 5 → ∀ v ∈ r.up s d', ∀ d ≤ d', P v s d ⊆ P v s d'
  finality : f.Rules enough
  /-- Nothing is decided without a vote. -/
  needs : ∀ T, ¬ enough T ∅
  tied : Backed f justified K
    (q.signs (protocol slot rank k c committee (fun v t => (K v t).limits f) r P q) r) r enough
  quick : let size := fun (_ : Nat) (A : Set V) => A.ncard
    q.Rule (Today.locks size committee k c) (fun v t => (K v t).limits f) (fresh k c) size
      committee (votes slot rank (fun v t => (K v t).limits f) r P) r
  timed : Optimistic.BackedTimed committee
    (protocol slot rank k c committee (fun v t => (K v t).limits f) r P q) q r f justified K enough
  /-- A vote that a node has when it confirms early fits its slot, as in `Runs.fits`. -/
  fits : ∀ v s, ∀ w ∈ q.all v s, ∀ x X, (x, X) ∈ w.votes.all →
    (∃ u t, X ∈ r.has u t) → X.Fits slot s

end Consensus.Layers.TodayEpbsQuick
end
