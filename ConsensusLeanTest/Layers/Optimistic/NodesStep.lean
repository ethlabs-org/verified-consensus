module
public import ConsensusLeanTest.Layers.Chain.Outcomes
public import ConsensusLeanTest.Layers.Optimistic.NodesLevel

@[expose] public section

/-! # The step from nodes to paper, with optimistic confirmation

As `Combined/TodayCallsStep`, with the early confirmations that are read off the calls. -/

namespace Consensus.Layers.Optimistic

open Chain Finality TodayCalls

/-- **The step** (proved in `Check/NodesPaper`): the run of the chain (`Run.paper`), with the early
confirmations of the nodes, is a run of today's Goldilocks with optimistic confirmation on paper. It
has the same outcome, and knows what the nodes know, a delay later at most. -/
def QuickNodesRun : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat)
  (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
  (finals : V → Nat → Set (Nat × B)),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → Assumed r committee finals →
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        let P := goldilocks k c committee x.rank (fun v t => (r.knows v t).limits x.record)
          r.paper.domain (writes r)
        Runs k c committee x.rank r.paper x.record x.justified r.knows r.honest (writes r) ∧
          (outcome r).Refines ((writes r).outcome P r.paper) ∧
            ∀ v t, (r.state v t).known.chains ⊆ r.paper.has v (t + 1)

end Consensus.Layers.Optimistic
end
