module
public import ConsensusLeanLayers.Chain.Outcomes
public import ConsensusLeanLayers.Optimistic.Backed
public import ConsensusLeanLayers.Optimistic.NodesBacked

@[expose] public section

/-! # The step from nodes to paper, with optimistic confirmation

As `Combined/TodayCallsStep`, with the early confirmations that are read off the calls. -/

namespace Consensus.Layers.Optimistic

open Chain Finality TodayCalls

/-- **The step** (proved in `Check/NodesPaper`): the run of the chain (`Run.paper`), with the early
confirmations of the nodes, is a run of today's Goldilocks with optimistic confirmation on paper. It
has the same outcome, and knows what the nodes know, a delay later at most. This is for any quorum
rule (`NodesBacked`), so also for a fixed set. -/
def QuickNodesRun : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat)
  (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
  (finals : V → Nat → Set (Nat × B)) (honest : (time : Nat) → Set V) (enough : B → Set V → Prop),
    2 ≤ k → 2 ≤ c → x.Valid enough → r.Follows → Assumed r committee finals enough →
      NodesBacked r committee honest enough →
        let P := goldilocks k c committee x.rank (fun v t => (r.knows v t).limits x.record)
          r.paper.domain (writes r)
        BackedRuns k c committee x.rank r.paper x.record x.justified r.knows enough (writes r) ∧
          (outcome r).Refines ((writes r).outcome P r.paper) ∧
            ∀ v t, (r.state v t).known.chains ⊆ r.paper.has v (t + 1)

end Consensus.Layers.Optimistic
end
