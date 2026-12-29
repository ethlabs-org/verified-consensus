module
public import ConsensusLeanLayers.Chain.Outcomes
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Combined.TodayCallsBacked

@[expose] public section

/-! # The step from nodes to today's Goldilocks on paper

`Run.paper` is the run of the chain in a run of the nodes, and `Run.knows` is what the nodes know of
finality. -/

namespace Consensus.Layers.TodayCalls

open Chain

/-- **Still to be proved for the step**: the run of the chain is a run of today's Goldilocks on
paper, with the same outcome, and knows what the nodes know, a delay later at most. This is for any
quorum rule (`Run.Backed`), so also for a fixed set. -/
def NodesRun : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat)
  (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x))
  (honest : (time : Nat) → Set V) (enough : B → Set V → Prop),
    2 ≤ k → 2 ≤ c → x.Valid enough → r.Follows → r.Backed honest enough →
      let P := Today.goldilocks k c committee x.rank (fun v t => (r.knows v t).limits x.record)
        r.paper.domain
      Today.BackedRuns k c committee x.rank r.paper x.record x.justified r.knows enough ∧
        r.outcome.Refines (r.paper.outcome P) ∧
          ∀ v t, (r.state v t).known.chains ⊆ r.paper.has v (t + 1)

end Consensus.Layers.TodayCalls
end
