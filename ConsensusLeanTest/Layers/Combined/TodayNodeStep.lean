module
public import ConsensusLeanTest.Layers.Chain.Outcomes
public import ConsensusLeanTest.Layers.Combined.Today
public import ConsensusLeanTest.Layers.Combined.TodayNode

@[expose] public section

/-! # The step from nodes to today's Goldilocks on paper

`Run.paper` reads a run of the chain off a run of the nodes, and `Run.knows` what they know of
finality. A node that votes early votes at the start of slot `s + 1`. On paper such a voter is read
at its vote where the text says "5 delays after the start of slot `s`", so `Run.at` gives the time
at which a node is read. -/

namespace Consensus.Layers.TodayNode

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

namespace Run

variable (r : Run P)

open Classical in
/-- The time at which node `v` is read for time `t` of the chain. -/
noncomputable def «at» (v : V) (t : Nat) : Nat :=
  if t % 4 = 1 ∧ (r.state v (t - 1)).voted then t - 1 else t

open Classical in
/-- **The run of the chain in a run of the nodes.** What a node has seen are the votes that arrived
while it was up, forgotten or not. -/
noncomputable def paper : Chain.Run V B where
  voters := r.voters
  others := r.others
  up s d := {v | v ∈ r.upTo s (r.at v (4 * s + d))}
  vote := r.vote
  seen v s d := {x | ∃ t, 4 * s ≤ t ∧ t ≤ r.at v (4 * s + d) ∧ r.up v t ∧
    .vote s x.1 x.2 ∈ r.arrives v t}
  has v t := (r.state v (r.at v t)).known.chains
  root v t := (r.state v (r.at v t)).known.root
  early s := {v | (r.state v (4 * s)).voted}
  result v s := if v ∈ r.awake s then (r.state v (4 * s + 6)).result else none
  received s v := (r.state v (r.at v (4 * s + 1))).open'
  leaders := r.leaders

/-- What nodes know of finality. -/
noncomputable def knows (v : V) (t : Nat) : Known B := (r.state v (r.at v t)).known

end Run

/-- **Still to be proved for the step**: the run of the chain is a run of today's Goldilocks on
paper, with the same outcome, and knows what the nodes know, a delay later at most. -/
def NodesRun : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat)
  (committee : Nat → Set V) (x : Text V B) (r : Run (goldilocks k c committee x)),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → 3 * r.honestᶜ.ncard < 2 * Nat.card V →
      let P := Today.goldilocks k c committee x.rank (fun v t => (r.knows v t).limits x.record)
        r.paper.domain
      Today.Runs k c committee x.rank r.paper x.record x.justified r.knows r.honest ∧
        r.outcome.Refines (r.paper.outcome P) ∧
          ∀ v t, (r.state v t).known.chains ⊆ r.paper.has v (t + 1)

end Consensus.Layers.TodayNode
end
