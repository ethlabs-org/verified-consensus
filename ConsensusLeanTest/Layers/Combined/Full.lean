module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Chain.Weight
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import ConsensusLeanTest.Layers.ShortLocks.Rule
public import ConsensusLeanTest.Layers.TwoProposers.Ballot

@[expose] public section

/-! # The paper level with weights, short locks and two proposers -/

namespace Consensus.Layers.Full

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol.** -/
noncomputable def goldilocks (k l : Nat) (w : Nat → V → Nat) : Parts V B :=
  simple (fun s => weight (w s)) { writes := (slowLocks k).upTo l } twoProposals

/-- **What is claimed**, for `l ≤ k`. An outage may last until slot `m + l`. -/
def Claims (k l : Nat) : Prop := ∀ (w : Nat → V → Nat) (r : Run V B),
  let P := goldilocks V B k l w
  r.Follows P → r.HasHeads P ∧ (∀ g, (r.outcome P).Safe l g) ∧ (∀ g, (r.outcome P).Live l g) ∧
    (r.outcome P).Survives k l

end Consensus.Layers.Full
end
