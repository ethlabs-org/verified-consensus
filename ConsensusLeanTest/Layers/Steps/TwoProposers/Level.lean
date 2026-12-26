module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Ballot
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level with two proposers -/

namespace Consensus.Layers.Steps.TwoProposers

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, with the other rule for proposals. -/
noncomputable def goldilocks (k : Nat) : Parts V B :=
  simple (fun _ A => A.ncard) (slowLocks k) twoProposals

/-- **What is claimed.** The chain is safe and survives an outage. `Live` is about slots with one
proposer. Nothing here uses that a slot has at most two, so it is not assumed. -/
def Claims (k : Nat) : Prop := ∀ r : Run V B,
  let P := goldilocks V B k
  r.Follows P → r.HasHeads P ∧ (∀ g, (r.outcome P).Safe k g) ∧ (∀ g, (r.outcome P).Live k g) ∧
    (r.outcome P).Survives k k

end Consensus.Layers.Steps.TwoProposers
end
