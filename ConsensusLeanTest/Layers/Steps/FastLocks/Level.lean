module
public import ConsensusLeanTest.Layers.Steps.Chain.Run
public import ConsensusLeanTest.Layers.Steps.FastLocks.Rule
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level with fast locks -/

namespace Consensus.Layers.Steps.FastLocks

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, with fast locks added to the slow ones. -/
noncomputable def goldilocks (k c : Nat) (committee : Nat → Set V) : Parts V B :=
  let count := fun (_ : Nat) (A : Set V) => A.ncard
  simple count (withFast count committee c (slowLocks k)) oneProposal

/-- **What is claimed.** There is always a head, and from a good start the chain is safe and live.
The output survives an outage if in every slot the others are fewer than half of the committee.
Nothing is claimed about recovery from a bad start: a fast lock rests on one slot, so one that was
written on bad votes can be against a block that is confirmed later. -/
def Claims (k c : Nat) : Prop := ∀ (committee : Nat → Set V) (r : Run V B),
  let P := goldilocks V B k c committee
  r.Follows P → r.HasHeads P ∧ (r.outcome P).Safe k 0 ∧ (r.outcome P).Live k 0 ∧
    ((∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → (r.outcome P).Survives k k)

end Consensus.Layers.Steps.FastLocks
end
