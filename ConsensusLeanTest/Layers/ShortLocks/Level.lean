module
public import ConsensusLeanTest.Layers.Chain.Run
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import ConsensusLeanTest.Layers.ShortLocks.Rule
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level with a shorter lock lifetime -/

namespace Consensus.Layers.ShortLocks

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, but a lock binds only until `l` slots after the last of
the `k` results that it rests on. -/
noncomputable def goldilocks (k l : Nat) : Parts V B :=
  simple (fun _ A => A.ncard) { writes := (slowLocks k).upTo l } oneProposal

/-- **What is claimed**, for `l ≤ k`. With shorter locks the chain recovers sooner, and an outage
may last only until slot `m + l`. -/
def Claims (k l : Nat) : Prop := ∀ r : Run V B,
  let P := goldilocks V B k l
  r.Follows P → r.HasHeads P ∧ (∀ g, (r.outcome P).Safe l g) ∧ (∀ g, (r.outcome P).Live l g) ∧
    (r.outcome P).Survives k l

end Consensus.Layers.ShortLocks
end
