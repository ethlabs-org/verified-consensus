module
public import ConsensusLeanTest.Layers.Steps.Paper.OneProposal
public import ConsensusLeanTest.Layers.Steps.Paper.SlowLocks
public import ConsensusLeanTest.Layers.Steps.Walk.Rule
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level where the head is found by a walk -/

namespace Consensus.Layers.Steps.Walk

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, with today's rule for the head. -/
noncomputable def goldilocks (k : Nat) (known : V → Nat → Set B) (rank : B → Nat) : Parts V B :=
  ⟨byWalk (fun _ A => A.ncard) known rank, fun _ => slowLocks k, oneProposal⟩

/-- **What is claimed**: the same as at the paper level. No two blocks have the same `rank`. -/
def Claims (k : Nat) : Prop := ∀ (known : V → Nat → Set B) (rank : B → Nat) (r : Run V B),
  let P := goldilocks V B k known rank
  rank.Injective → Knows r known → r.Follows P →
    r.HasHeads P ∧ (∀ g, (r.outcome P).Safe k g) ∧ (∀ g, (r.outcome P).Live k g) ∧
      (r.outcome P).Survives k k

end Consensus.Layers.Steps.Walk
end
