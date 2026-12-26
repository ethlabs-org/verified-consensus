module
public import ConsensusLeanTest.Layers.Paper.OneProposal
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import ConsensusLeanTest.Layers.Walk.Rule
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The paper level where the head is found by a walk -/

namespace Consensus.Layers.Walk

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- **The protocol**: as `Paper.goldilocks`, with today's rule for the head. -/
noncomputable def goldilocks (k : Nat) (rank : B → Nat) (has : V → Nat → Set B) : Parts V B :=
  (byWalk (fun _ A => A.ncard) rank has).with { writes := slowLocks k } oneProposal

/-- **What is claimed**: the same as at the paper level. No two blocks have the same `rank`. -/
def Claims (k : Nat) : Prop := ∀ (rank : B → Nat) (r : Run V B),
  let P := goldilocks V B k rank r.has
  rank.Injective → Knows r.has → r.Follows P →
    (r.outcome P).Guarantees k k

end Consensus.Layers.Walk
end
