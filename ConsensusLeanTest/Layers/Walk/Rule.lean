module
public import ConsensusLeanTest.Layers.Chain.Guide

@[expose] public section

/-! # The head by today's walk

The walk may cross all blocks that the node has, and stop anywhere. -/

namespace Consensus.Layers.Walk

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **Counting with a walk.** `known v s` are the blocks that node `v` has when it votes in slot
`s`. It walks among them from its highest lock, or from genesis, and may stop anywhere. Results are
found as in the simple rule. -/
def byWalk (size : Nat → Set V → Nat) (rank : B → Nat) (known : V → Nat → Set B) : Count V B where
  size := size
  finds _ s early all := {C | Majority size s early all C}
  heads v s locks votes :=
    {H | (byScore size rank (known v (s + 1)) Set.univ s votes).IsEnd (insert ⊥ locks) H}

end Consensus.Layers.Walk
end
