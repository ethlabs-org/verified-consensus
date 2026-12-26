module
public import ConsensusLeanTest.Layers.Chain.Guide

@[expose] public section

/-! # The head by today's walk

The walk may cross all blocks that the node has, and stop anywhere. -/

namespace Consensus.Layers.Walk

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **Counting with a walk.** `has v t` are the blocks that node `v` has at time `t`. It walks
among them from its highest lock, or from genesis, and may stop anywhere. Results are
found as in the simple rule. -/
def byWalk (size : Nat → Set V → Nat) (rank : B → Nat) (has : V → Nat → Set B) : Count V B where
  size := size
  finds _ s early all := {C | Majority size s early all C}
  fallback _ _ := none
  heads v s locks S :=
    {H | (byScore size rank (has v S.time) Set.univ s S).IsEnd (insert ⊥ locks) H}
  root _ _ := ⊥
  enters _ _ := Set.univ

end Consensus.Layers.Walk
end
