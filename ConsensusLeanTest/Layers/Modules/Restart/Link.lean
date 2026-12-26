module
public import ConsensusLeanTest.Layers.Modules.Restart.Run

@[expose] public section

/-! # What a code says about a design

Definitions for the proofs. No reader of a level needs them. -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] (c : Code V B)

/-- The kept ones among the results: those of the last `keep` slots up to `j`. -/
def Code.recent (f : Nat → Option B) (j i : Nat) : Option B :=
  if j < i + c.keep ∧ i ≤ j then f i else none

/-- The locks that the chain has for one stored lock: on its block and on all blocks below. -/
def Code.locksAfter (f : Nat → Option B) (j s : Nat) : Set B :=
  {X | (∃ Y, c.lock (c.recent f j) j = some Y ∧ X ≤ Y) ∧ s ≤ j + c.life}

/-- The code does what the design says. -/
structure Code.Implements [OrderBot B] (D : Design V B) : Prop where
  simple : D = .simple c.size D.locks
  locks : ∀ (q : Run V B) v j, D.locks q v j = c.locksAfter (q.result v) j

end Consensus.Layers.Modules.Node
end
