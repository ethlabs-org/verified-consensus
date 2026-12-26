module
public import ConsensusLeanTest.Layers.Chain.Held
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Moving locks back -/

namespace Consensus.Layers.Chain

variable {B : Type}

open Classical in
/-- Moving back: the highest block up to `X` that `stays`, or genesis if there is none. -/
noncomputable def highestUpTo [PartialOrder B] [OrderBot B] (stays : B → Prop) (X : B) : B :=
  if h : ∃ C, IsGreatest {C | C ≤ X ∧ stays C} C then h.choose else ⊥

/-- The lock moves back to the highest block that `stays`. -/
noncomputable def Lock.backTo [PartialOrder B] [OrderBot B] (stays : B → Prop) (L : Lock B) :
    Lock B := { L with block := highestUpTo stays L.block }

end Consensus.Layers.Chain
end
