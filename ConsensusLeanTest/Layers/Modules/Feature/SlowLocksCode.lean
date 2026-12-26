module
public import ConsensusLeanTest.Layers.Modules.Restart.Memory

@[expose] public section

/-! # Slow locks as a node writes them

A node keeps `k` results, locks on the highest block below all of them, and drops the lock after `k`
slots. -/

namespace Consensus.Layers.Modules.Slow

variable {V B : Type} [PartialOrder B]

/-- The highest block below the results of the `k` slots up to `j`. -/
noncomputable def lock (k : Nat) (result : Nat → Option B) (j : Nat) : Option B :=
  if k ≤ j + 1 then
    Node.highest fun X => ∀ i, j < i + k → i ≤ j → ∃ R, result i = some R ∧ X ≤ R
  else none

/-- The code, where every validator counts once. -/
noncomputable def code (k : Nat) : Node.Code V B where
  size _ := Set.ncard
  keep := k
  lock := lock k
  life := k

end Consensus.Layers.Modules.Slow
end
