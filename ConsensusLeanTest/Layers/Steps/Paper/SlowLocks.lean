module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes

@[expose] public section

/-! # Slow locks -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B]

/-- **A slow lock.** A node is locked on `X` in slot `s` if its results in `k` slots in a row
extended `X`, and the last of these slots, `j`, is at most `k` slots ago. The result of `j` is known
only in the middle of slot `j + 1`, so the lock binds votes in slots `j + 2` to `j + k`. Locks need
`k ≥ 2`. -/
def slowLocks (k : Nat) (n : Nat → Note V B) (s : Nat) : Set B :=
  {X | ∃ j, j + 2 ≤ s ∧ s ≤ j + k ∧ k ≤ j + 1 ∧
    ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R}

end Consensus.Layers.Steps.Chain
end
