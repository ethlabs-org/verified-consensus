module
public import ConsensusLeanTest.Layers.Steps.Chain.Votes

@[expose] public section

/-! # Slow locks with a lifetime of their own -/

namespace Consensus.Layers.Steps.Chain

variable {V B : Type} [PartialOrder B]

/-- **A slow lock that binds for `l` slots.** A node is locked on `X` in slot `s` if its results in
`k` slots in a row extended `X`, and the last of these slots, `j`, is at most `l` slots ago. The
lock binds votes in slots `j + 2` to `j + l`. -/
def shortLocks (k l : Nat) (n : Nat → Note V B) (s : Nat) : Set B :=
  {X | ∃ j, j + 2 ≤ s ∧ s ≤ j + l ∧ k ≤ j + 1 ∧
    ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R}

end Consensus.Layers.Steps.Chain
end
