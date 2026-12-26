module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # Locks: the slow lock -/

namespace Consensus.Slate.Voting

variable {V B : Type} [LE B]

/-- **The slow lock.** After slot `j`, a node writes a lock on `X` if its results in `k` slots in a
row, up to `j`, extended `X`. The lock binds votes in the slots `j + 2` to `j + k`. Locks need
`k ≥ 2`. -/
def slow (k : Nat) : LockKind V B where
  writes r v j X := k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧ X ≤ R
  life := k

/-- The protocol with slow locks only, for a way to count and a way to propose. A lock rests on `k`
results in a row, and the longest outage that is survived ends `k` slots after its last good
slot. -/
def withSlow (c : Counting V B) (p : Proposing V B) (k : Nat) : Protocol V B where
  counting := c
  kinds := [slow k]
  proposing := p
  span := k
  life := k
  hold := k

end Consensus.Slate.Voting

end
