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

end Consensus.Slate.Voting

end
