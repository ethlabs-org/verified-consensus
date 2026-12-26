module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Rules

@[expose] public section

/-! # Locks: the slow lock with another lifetime -/

namespace Consensus.Slate.Voting

variable {V B : Type} [LE B]

/-- **The slow lock that binds for `l` slots.** It is written as the slow lock, after `k` results in
a row that extend the block, and binds votes in the slots `j + 2` to `j + l`, with `2 ≤ l ≤ k`. -/
def slowFor (k l : Nat) : LockKind V B where
  writes r v j X := k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧ X ≤ R
  life := l

/-- The protocol with this lock only. The longest outage that is survived ends `l` slots after its
last good slot. -/
def withSlowFor (c : Counting V B) (p : Proposing V B) (k l : Nat) : Protocol V B where
  counting := c
  kinds := [slowFor k l]
  proposing := p
  span := k
  life := l
  hold := l

end Consensus.Slate.Voting

end
