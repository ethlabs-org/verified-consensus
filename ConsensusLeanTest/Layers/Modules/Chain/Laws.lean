module
public import ConsensusLeanTest.Layers.Modules.Chain.Reading

@[expose] public section

/-! # What the proofs about chains use of a design

Laws of a way to count and of a lock rule. Each speaks of one rule alone, also when a design has
several. A new rule is ready when its laws are proved. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- Sizes add up. -/
structure Measure (size : Set V → Nat) : Prop where
  empty : size ∅ = 0
  mono : ∀ A A', A ⊆ A' → size A ≤ size A'
  add : ∀ A A', size (A ∪ A') + size (A ∩ A') = size A + size A'

namespace LockRule

variable (ρ : LockRule V B)

/-- A lock is on a block below the result of its slot, and lasts at most `l` slots. -/
def Backed (l : Nat) : Prop := ∀ r v j s, ∀ X ∈ ρ r v j s,
  s ≤ j + l ∧ ∃ R, r.result v j = some R ∧ X ≤ R

/-- A lock never comes to hold more: what it holds in a slot, it held in the slots before. -/
def Shrinks : Prop := ∀ r v j s s', s' ≤ s → ρ r v j s ⊆ ρ r v j s'

/-- A lock is on one chain with all locks that the node wrote before and still holds, by whatever
rule, if these are backed, last at most `l` slots, and shrink. -/
def Fits (l : Nat) : Prop := ∀ r v, (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) →
  (∀ i s, ∀ Y ∈ r.locks v i s, s ≤ i + l ∧ ∃ R, r.result v i = some R ∧ Y ≤ R) →
  (∀ i s s', s' ≤ s → r.locks v i s ⊆ r.locks v i s') →
  ∀ j s, j + 2 ≤ s → ∀ X ∈ ρ r v j s, ∀ i ≤ j, ∀ Y ∈ r.locks v i s, OneChain X Y

/-- A lock rests on `k` results in a row. -/
def Rooted (k : Nat) : Prop := ∀ r v j s, ∀ X ∈ ρ r v j s, r.Rests k v j X

/-- `k` results in a row for a block give a lock on it for `l` slots, as long as all vote for the
block and nobody holds a lock against it. The run follows design `D` and meets the condition
`during`. -/
def Covers (D : Design V B) (during : Run V B → Prop) (k l : Nat) : Prop :=
  ∀ r : Run V B, r.Follows D → during r → ∀ v j s X, r.Rests k v j X → j + 2 ≤ s → s ≤ j + l →
    (∀ t, j < t → t < s → r.AllVoteFor t X) →
    (∀ t < s, ∀ u Y, r.Locked u t Y → OneChain X Y) → X ∈ ρ r v j s

/-- While all vote for `C`, no lock is written against it, if one of the last `k` slots was good and
nobody wrote a lock against it before. -/
def Steady (D : Design V B) (during : Run V B → Prop) (k : Nat) : Prop :=
  ∀ r : Run V B, r.Follows D → during r → r.Reading D → ∀ s j C,
    (∀ i, s < i → i ≤ j → r.AllVoteFor i C) → (∃ i, s < i ∧ i ≤ j ∧ j < i + k ∧ r.Good D i) →
    (∀ i < j, ∀ u s', ∀ Y ∈ r.locks u i s', OneChain C Y) → ∀ v s', ∀ X ∈ ρ r v j s', OneChain C X

/-- What every lock rule must have, also beside others: locks are backed, shrink, fit, and are
steady. -/
structure Sound (D : Design V B) (during : Run V B → Prop) (k : Nat) : Prop where
  backed : ρ.Backed k
  shrinks : ρ.Shrinks
  fits : ρ.Fits k
  steady : ρ.Steady D during k

end LockRule

end Consensus.Layers.Modules
end
