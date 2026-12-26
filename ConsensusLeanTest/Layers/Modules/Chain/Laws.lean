module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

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
def Backed (l : Nat) : Prop := ∀ r v j, ∀ L ∈ ρ r v j,
  L.last ≤ j + l ∧ ∃ R, r.result v j = some R ∧ L.block ≤ R

/-- A new lock is on one chain with all locks that the node still holds, by whatever rule they were
written, if these are backed and last at most `l` slots. -/
def Fits (l : Nat) : Prop := ∀ r v, (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) →
  (∀ i, ∀ M ∈ r.locks v i, M.last ≤ i + l ∧ ∃ R, r.result v i = some R ∧ M.block ≤ R) →
  ∀ j, ∀ L ∈ ρ r v j, ∀ i ≤ j, ∀ M ∈ r.locks v i, i = j ∨ j + 2 ≤ M.last →
    OneChain L.block M.block

/-- A lock rests on `k` results in a row. -/
def Rooted (k : Nat) : Prop := ∀ r v j, ∀ L ∈ ρ r v j, r.Rests k v j L.block

/-- `k` results in a row for a block give a lock on it for `l` slots. -/
def Covers (k l : Nat) : Prop := ∀ r v j X, r.Rests k v j X →
  ∃ L ∈ ρ r v j, L.block = X ∧ j + l ≤ L.last

/-- While all vote for `C`, no lock is written against it, if one of the last `k` slots was good.
The run follows design `D` and meets the condition `during`. -/
def Steady (D : Design V B) (during : Run V B → Prop) (k : Nat) : Prop :=
  ∀ r : Run V B, r.Follows D → during r → ∀ s j C, (∀ i, s < i → i ≤ j → r.AllVoteFor i C) →
    (∃ i, s < i ∧ i ≤ j ∧ j < i + k ∧ r.Good D i) → ∀ v, ∀ L ∈ ρ r v j, OneChain C L.block

/-- What every lock rule must have, also beside others: locks are backed, fit, and are steady. -/
structure Sound (D : Design V B) (during : Run V B → Prop) (k : Nat) : Prop where
  backed : ρ.Backed k
  fits : ρ.Fits k
  steady : ρ.Steady D during k

end LockRule

end Consensus.Layers.Modules
end
