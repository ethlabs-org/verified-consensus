module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Paper.Level

@[expose] public section

/-! # Still to be proved about counting by number, slow locks and one proposal

Locks are stated for any way of counting and of proposing, so a level that changes only those uses
them as they are. -/

namespace Consensus.Layers.Steps.Paper

open Chain

/-- One vote each adds up. -/
def NumbersCount : Prop := ∀ (V : Type) [Finite V], Counts fun (_ : Nat) (A : Set V) => A.ncard

/-- Slow locks meet the first three contracts. -/
def SlowLocks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k : Nat), Tree B →
  Locking (slowLocks (V := V) (B := B) k) k ∧ Rooted (slowLocks (V := V) (B := B) k) k ∧
    Arms (slowLocks (V := V) (B := B) k) k k

/-- Slow locks meet the fourth: an outage is shorter than the `k` slots that a lock rests on. -/
def SlowLocksBacked : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (P : Parts V B) (r : Run V B) (k : Nat), r.Follows P → r.Counted P → r.Chooses P →
    r.Backed P (fun _ => slowLocks k) k k

/-- One proposal meets the contract for ballots. -/
def OneProposal : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B],
  Balloting (oneProposal (V := V) (B := B)) ∧ ∀ s, (oneProposal (V := V) (B := B)).Smooth s

end Consensus.Layers.Steps.Paper
end
