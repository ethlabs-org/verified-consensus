module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Paper.Level

@[expose] public section

/-! # Still to be proved about counting by number, slow locks and one proposal

Locks are stated beside any other locks, and for any way of counting and of proposing. So a level
that has slow locks among others uses them as they are. -/

namespace Consensus.Layers.Paper

open Chain

/-- One vote each adds up. -/
def NumbersCount : Prop := ∀ (V : Type) [Finite V], Counts fun (_ : Nat) (A : Set V) => A.ncard

/-- The laws of slow locks that need no run. -/
def SlowLocks : Prop := ∀ (V B : Type) [PartialOrder B] (k : Nat),
  (slowLocks (V := V) (B := B) k).Sound k ∧ (slowLocks (V := V) (B := B) k).Rooted k ∧
    (slowLocks (V := V) (B := B) k).Covers k k

/-- Slow locks are fair: one of the `k` results that a lock rests on is from the good slot. -/
def SlowFair : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B) (r : Run V B)
  (k : Nat), r.Reading P → r.Counted P → r.Follows P → (slowLocks k).Fair r P k

/-- One proposal meets the contract for ballots. -/
def OneProposal : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B],
  Balloting (oneProposal (V := V) (B := B)) ∧ ∀ s, (oneProposal (V := V) (B := B)).Smooth s

end Consensus.Layers.Paper
end
