module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.ShortLocks.Rule

@[expose] public section

/-! # Still to be proved for locks with a lifetime of their own

With `l = k` these are the obligations about slow locks. -/

namespace Consensus.Layers.Steps.ShortLocks

open Chain

/-- The first three contracts. -/
def ShortLocking : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (k l : Nat), Tree B →
  l ≤ k → Locking (shortLocks (V := V) (B := B) k l) l ∧
    Rooted (shortLocks (V := V) (B := B) k l) l ∧ Arms (shortLocks (V := V) (B := B) k l) k l

/-- The fourth: an outage is shorter than the `k` slots that a lock rests on. -/
def ShortBacked : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k l : Nat), l ≤ k → r.Follows P → r.Counted P → r.Chooses P →
    r.Backed P (fun _ => shortLocks k l) k l

end Consensus.Layers.Steps.ShortLocks
end
