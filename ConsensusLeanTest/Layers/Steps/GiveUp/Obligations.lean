module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.GiveUp.Rule

@[expose] public section

/-! # Still to be proved for locks that can be given up

For any way of counting. `GiveUp.NotFaster` and `GiveUp.FasterIfAllTakeSides` in `Level` are to be
proved too. -/

namespace Consensus.Layers.Steps.GiveUp

open Chain

/-- All locks held at one time are on one chain, moved or not, and rest on a result. -/
def HeldLocking : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (k c : Nat), Tree B → c ≤ k →
    Locking (heldLocks (B := B) size committee k c) k

/-- **No lock from an outage is against what the voters vote for.** A lock that has moved is below
the block that it was written on, so this is about the writing alone. -/
def HeldBacked : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (committee : Nat → Set V) (k c : Nat), Counts P.size → r.Follows P → r.Counted P →
    r.Chooses P → (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) →
      r.Backed P (fun _ => heldLocks P.size committee k c) k k

/-- **The lock on a block stays while all voters vote for it**, whatever the others do: they are
fewer than half of the committee. -/
def HeldArmed : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (committee : Nat → Set V) (k c : Nat),
    P.locks = (fun _ => heldLocks P.size committee k c) → Counts P.size → r.Follows P →
      (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → r.Armed P k k

end Consensus.Layers.Steps.GiveUp
end
