module
public import ConsensusLeanTest.Layers.Steps.Chain.HeldObligations
public import ConsensusLeanTest.Layers.Steps.GiveUp.Rule

@[expose] public section

/-! # Still to be proved for locks that can be given up

For any way of counting. `GiveUp.NotFaster` and `GiveUp.FasterIfAllTakeSides` in `Level` are to be
proved too. -/

namespace Consensus.Layers.Steps.GiveUp

open Chain

/-- The locks of the level, for any way of counting. -/
abbrev slowAndFast {V B : Type} [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
    (committee : Nat → Set V) (k c : Nat) : (Nat → Note V B) → Nat → Set B :=
  givingUp size committee {slowWriter k, fastWriter size committee c}

/-- Slow and fast locks can be put together. -/
def BothSound : Prop := ∀ (V B : Type) [PartialOrder B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (k c : Nat), c ≤ k →
    (slowWriter (V := V) (B := B) k).Sound k ∧
      (fastWriter (B := B) size committee c).Sound k

/-- **No lock from an outage is against what the voters vote for.** A lock that has moved is below
the block that it was written on, so this is about the writing alone. -/
def HeldBacked : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (committee : Nat → Set V) (k c : Nat), Counts P.size → r.Follows P → r.Counted P →
    r.Chooses P → (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) →
      r.Backed P (fun _ => slowAndFast P.size committee k c) k k

/-- **The lock on a block stays while all voters vote for it**, whatever the others do: they are
fewer than half of the committee. -/
def HeldArmed : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (committee : Nat → Set V) (k c : Nat),
    P.locks = (fun _ => slowAndFast P.size committee k c) → Counts P.size → r.Follows P →
      (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) → r.Armed P k k

end Consensus.Layers.Steps.GiveUp
end
