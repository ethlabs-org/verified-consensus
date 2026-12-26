module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.FastLocks.AddsUp
public import ConsensusLeanTest.Layers.FastLocks.Rule

@[expose] public section

/-! # Still to be proved for fast locks

Beside any other locks, with any way of counting, and for any expiry within `k` slots. -/

namespace Consensus.Layers.FastLocks

open Chain

/-- Fast locks are sound. -/
def FastSound : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (committee : Nat → Set V) (last : Nat → Set (Lock B) → Nat) (k : Nat), (∀ j H, last j H ≤ j + k) →
    (fastLocks size committee last).Sound k

/-- **Fast locks are fair**, if in every slot the others are fewer than half of the committee: then
one of the voters supported the block. -/
def FastFair : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B) (r : Run V B)
  (committee : Nat → Set V) (last : Nat → Set (Lock B) → Nat) (k : Nat), Counts P.size →
    r.Follows P → (∀ s, 2 * P.size s (r.others s) < P.size s (committee s)) →
      (fastLocks P.size committee last).Fair r P k

/-- An expiry that adds up stays within `k` slots. -/
def AddsUpWithin : Prop := ∀ (B : Type) (k c j : Nat) (H : Set (Lock B)), addsUp k c j H ≤ j + k

end Consensus.Layers.FastLocks
end
