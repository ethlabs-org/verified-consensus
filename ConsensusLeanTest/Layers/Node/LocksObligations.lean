module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Node.Locks
public import ConsensusLeanTest.Layers.Restart.Step

@[expose] public section

/-! # Still to be proved for the keeper of locks of any rule -/

namespace Consensus.Layers.Node

open Chain

/-- **The rule needs only recent results**: the note of its own slot, and results of the last `k`
slots, back to the last slot without a result. A restart leaves such a slot, so what it loses does
not matter. -/
def Recent {V B : Type} (ρ : LockRule V B) (k : Nat) : Prop := ∀ j (n n' : Past V B j) H,
  n j le_rfl = n' j le_rfl → (∀ i, ∀ h : i ≤ j, j < i + k →
    (∀ i', ∀ h' : i' ≤ j, i < i' → (n i' h').result ≠ none) → (n i h).result = (n' i h).result) →
      ρ j n H = ρ j n' H

/-- **Locks can move at any time**: they bind for as long as before, stay when the node used no
votes, and moving twice with the same votes is moving once. The keeper has moved its locks when the
node confirms, and a node that sleeps does not move them. -/
structure Movable {V B : Type} (moves : Nat → Look V B → Lock B → Lock B) : Prop where
  last : ∀ s votes L, (moves s votes L).last = L.last
  idle : ∀ s votes L, votes.all = ∅ → votes.resolved = ∅ → moves s votes L = L
  twice : ∀ s votes L, moves s votes (moves s votes L) = moves s votes L

/-- **The keeper keeps the locks**, through sleep and restarts. -/
def LocksKept : Prop := ∀ (V B : Type) [PartialOrder B] (k : Nat) (ρ : LockRule V B)
  (moves : Nat → Look V B → Lock B → Lock B), ρ.Sound k → Recent ρ k → Movable moves →
    (lockKeeper k ρ moves).Keeps { writes := ρ, moves := fun _ => moves }

end Consensus.Layers.Node
end
