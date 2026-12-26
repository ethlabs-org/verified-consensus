module
public import ConsensusLeanTest.Layers.Modules.Chain.Terms
public import ConsensusLeanTest.Layers.Modules.Feature.FastLocks

@[expose] public section

/-! # Giving up a lock

Before it votes in slot `t + 1`, an awake node looks at the votes of slot `t`. Each of its locks
from earlier slots moves back to the highest ancestor of the locked block that less than half of the
committee opposes. A lock that has moved stays moved, and does not last longer. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] (size : Nat → Set V → Nat) (committee : Nat → Set V)

/-- Who opposes `X`: who voted for a block that conflicts with it, or for two blocks. -/
def opposers (votes : Votes V B) (X : B) : Set V :=
  {x | (∃ Y, (x, Y) ∈ votes ∧ ¬ OneChain X Y) ∨ ∃ Y Y', (x, Y) ∈ votes ∧ (x, Y') ∈ votes ∧ Y ≠ Y'}

/-- In the votes of slot `t` that `v` uses, at least half of the committee opposes `X`. -/
def Opposed (r : Run V B) (v : V) (t : Nat) (X : B) : Prop :=
  size t (committee t) ≤ 2 * size t (opposers (r.view v t) X)

/-- **Giving up locks.** A lock on `Y` also holds the node on all blocks below `Y`. Of these it
keeps the ones that were never opposed; the highest of them is where the lock is now. If there is
none, the lock is on genesis, and holds the node to nothing. -/
def LockRule.givingUp (ρ : LockRule V B) : LockRule V B := fun r v j s =>
  {X | (∃ Y ∈ ρ r v j s, X ≤ Y) ∧
    ∀ t, j < t → t < s → v ∈ r.awake t → ¬ Opposed size committee r v t X}

/-- Slots are good from `g` on, and no node wakes up after `g`: every voter has seen the votes of
all slots since `g`. -/
def Attended (D : Design V B) (r : Run V B) (g : Nat) : Prop :=
  ∀ i, g ≤ i → r.Good D i ∧ r.awake (i + 1) ⊆ r.awake i

/-- A calm period that covers slots from `d` slots after `g` on. -/
def attended (D : Design V B) (d : Nat) : Calm V B := fun r g s => Attended D r g ∧ g + d ≤ s

/-- A calm period that begins at once, if nodes also hear from the whole committee in every slot. -/
def heardFrom (D : Design V B) : Calm V B := fun r g s => Attended D r g ∧ g ≤ s ∧
  ∀ i, g ≤ i → ∀ v ∈ r.awake i, D.size i (committee i) ≤ D.size i (heard (r.seen v i 6))

end Consensus.Layers.Modules
end
