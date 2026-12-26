module
public import ConsensusLeanTest.Layers.Modules.Feature.GiveUp
public import ConsensusLeanTest.Layers.Modules.Chain.Obligations

@[expose] public section

/-! # What has to be proved about giving up locks -/

namespace Consensus.Layers.Modules.GiveUp

/-- **Recovery after `2 * k - 2` slots**, as without fast locks, if no node wakes up. Every lock
must rest on `k` results in a row, or on half of the committee. -/
def Recovers : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (committee : Nat → Set V) (ρ : LockRule V B) (k : Nat), 1 ≤ k →
  (∀ s, Measure (size s)) → ρ.Backed k →
  (∀ r v j s, ∀ X ∈ ρ r v j s, r.Rests k v j X ∨ HalfSupports size committee r v j X) →
  let D : Design V B := .simple size (ρ.givingUp size committee)
  ∀ r : Run V B, r.Follows D → r.SafeIn (attended D (2 * k - 2))

/-- **Safety at once**, if nodes also hear from the whole committee, for any backed locks. Votes
need not extend old locks yet, so nothing is said about progress. -/
def SafeAtOnce : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (committee : Nat → Set V) (ρ : LockRule V B) (k : Nat),
  (∀ s, Measure (size s)) → ρ.Backed k →
  let D : Design V B := .simple size (ρ.givingUp size committee)
  ∀ r : Run V B, r.Follows D → ∀ g s, heardFrom committee D r g s →
    ∀ v C, r.Confirms v s C →
      (∀ s' > s, r.AllVoteFor s' C ∧ ∀ w ∈ r.awake s', r.Confirms w s' C) ∧
      ∀ s' w C', heardFrom committee D r g s' → r.Confirms w s' C' → OneChain C C'

end Consensus.Layers.Modules.GiveUp
end
