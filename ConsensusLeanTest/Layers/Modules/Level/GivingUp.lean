module
public import ConsensusLeanTest.Layers.Modules.Chain.Combine
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.GiveUp
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals

@[expose] public noncomputable section

/-! # Goldilocks on paper, with slow and fast locks that nodes give up -/

namespace Consensus.Layers.Modules.GivingUp

variable {V B : Type} [PartialOrder B] [OrderBot B] (committee : Nat → Set V) (k c : Nat)

/-- The design. -/
def design : Design V B := .plain
  (((slow k).and (fast (fun _ => Set.ncard) committee c)).givingUp (fun _ => Set.ncard) committee)

/-- When all claims hold: if all slots have been good, or `2 * k - 2` slots after an outage after
which no node wakes up. -/
def calm : Calm V B := fun r g s => fromStart (design committee k c) r g s ∨
  attended (design committee k c) (2 * k - 2) r g s

/-- **The claims**, as with fast locks alone, and recovery. Safety recovers at once if nodes also
hear from the whole committee. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (committee : Nat → Set V) (k c : Nat), 2 ≤ c → c ≤ k →
  let D : Design V B := design committee k c
  Offers D (Led.chain (D := D)) (calm committee k c) (Led.Due (calm committee k c))
      (FewOthers (fun _ => Set.ncard) committee) k k ∧
    Meets _ (calmTerms (Led.chain (D := D)) (heardFrom committee D))

end Consensus.Layers.Modules.GivingUp
end
