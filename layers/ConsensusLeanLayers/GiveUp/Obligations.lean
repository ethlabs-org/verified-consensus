module
public import ConsensusLeanLayers.Chain.Laws
public import ConsensusLeanLayers.FastLocks.Rule
public import ConsensusLeanLayers.GiveUp.Rule

@[expose] public section

/-! # Still to be proved for locks that can be given up

For locks of any rules, and for any way of counting. `GiveUp.NotFaster` and
`GiveUp.FasterIfAllTakeSides` in `Level` are to be proved too. -/

namespace Consensus.Layers.GiveUp

open Chain

/-- Giving up moves a lock down. -/
def GivingUpLowers : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (ρ : LockRule V B)
  (size : Nat → Set V → Nat) (committee : Nat → Set V),
    ({ writes := ρ, moves := fun _ => givingUp size committee } : Locks V B).Lowers

/-- **A lock is not given up while all voters vote for it**, whatever the others do, if they are
fewer than half of the committee. -/
def GivingUpKeeps : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (ρ : LockRule V B) (committee : Nat → Set V), Counts P.size → r.Follows P →
    Chain.FewOthers P.size committee r.others →
      ({ writes := ρ, moves := fun _ => givingUp P.size committee } : Locks V B).Keeps r P

end Consensus.Layers.GiveUp
end
