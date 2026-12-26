module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Paper.SlowLocks
public import ConsensusLeanTest.Layers.ShortLocks.Rule

@[expose] public section

/-! # Still to be proved for a shorter life

The first is about locks of any rule. A shorter life leaves locks fair, which needs no proof. -/

namespace Consensus.Layers.ShortLocks

open Chain

/-- A shorter life keeps a rule sound, and it covers outages of this length. -/
def ShorterWorks : Prop := ∀ (V B : Type) [PartialOrder B] (ρ : LockRule V B) (k l : Nat), l ≤ k →
  ρ.Sound k → (ρ.upTo l).Sound l ∧ (ρ.upTo l).Sound k ∧
    (∀ m, l ≤ m → ρ.Covers k m → (ρ.upTo l).Covers k l) ∧ (ρ.Rooted k → (ρ.upTo l).Rooted l)

end Consensus.Layers.ShortLocks
end
