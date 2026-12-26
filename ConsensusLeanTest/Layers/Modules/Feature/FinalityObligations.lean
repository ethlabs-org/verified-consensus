module
public import ConsensusLeanTest.Layers.Modules.Feature.Finality
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What has to be proved about finality -/

namespace Consensus.Layers.Modules.Finality

/-- **Accountable safety**: if two finalized blocks are not on one chain, a third of the validators
has committed the offence. -/
def Accountable : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] (f : Finality V B), f.Rules →
  ∀ b b' p p', f.final b = some p → f.final b' = some p' → ¬ OneChain p.2 p'.2 →
    Nat.card V ≤ 3 * {v | f.Offends v}.ncard

/-- Finality never leaves the confirmed chain, for every design whose locks survive outages. -/
def StaysOnChain : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (D : Design V B)
  (during : Run V B → Prop) (k l : Nat), 1 ≤ l → l ≤ k → (∀ s, Measure (D.size s)) →
  D.locks.Sound D during k → D.locks.Covers D during k l → ∀ r : Run V B, r.Follows D →
    during r → r.Reading D → ∀ f : Finality V B, f.Rules → f.Agrees D k l r

end Consensus.Layers.Modules.Finality
end
