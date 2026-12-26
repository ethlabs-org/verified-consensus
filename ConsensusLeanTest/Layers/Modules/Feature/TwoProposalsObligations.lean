module
public import ConsensusLeanTest.Layers.Modules.Feature.TwoProposals
public import ConsensusLeanTest.Layers.Modules.Chain.Obligations

@[expose] public section

/-! # What has to be proved about two proposers in a slot -/

namespace Consensus.Layers.Modules.TwoProposals

/-- **Progress** in slots with one proposer, in every design and calm period in which votes extend
the locks. -/
def Progress : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (D : Design V B)
  (p : Calm V B), (∀ s, Measure (D.size s)) → ∀ r : CoLed D, r.chain.SafeIn p →
  ∀ ρ : r.chain.Reading D, ρ.Quiet p →
  (∀ g s, p r.chain g s → r.chain.Good D s ∧ p r.chain g (s + 1)) →
  ∀ X v t, r.Due p X v t → r.chain.Confirms v t X

end Consensus.Layers.Modules.TwoProposals
end
