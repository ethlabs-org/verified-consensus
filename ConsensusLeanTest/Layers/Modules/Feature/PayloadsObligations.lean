module
public import ConsensusLeanTest.Layers.Modules.Feature.Payloads
public import ConsensusLeanTest.Layers.Modules.Chain.Obligations

@[expose] public section

/-! # What has to be proved about payloads -/

namespace Consensus.Layers.Modules.Payloads

/-- Progress with payloads, in every design and calm period in which votes extend the locks. -/
def Progress : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (D : Design V B)
  (p : Calm V B), (∀ s, Measure (D.size s)) → ∀ r : Paid D, r.chain.SafeIn p →
  (∀ g s, p r.chain g s → r.chain.Good D s ∧ p r.chain g (s + 1)) →
  ∀ X v t, r.Due p X v t → r.chain.Confirms v t X

/-- Confirmed blocks build on payloads that somebody had. -/
def Seen : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (D : Design V B)
  (l : Nat), (∀ s, Measure (D.size s)) → D.locks.Backed l → ∀ r : Paid D, r.PayloadsSeen

end Consensus.Layers.Modules.Payloads
end
