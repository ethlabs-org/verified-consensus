module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.TwoProposers.Ballot

@[expose] public section

/-! # Still to be proved for two proposers -/

namespace Consensus.Layers.Steps.TwoProposers

open Chain

/-- Two proposals meet the contract for ballots. -/
def TwoProposals : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B],
  Balloting (twoProposals (V := V) (B := B)) ∧ ∀ s, (twoProposals (V := V) (B := B)).Smooth s

end Consensus.Layers.Steps.TwoProposers
end
