module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Milestones.Shape.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Statements.Correct

@[expose] public section

/-! # Goldilocks meets the obligations of a chain shape (statement)

Proved, not certified: a reader of `GoldilocksCorrect` does not need it. The proofs go through it.
`goldilocks S` is the node written as a chain shape (`Milestones/AsChainShape`), at the numbers of
`Statements/Correct`. The shape claims include outage resilience and sleepy safety and liveness. By
itself the statement does not say that Goldilocks is correct: that step is
`ShapeObligations.correct`. -/

namespace Consensus.Goldilocks
open AsChainShape
open Blocks Shape

/-- **Goldilocks meets the obligations**, the concrete endpoint: for every setup with the stock FG
quorum rule and every assumption set (the FG delay, signing-gap and release-gap bounds and
timeout), the Goldilocks family at the setup's vote binding meets the obligations as an
Ebb-and-Flow protocol, for every finite validator type, including the empty type (its schema
provides exactly the final, stable and available capabilities; available and stable are both the
`confirmed` output) at the contract `goldilocksContract A (contract_coefficients S A)`, every
number of which is fixed above. -/
def MeetsObligations : Prop :=
  ∀ (S : Setup) (_ : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : ContractAssumptions S),
    ShapeObligationsAs .ebbAndFlow (goldilocks S)
      (goldilocksContract A (contract_coefficients S A))

end Consensus.Goldilocks

end
