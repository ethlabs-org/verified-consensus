module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Main
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint

public section

/-! # The growing-fault obligations endpoint

`MeetsObligations` (`Statements/Obligations`) at every vote binding from the shape obligations of
`Lemmas/Growing/Obligations/Concrete/Endpoint` (`meetsObligations_growing`, the capstone at the
Goldilocks engine binding) and the profile label (`schema_matches_ebbAndFlow`); the headline
`GoldilocksCorrect` by `ShapeObligations.correct`. This module is the Goldilocks entry of the
comparator solution. The compiled proposer hold-zero counterexample
(`ConsensusLeanTest/Goldilocks/Regimes/ProposerHold.lean`) shows the hold `1` of the contract is
needed. -/

namespace Consensus.Goldilocks.Obligations

/-- The Goldilocks schema provides the final, stable and available capabilities. -/
theorem schema_matches_ebbAndFlow : Profile.ebbAndFlow.Matches AsChainShape.schema := by
  intro cap; cases cap <;> rfl

end Consensus.Goldilocks.Obligations

namespace Consensus.Goldilocks.Growing

open AsChainShape (Setup goldilocks)

/-- **Goldilocks meets the obligations**: the concrete endpoint. -/
theorem meets_obligations : MeetsObligations := fun S hq A =>
  have : S.Stock := ⟨hq⟩
  ⟨Obligations.schema_matches_ebbAndFlow, Obligations.Growing.meetsObligations_growing S A⟩

/-- **Goldilocks is correct on the compiled shape**, in the system-level sense: the endpoint
composed with `ShapeObligations.correct`. -/
theorem goldilocks_system_correct (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : ContractAssumptions S) (V : Type) [Fintype V]
    [DecidableEq V] :
    CorrectProtocol (Model.sysOf AsChainShape.schema (Shape.compiled (goldilocks S)) V)
      (Shape.shapeProgress (goldilocks S) V)
      (goldilocksContract A (contract_coefficients S A)) :=
  Consensus.Shape.ShapeObligations.correct (meets_obligations S hq A).2 V

/-- **Goldilocks is correct**: the system-level theorem, carried to the direct family
(`correct_iff_compiled`) and to single runs (`Correct.of_system`, `occurs_of_realizable`). -/
theorem goldilocks_correct : GoldilocksCorrect := fun S hq A =>
  have h : ∀ (V : Type) [Fintype V] [DecidableEq V],
      CorrectProtocol (Model.sysOf AsChainShape.schema (goldilocksFamily S) V)
        ((goldilocksLeaders S).progress V) (goldilocksAdvert A).contract := fun V _ _ =>
    (correct_iff_compiled S V _).2 (goldilocks_system_correct S hq A V)
  ⟨.of_system (goldilocksLeaders_observes S) h,
    Obligations.meetsObligations_optimalFaultTolerance S A,
    fun V _ _ hn => occurs_of_realizable (goldilocksLeaders_observes S) ((h V).realizable hn)⟩

/-- **Goldilocks is correct or a binding fails.** -/
theorem goldilocks_correct_with_excuses : GoldilocksCorrectWithExcuses := fun S hq A _ _ _ _ _ hs =>
  (goldilocks_correct S hq A).1.with_excuses hs

end Consensus.Goldilocks.Growing
end
