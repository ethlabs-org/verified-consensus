module
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Main
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.SleepyRows
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Obligations

public section

/-! # The growing-fault obligations endpoint

`MeetsObligations` (`Milestones/Statements/Obligations`) at every vote binding from the shape
obligations of `Lemmas/Growing/Obligations/Concrete/Endpoint` (`meetsObligations_growing`, the
capstone at the Goldilocks engine binding) and the profile label (`schema_matches_ebbAndFlow`); the
headline `GoldilocksCorrect` by `ShapeObligations.correct` and `goldilocks_always`. This module is
the Goldilocks entry of the comparator solution. The compiled proposer hold-zero counterexample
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

/-- `goldilocks_system_correct` on the direct family (`correct_iff_compiled`). -/
private theorem direct_correct (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V] :
    CorrectProtocol (Model.sysOf AsChainShape.schema (goldilocksFamily S) V)
      ((goldilocksLeaders S).progress V) (goldilocksAdvert A).contract :=
  (correct_iff_compiled S V _).2 (goldilocks_system_correct S hq A V)

/-- **Goldilocks is correct**: the guarantees on every run (`goldilocks_always`), the sleepy ones
for every setup (`goldilocks_sleepyCorrect`), and the healthy ones from the system-level theorem. -/
theorem goldilocks_correct : GoldilocksCorrect :=
  ⟨fun c => by cases c <;> rfl, fun S hq =>
    ⟨fun _ _ _ _ rho hs => goldilocks_always rho hs (goldilocks_finalAccountable hq rho hs),
      have : S.Stock := ⟨hq⟩
      Obligations.Growing.goldilocks_sleepyCorrect S (Obligations.sleepyNumbers_every S),
      fun A => ⟨Obligations.meetsObligations_optimalFaultTolerance S A,
        .of_system (goldilocksLeaders_observes S) fun V _ _ =>
          (direct_correct S hq A V).behaviour⟩⟩⟩

/-- **The regimes of Goldilocks occur.** -/
theorem regimes_occur : GoldilocksRegimesOccur := fun S A V _ _ hq hr =>
  occurs_of_realizable (goldilocksLeaders_observes S) ((direct_correct S hq A V).realizable hr)

end Consensus.Goldilocks.Growing
end
