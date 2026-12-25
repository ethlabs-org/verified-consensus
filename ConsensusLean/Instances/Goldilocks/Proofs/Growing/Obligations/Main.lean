module
public import ConsensusLean.Instances.Goldilocks.Milestones.Contract
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLean.Main
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.SleepyRows
import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main
import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Obligations
public import ConsensusLean.Lemmas.Model.LeaderFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.LeaderFacts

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

open Model AsChainShape Shape Outages in
/-- What the outage runs use of Goldilocks (`Lemmas/Model/LeaderFacts`). -/
theorem outage_facts {S : Setup} {K : Advert} (hK : Obligations.SleepyNumbers S K.contract)
    (V : Type) [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V) :
    LeadersSend (goldilocksLeaders S) K V ∧ ReadsLeaders (goldilocksLeaders S) V ∧
      ∀ E : Env V, CanLead (goldilocksLeaders S) (pubOf E) :=
  (iff_compiled S fun _ L => LeadersSend L K V ∧ ReadsLeaders L V ∧
      ∀ E : Env V, CanLead L (pubOf E)).2
    ⟨compiled_leadersSend hK, compiled_readsLeaders, fun E => exists_lead_selection (goldilocks S)
      (shapeLeaders_observes S) (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E
      (fun _ => rfl) hV⟩

open Model AsChainShape Shape Outages in
/-- **The sleepy and outage regimes of Goldilocks occur**, at every advert with the sleepy
numbers. -/
theorem sleepy_regimes_occur (S : Setup) [S.Stock] {K : Advert}
    (hK : Obligations.SleepyNumbers S K.contract) (ha : K.params.Admissible)
    (hf : Shape.ProgressFits K.contract (goldilocks S))
    (ht : Shape.ProgressTolerant schema K.contract) (V : Type) [Fintype V] [DecidableEq V]
    (hr : K.params.Room (Fintype.card V)) (h4 : 4 ≤ Fintype.card V) :
    SleepyOccurs (goldilocksLeaders S) K (regimes (goldilocksLeaders S) K) V :=
  have ⟨h1, h2, h3⟩ := outage_facts hK V (by omega)
  (iff_compiled S fun _ L => OutagesOccur L K (regimes L K) V →
      SleepyOccurs L K (regimes L K) V).2
    (sleepyOccurs_of_quiet (goldilocks S) (shapeLeaders_observes S) ha hf ht V
      (shapeLeaders_progress S V) hr fun _ _ _ _ h => h)
    (outagesOccur_of ha hr h4 h1 h2 h3 rfl rfl
      ((Obligations.Growing.goldilocks_sleepyCorrect S hK).liveOn V []) fun _ _ _ _ _ _ _ h => h)

/-- **The regimes of Goldilocks occur**: the sleepy and outage ones for every setup, and all of them
for every assumption set. -/
theorem regimes_occur : GoldilocksRegimesOccur := fun S V _ _ hq => by
  have : S.Stock := ⟨hq⟩
  refine ⟨fun hr => sleepy_regimes_occur S (Obligations.sleepyNumbers_every S)
    (Obligations.sleepyAdvert_admissible S) (Obligations.sleepyAdvert_fits S)
    (Obligations.sleepyAdvert_tolerant S) V hr
    (by have := (Obligations.sleepyAdvert_room S).1 hr; omega), fun A hr => ?_⟩
  have h5 := (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.1 hr
  have h := sleepy_regimes_occur S (Obligations.sleepyNumbers S A)
    (Obligations.meetsObligations_admissible S A) (Obligations.meetsObligations_progressFits S A)
    (Obligations.meetsObligations_progressTolerant S A) V hr (by omega)
  exact occurs_of_realizable (goldilocksLeaders_observes S)
    ((direct_correct S hq A V).realizable hr) ⟨h.outage, h.outageGrowth⟩

end Consensus.Goldilocks.Growing
end
