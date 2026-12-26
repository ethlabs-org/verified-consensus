module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts

public section

/-! # The healthy premise of the ePBS proofs, on one run

The proofs use the quorum rule and the faulty validators only through `QuorumFacts` (healthy) or
`FaultyFail` (sleepy and outage), and never count the faulty validators. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `HealthyFor` on a run given by its environment. The argument `_hn` is not used. -/
def HealthyFacts {E : Env V} (_hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E)
    (g : Time) : Prop :=
  HealthyFor (ep := ep) ⟨E, rho⟩ g

theorem healthyFacts_iff_healthyFor {E : Env V} {hn : 1 ≤ (pubOf E).n}
    {rho : Model.Run (epbsFamily ep) E} {g : Time} :
    HealthyFacts hn rho g ↔ HealthyFor (ep := ep) ⟨E, rho⟩ g := Iff.rfl

theorem healthyFacts_iff {E : Env V} {hn : 1 ≤ (pubOf E).n} {rho : Model.Run (epbsFamily ep) E}
    {g : Time} : HealthyFacts hn rho g ↔ rho.log.PSync rho.point g ∧
      (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
      rho.log.SlowWithin rho.point (delays rho (epbsAdvert ep).params.slowDelay) g ∧
      rho.point.CommitteeHealthyOn (committee (epbsLeaders ep) rho) (epbsAdvert ep).params.βK
        (max g 0) rho.horizon ∧
      QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon := by
  rw [← selected_eq (Correct.epbsLeaders_observes (ep := ep)) rho]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(sysOf_delivers_iff rho _ _).1 h1, h3, (sysOf_slowWithin_iff rho _ _).1 h4, h5, h2 hn⟩
  · rintro ⟨h1, h3, h4, h5, h2⟩
    exact ⟨(sysOf_delivers_iff rho _ _).2 h1, fun _ => h2, h3,
      (sysOf_slowWithin_iff rho _ _).2 h4, h5⟩

end Consensus.EpbsGoldilocks
end
