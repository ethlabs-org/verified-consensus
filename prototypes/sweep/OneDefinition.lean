module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.SysLog

@[expose] public section

/-! # One healthy premise without a count

`HealthyFor` is the definition. `HealthyFacts`, the form of `RegimeProofs`, is `HealthyFor` on a run
given by its environment, and `healthyFacts_iff` gives its five parts, as today. -/

namespace Consensus.EpbsGoldilocks.One
open Model Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

def HealthyFor (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  let S := epbsSystem ep V
  let K := epbsContract ep
  let X := (epbsProgress ep V).toExternal
  (S.log r).PSync (S.pt r) g ∧
    ((∀ hn, QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon) ∧
      ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true) ∧
    r.1.ΔFG ≤ (K.params.fgDelay : Time) * r.1.ΔAC ∧
    (S.pt r).CommitteeHealthyOn (X.selected (S.pt r).env (X.ext r)) K.params.βK (max g 0)
      r.2.horizon

/-- `HealthyFor` in the form of `RegimeProofs`. The argument `_hn` is not used. -/
def HealthyFacts {E : Env V} (_hn : 1 ≤ (pubOf E).n) (rho : Model.Run (epbsFamily ep) E)
    (g : Time) : Prop :=
  HealthyFor (ep := ep) ⟨E, rho⟩ g

/-- The statement of `healthyFacts_iff` in `RegimeProofs`, unchanged. -/
theorem healthyFacts_iff {E : Env V} {hn : 1 ≤ (pubOf E).n} {rho : Model.Run (epbsFamily ep) E}
    {g : Time} : HealthyFacts hn rho g ↔ rho.log.PSync rho.point g ∧
      (∀ v t, max g 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true) ∧
      E.ΔFG ≤ delays rho (epbsAdvert ep).params.fgDelay ∧
      rho.point.CommitteeHealthyOn (committee (epbsLeaders ep) rho) (epbsAdvert ep).params.βK
        (max g 0) rho.horizon ∧
      QuorumFacts (runTrace rho hn) (honestAt rho) rho.horizon := by
  have hc := selected_eq (Correct.epbsLeaders_observes (ep := ep)) rho
  have hs := sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) rho
  rw [← hc]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨(hs _ _ _).1 h1, h3, h4, h5, h2 hn⟩
  · rintro ⟨h1, h3, h4, h5, h2⟩
    exact ⟨(hs _ _ _).2 h1, ⟨fun _ => h2, h3⟩, h4, h5⟩

end Consensus.EpbsGoldilocks.One
end
