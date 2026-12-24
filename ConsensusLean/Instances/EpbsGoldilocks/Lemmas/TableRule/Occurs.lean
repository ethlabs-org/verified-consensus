module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Realizable
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Quiet
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The weighted regimes occur, for ePBS

`epbs_weighted_occurs`: the regimes of a changing validator set occur, for ePBS with any quorum rule
and any mechanism. The runs are the quiet ones of a fixed set (`Correct.realizable_quiet`), on which
no block asks for a change. That changes happen is a separate claim (`ChangesOccur`). -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks Goldilocks.TableRule

/-- **The weighted regimes occur** wherever there is room, for every mechanism. -/
theorem epbs_weighted_occurs (ep : EpbsParams) (M : Mechanism) (V : Type) [Fintype V]
    [DecidableEq V] (hr : (epbsAdvert ep).params.Room (Fintype.card V)) :
    let L := epbsLeaders ep
    let K := epbsAdvert ep
    Occurs L K (weighted L K M (epbsHost ep)) V := by
  intro L K
  have h5 : 5 ≤ Fintype.card V := Correct.room_population hr
  have h1 : 1 < K.params.β * Fintype.card V := by
    have h : (5 : ℚ) ≤ Fintype.card V := by exact_mod_cast h5
    change 1 < (1 / 3 : ℚ) * Fintype.card V
    linarith
  have zero {E : Env V} {rho : Model.Run (epbsFamily ep) E} (h : Correct.QuietRun ep V ⟨E, rho⟩)
      (hn : 1 ≤ Fintype.card V) : OnlyZero (epbsHost ep (pubOf E) hn) rho :=
    onlyZero_of_submitted h.2 fun _ _ _ hi ha x hx =>
      have ⟨w, t, _, h⟩ := epbs_submitted rho hn h.1 h.2.causal h.2.relay hi ha x hx
      ⟨w, t, h⟩
  have real : Realizable ((sysOf epbsSchema (epbsFamily ep) V).withValid (Correct.QuietRun ep V))
      ((L.progress V).withValid (Correct.QuietRun ep V)) K.contract := by
    rw [← Correct.epbsLeaders_progress]
    exact Correct.realizable_quiet hr
  exact occurs_of_realizable_on Correct.epbsLeaders_observes (fun _ h => h.1) real
    (fun _ _ q _ h => ⟨(TableRule.healthy_iff.1 h).2, fun hn =>
      quiet_faultsBelow (zero q hn) q.2 h1 (by omega)⟩)
    (fun _ q _ h => ⟨h, fun hn => quiet_noFaultyQuorum (zero q hn) q.2 (by omega)⟩)
    (fun _ _ _ _ q _ h => ⟨h, fun hn => quiet_noFaultyQuorum (zero q hn) q.2 (by omega)⟩)

end Consensus.EpbsGoldilocks
end
