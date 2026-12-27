module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Concrete.Endpoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.HealthyFacts
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Shape.Payload
import ConsensusLean.Lemmas.Shape.Trace

public section

/-! # Finality on a run that is led in time

`goldilocks_healthyCorrect` asks for a fixed pattern of honest leaders. The final ledger needs less:
in every window the honest leaders may be anywhere, as long as they come in time
(`Blocks.LedInTime`), as with leaders that are drawn at random. -/

namespace Consensus.Goldilocks.Growing
open Model AsChainShape Shape Simulation

/-- From GST `gst` on, the run is led in time for the healthy assumptions `A`: some start in every
`X` slots has honest, ready leaders that come in time, within `A.span` slots. The pattern of `A`
plays no part. -/
abbrev RunLedInTime {S : Setup} (A : HealthyAssumptions S) {F : ProtocolFamily schema}
    (L : Leaders F) {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (rho : Model.Run F E)
    (X : (healthyAdvert A).Idx) (gst : Time) : Prop :=
  Blocks.LedInTime rho.point rho.key (fun s => rho.sel (L.role (pubOf E) s)) (L.grid (pubOf E))
    A.finalSlots S.δt A.span X.1 1 (delays rho (healthyAdvert A).params.catchUp)
    (readyFrom (healthyAdvert A) rho gst) rho.horizon

/-- **The final ledger is live on every healthy run that is led in time**: from the heal point on, a
transaction is final for every ready reader `4(X + A.span) + 1` delays after it was submitted to an
honest node (and one delay to arrive), or cryptography failed. -/
theorem goldilocks_finalLive_of_ledInTime (S : Setup)
    (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn) (A : HealthyAssumptions S) {V : Type} [Fintype V]
    [DecidableEq V] {E : Env V} (rho : Model.Run (goldilocksFamily S) E)
    (hs : rho.StructuralValid) (g : schema.Id) (hg : schema.output .final = some g)
    (X : (healthyAdvert A).Idx) (gst : Time) (healthy : Healthy (healthyAdvert A) rho gst)
    (led : RunLedInTime A (goldilocksLeaders S) rho X gst) :
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) g
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X)) ∨
      rho.Forgery ∨ rho.HashCollision := by
  have : S.Stock := ⟨hq⟩
  refine (iff_compiled S fun F L => ∀ rho : Model.Run F E, rho.StructuralValid →
    Healthy (healthyAdvert A) rho gst → RunLedInTime A L rho X gst →
    (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) g
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X)) ∨
      rho.Forgery ∨ rho.HashCollision).2 (fun rho hs healthy led => ?_) rho hs healthy led
  refine or_failure_of_valid hs fun hv hc => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · -- without validators nothing is submitted
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    exact fun x t t' _ _ _ v => isEmptyElim v
  have facts : Generic.HealthyFacts (goldilocksRunMap S rho hn hv) (Obligations.K S A) gst :=
    goldilocks_healthyFacts (by norm_num [Params.standard])
      ((healthy_iff (K := healthyAdvert A) rho gst).2 healthy)
  have led' : Obligations.FinalLed S A V ⟨E, rho⟩ X gst := by
    simp only [RunLedInTime, shapeLeaders_role, shapeLeaders_grid] at led
    exact led
  have h := (Obligations.Growing.finalLive_of_ledInTime S A rho hn hv g hg X gst facts
    led').resolve_right hc
  have e : reads rho = (chainTrace rho).map Blocks.ledgerOf := ledgerTrace rho
  rw [e]
  exact proposalLive_txLive hv (Obligations.meetsObligations_admissible S A).catchUp_pos healthy.1
    (gst_le_heal (Obligations.K S A) rho .final X gst) h

end Consensus.Goldilocks.Growing
end
