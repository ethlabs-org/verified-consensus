module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Continuation.LiveAfter
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Problem.Facts.CorrectProtocol
import ConsensusLean.Lemmas.Problem.Facts.Network

public section

/-! # Continued liveness after a hand-over

`handover_txLive`, the `continuedLive` claim of `ContinuedRun` for Goldilocks on the compiled shape,
for a hand-over at `T` within the horizon. The run is healthy up to `T`, so its deadlines up to `T`
are those of the healthy prefix (`healthyLive_prefix`); the deadlines after `T` come from the seeded
proposal liveness (`handover_live_after`). -/

namespace Consensus.Goldilocks

open AsChainShape
open Blocks Shape

/-- **Continued liveness of a run that hands over within its horizon** (the field `continuedLive` of
`ContinuedRun`), on the compiled shape. -/
theorem handover_txLive (S : Setup) [hS : S.Stock] (A : ContractAssumptions S) {V : Type}
    [Fintype V] [DecidableEq V] {E : Env V} {rho : Model.Run (compiled (goldilocks S)) E}
    (hv : rho.ExecutionValid) (hx : ¬ rho.HashCollision) {gst T : Time}
    (hh : Handover (shapeLeaders S) (goldilocksAdvert A) rho gst T) (hT : T ≤ rho.horizon)
    {cap : Capability} (hcap : cap ≠ .final) {g : schema.Id} (hg : schema.output cap = some g)
    {i : (goldilocksAdvert A).Idx} (hhT : healFrom (goldilocksAdvert A) rho cap i gst ≤ T)
    (hp : LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap i
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon) :
    (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) g
      (healFrom (goldilocksAdvert A) rho cap i gst)
      (delays rho ((goldilocksAdvert A).params.latency cap i)) := by
  replace hcap : cap = .available ∨ cap = .stable := by cases cap <;> simp_all
  have h0 : 0 ≤ healFrom (goldilocksAdvert A) rho cap i gst :=
    add_nonneg (le_max_right gst 0) (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le)
  have hK := hh.healthyCommittee
  rw [← selected_eq (shapeLeaders_observes S) rho] at hK
  have before := ((Growing.goldilocks_system_correct S hS.quorum_eq A V).healthyLive_prefix hg
    ⟨E, rho⟩ hv i gst (h0.trans hhT) hT
    (((Model.sysOf_delivers_iff rho _ _).2 hh.sync).reindex (f := id) (fun _ => le_rfl)
      (fun _ => rfl) hT)
    hh.healthy ((Model.sysOf_arrives_iff rho (Model.sysOf_log_slow rho) _ _).2 hh.slow) hK
    (by
      rw [← shapeLeaders_progress]
      exact PatternRecurrence.mono hp le_rfl hT)).resolve_right hx
  intro x t t' hs hst hth v hr
  rcases le_or_gt t' T with h | h
  · exact before x t t' hs hst h v hr
  · exact handover_live_after S A hv hx hh hcap hg hhT hp x t t' hs hst h hth v hr

end Consensus.Goldilocks

end
