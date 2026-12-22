module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineRepresentation
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Healing

@[expose] public section

set_option autoImplicit false
namespace Consensus.Goldilocks.Generic
open Shape Blocks Generic
variable {P : Params} {A : NodeAC P} {O : OutputSchema} {Info : Type}
  [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V}

variable {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat}

/-- Regime transport to the run map: the service form `SleepyServicePrefix` of a sleepy run at the
local look-ahead, and ready reads. -/
structure RegimeTransport (M : RunMap rho payload) (K : Contract ProgressReq)
    {fgHold : Time} (C : ACCorrectLocal A M.signer fgHold) : Prop where
  sleepy : rho.ExecutionValid → ¬ rho.HashCollision →
    (Sys F V).Sleepy (shapeProgress F V).toExternal K ⟨E, rho⟩ →
    SleepyServicePrefix C M.trace M.honest E.ΔAC C.look rho.horizon
  ready : ∀ c v i, i ≤ rho.events.length → rho.point.Ready c v (rho.cutTime i) →
    ReadyRead M c (M.validator.symm v) (M.cut i) (rho.cutTime i)

/-- **Healthy from GST `gst`, for any quorum rule**: synchrony, every honest validator awake, slow
messages within their bound, healthy committees, and the facts about the quorum rule. Outside the
committee clause it counts no validators. The quorum facts hold from the start of the run, not only
from `gst`; a protocol instance derives them from its own bound on the faults. -/
structure HealthyFacts (M : RunMap rho payload) (K : Contract ProgressReq) (gst : Time) :
    Prop where
  sync : ((Sys F V).log ⟨E, rho⟩).PSync ((Sys F V).pt ⟨E, rho⟩) gst
  awake : ∀ v t, max gst 0 ≤ t → t ≤ rho.horizon → rho.point.HonestAt v t → E.awake v t = true
  slow : ((Sys F V).log ⟨E, rho⟩).SlowWithin ((Sys F V).pt ⟨E, rho⟩)
    ((K.params.slowDelay : Time) * E.ΔAC) gst
  committee : ((Sys F V).pt ⟨E, rho⟩).CommitteeHealthyOn
    ((shapeProgress F V).toExternal.selected ((Sys F V).pt ⟨E, rho⟩).env
      ((shapeProgress F V).toExternal.ext ⟨E, rho⟩)) K.params.βK (max gst 0) rho.horizon
  quorum : QuorumFacts M.trace M.honest rho.horizon

structure ProposalProgressTransport (M : RunMap rho payload) : Prop where
  proposal : ∀ B k, M.trace.ProposesAt B.proposer k B →
    B.proposer ∈ M.honest (M.trace.time k) →
    Shape.HonestProposal rho (M.trace.time k) (M.keyIndex B.proposer) (M.header B)

structure OutagePolicy (M : RunMap rho payload) where
  point : EnvPoint (Fin P.n)
  binding : RunPointBinding M.trace M.honest point
  horizon : point.horizon = rho.horizon

structure OutageTransport (M : RunMap rho payload) (D : OutagePolicy M)
    (K : Contract ProgressReq) : Prop where
  participation : rho.ExecutionValid → ∀ T b₀ b₁,
    (Sys F V).Outage (shapeProgress F V).toExternal K T b₀ b₁ ⟨E, rho⟩ →
    D.point.EtaSleepyOn K.params.θ ((K.params.η : Time) * E.ΔAC)
      (max ((Sys F V).cDur K ⟨E, rho⟩) ((K.params.η : Time) * E.ΔAC - 1))
      ((Sys F V).aheadDur K ⟨E, rho⟩) 0 D.point.horizon ∧
    ∀ δ, 0 ≤ δ → δ ≤ (K.params.η : Time) * E.ΔAC →
      D.point.CommitteeSleepyOn (fun t => M.committee (max 0 (t - δ))) K.params.θ
        ((K.params.η : Time) * E.ΔAC)
        (max ((Sys F V).cDur K ⟨E, rho⟩) ((K.params.η : Time) * E.ΔAC - 1))
        ((Sys F V).committeeAheadDur K ⟨E, rho⟩) 0 D.point.horizon

end Consensus.Goldilocks.Generic
