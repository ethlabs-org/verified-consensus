module
public import ConsensusLean.Milestones.TimelyLeaders
public import ConsensusLeanLayers.Slots.TodayRunSleepy

@[expose] public section

/-! # The final ledger of today's engine grows: the statement

`EngineCorrect` leaves out one part of `HealthyRun`: that transactions reach the *final* ledger.
Here it is, in the words of the certified statement. With it the runs of today's engine have all
certified guarantees of the sleepy, the outage and the healthy situation (`EngineComplete`). The
proof is in `TodayRunFinalProof`.

It holds with optimistic confirmation on or off, as for the other ledgers. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

/-- **Transactions reach the final ledger of every ready reader** from the heal point on, as in
`HealthyRun.healthyLive`, if the leaders of the pattern `A.leaders` come until the end of the run:
in every `X` slots such a pattern starts. The certified pattern has four leaders, `finalSlots` slots
apart. The latency is `4 (X + A.span) + 1` delays: the last leader's block reaches the reader a
delay after its slot began. The delay in which a transaction spreads comes on top. -/
def EngineFinalLive (on : Bool := false) : Prop := ∀ (A : HealthyAssumptions S)
  (X : (healthyAdvert A).Idx) (gst : Time), Clean S rho on →
    Healthy (healthyAdvert A) rho gst →
    LedOn (shapeLeaders S) (healthyAdvert A) rho .final X
      (readyFrom (healthyAdvert A) rho gst) rho.horizon →
      (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .finalized
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X))

/-- **The leaders of a run come in time** (`Blocks.LedInTime`), from the time on when its users are
ready: in every `X` slots a window starts whose honest leaders leave every height before its
timeout. They may be in other slots in each window, as with leaders drawn at random. A pattern of
leaders as in `EngineFinalLive` is one case (`led_timely`). -/
def LedTimely (A : HealthyAssumptions S) (X : (healthyAdvert A).Idx) (gst : Time) : Prop :=
  Blocks.LedInTime rho.point rho.key (fun s => rho.sel (.proposer s))
    (goldilocks S (pubOf E)).skel.grid A.finalSlots S.δt A.span X.1 1
    (delays rho (healthyAdvert A).params.catchUp) (readyFrom (healthyAdvert A) rho gst) rho.horizon

/-- **The final ledger grows when leaders come in time**, wherever their slots are. -/
def EngineFinalTimely (on : Bool := false) : Prop := ∀ (A : HealthyAssumptions S)
  (X : (healthyAdvert A).Idx) (gst : Time), Clean S rho on → Healthy (healthyAdvert A) rho gst →
    LedTimely S rho A X gst →
      (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .finalized
        (healFrom (healthyAdvert A) rho .final X gst)
        (delays rho ((healthyAdvert A).params.latency .final X))

/-- **All certified guarantees of the sleepy, the outage and the healthy situation**, for all
ledgers. Every `Clean` run has them (`engineComplete`). Nothing of `AlwaysRun` is
claimed. -/
structure EngineComplete (A : HealthyAssumptions S) : Prop where
  sleepy : EngineSleepyCorrect S rho
  healthy : HealthyRun (shapeLeaders S) (healthyAdvert A) rho
    (Healthy (healthyAdvert A) rho)

end Consensus.Layers.Slots.TodayRun
end
