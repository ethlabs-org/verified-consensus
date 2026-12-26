module
public import ConsensusLeanTest.Layers.Slots.TodayRunSleepy

@[expose] public section

/-! # The final ledger of today's engine grows: the statement

`EngineCorrect` leaves out one part of `HealthyRun`: that transactions reach the *final* ledger.
Here it is, in the words of the certified statement. With it the runs of today's engine have all
certified guarantees of the sleepy, the outage and the healthy situation (`EngineComplete`). The
proof is in `TodayRunFinalProof`.

It holds with optimistic confirmation on or off, as for the other ledgers. The latency is 3 delays
longer than the certified one, so that one advert (`ourAdvert`) serves all ledgers. By the
paper level 1 delay more would do (`Today.FinalityGrows`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

/-- **Transactions reach the final ledger of every ready reader** from the heal point on, as in
`HealthyRun.healthyLive`, if the leaders of `finalWindow A` come until the end of the run: in every
`X` slots a pattern of four leaders starts, `finalSlots` slots apart. The latency is
`4 (X + 3 finalSlots) + 4` delays, and the certified one `4 (X + 3 finalSlots) + 1`. In both
statements the delay in which a transaction spreads comes on top. -/
def EngineFinalLive (on : Bool := false) : Prop := ∀ (A : ContractAssumptions S)
  (X : (goldilocksAdvert A).Idx) (gst : Time), Clean S rho on →
    Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst →
    LedOn (shapeLeaders S) (goldilocksAdvert A) rho .final X
      (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
      (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) .finalized
        (healFrom (goldilocksAdvert A) rho .final X gst)
        (delays rho (4 * ((X.1 : Nat) + 3 * A.finalSlots) + 4))

/-- **All certified guarantees of the sleepy, the outage and the healthy situation**, for all
ledgers, with our latency. Every `Clean` run has them (`engineComplete`). Nothing of `AlwaysRun` is
claimed. -/
structure EngineComplete (A : ContractAssumptions S) : Prop where
  sleepy : SleepyRun (shapeLeaders S) (ourAdvert A) rho
    (Sleepy (shapeLeaders S) (ourAdvert A) rho) (Outage (shapeLeaders S) (ourAdvert A) rho)
  healthy : HealthyRun (shapeLeaders S) (ourAdvert A) rho
    (Healthy (shapeLeaders S) (ourAdvert A) rho)

end Consensus.Layers.Slots.TodayRun
end
