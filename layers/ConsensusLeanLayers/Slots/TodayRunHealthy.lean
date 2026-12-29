module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyAssumptions
public import ConsensusLean.Instances.Goldilocks.Results.Spec.CanonicalTrace
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
public import ConsensusLeanLayers.Slots.TodayRunObligations

@[expose] public section

/-! # The healthy guarantees of today's available output: the statements

`HealthyRun` is what the certified statement claims of a healthy run. It has two parts. Here they
are for the output `confirmed`, which serves the available and the stable capability, in the words
and with the numbers of the certified statement.

`Clean` leaves out runs in which a forged signature or a hash collision occurs, as the certified
statement does.

`ReadySafe` is about reads at every event, also between two events of one time. So it says more
than `EngineShownSafe`, which reads at the end of a time. `TxLive` reads there too. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

/-- **Users who are ready read a safe ledger from the heal point on**, as in
`HealthyRun.healedSafe`: any two reads are compatible, and what one node shows only grows. -/
def EngineHealedSafe (on : Bool := false) : Prop := ∀ (A : HealthyAssumptions S) (cap : Capability)
  (X : (healthyAdvert A).Idx) (gst : Time), cap ≠ .final → Clean S rho on →
    Healthy (healthyAdvert A) rho gst →
      LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
        (readyFrom (healthyAdvert A) rho gst) (healFrom (healthyAdvert A) rho cap X gst) →
        (reads rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) .confirmed
          (healFrom (healthyAdvert A) rho cap X gst)

/-- **Transactions reach every ready reader** from the heal point on, as in
`HealthyRun.healthyLive`, if leaders come until the end of the run. The latency is the certified
`4 X + 6` delays. The delay in which a transaction spreads comes on top. -/
def EngineHealthyLive (on : Bool := false) : Prop := ∀ (A : HealthyAssumptions S)
  (cap : Capability)
  (X : (healthyAdvert A).Idx) (gst : Time), cap ≠ .final → Clean S rho on →
    Healthy (healthyAdvert A) rho gst →
      LedOn (shapeLeaders S) (healthyAdvert A) rho cap X
        (readyFrom (healthyAdvert A) rho gst) rho.horizon →
        (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) .confirmed
          (healFrom (healthyAdvert A) rho cap X gst)
          (delays rho ((healthyAdvert A).params.latency cap X))

end Consensus.Layers.Slots.TodayRun
end
