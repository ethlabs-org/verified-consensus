module
public import ConsensusLeanTest.Layers.Slots.TodayRenewal
public import ConsensusLeanTest.Layers.Slots.TodayRunObligations

@[expose] public section

/-! # The healthy guarantees of today's available output: the statements

`HealthyRun` is what the certified statement claims of a healthy run. It has two parts. Here they
are for the output `confirmed`, which serves the available and the stable capability, in the words
and with the numbers of the certified statement, but for two things:

* `Clean` leaves out runs in which a forged signature or a hash collision occurs, as the certified
  statement does. With optimistic confirmation `on`, it also leaves out committees of a single
  member.
* Transactions take up to `4 X + 10` delays from their submission, and there up to `4 X + 7`.

`ReadySafe` is about reads at every event, also between two events of one time. So it says more
than `EngineShownSafe`, which reads at the end of a time. `TxLive` reads there too. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

/-- **Users who are ready read a safe ledger from the heal point on**, as in
`HealthyRun.healedSafe`: any two reads are compatible, and what one node shows only grows. -/
def EngineHealedSafe (on : Bool := false) : Prop := ∀ (A : ContractAssumptions S) (cap : Capability)
  (X : (goldilocksAdvert A).Idx) (gst : Time), cap ≠ .final → Clean S rho on →
    Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst →
      LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap X
        (readyFrom (goldilocksAdvert A) rho gst) (healFrom (goldilocksAdvert A) rho cap X gst) →
        (reads rho).ReadySafe (delays rho (goldilocksAdvert A).params.catchUp) .confirmed
          (healFrom (goldilocksAdvert A) rho cap X gst)

/-- **Transactions reach every ready reader** from the heal point on, as in
`HealthyRun.healthyLive`, if leaders come until the end of the run. The latency is `4 X + 9` delays
instead of `4 X + 6`. In both statements the delay in which a transaction spreads comes on top. -/
def EngineHealthyLive (on : Bool := false) : Prop := ∀ (A : ContractAssumptions S)
  (cap : Capability)
  (X : (goldilocksAdvert A).Idx) (gst : Time), cap ≠ .final → Clean S rho on →
    Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst →
      LedOn (shapeLeaders S) (goldilocksAdvert A) rho cap X
        (readyFrom (goldilocksAdvert A) rho gst) rho.horizon →
        (reads rho).TxLive (delays rho (goldilocksAdvert A).params.catchUp) .confirmed
          (healFrom (goldilocksAdvert A) rho cap X gst) (delays rho (4 * (X.1 : Nat) + 9))

end Consensus.Layers.Slots.TodayRun
end
