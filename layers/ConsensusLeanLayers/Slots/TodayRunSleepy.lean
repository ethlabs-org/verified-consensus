module
public import ConsensusLeanLayers.Slots.TodayRunHealthy

@[expose] public section

/-! # The sleepy guarantees of today's available output, and all of them: the statements

`SleepyRun` is what the certified statement claims of a run with a sleepy majority, and of one with
an outage. `EngineCorrect` puts it together with the healthy guarantees. These are in the words and
with the numbers of the certified statement. The run is one of `compiled (goldilocks S)`, which is
the certified family (`goldilocksFamily_eq`). The differences:

* `Clean` leaves out runs with a forged signature or with a hash collision, as the certified
  statement does.
* That the *final* ledger grows is not claimed. The level says nothing about it.
* **Nothing of `AlwaysRun` is claimed**: no repeats, no invented transactions, the final ledger
  below the confirmed one, accountability, and that honest validators are not convicted.
* That the situations occur is not claimed here. The certified `GoldilocksRegimesOccur` says it of
  every stock setup.

So this promises nothing new about today's engine: what it says of these runs, the certified
statement says too, with the same numbers. What is new is the proof, which goes through the levels
of the layered model.

`Clean` asks for the stock quorum, as the certified statement does. The 9 delays until a read is
back after an outage and the outage's length of `4 k - 5` delays are the certified ones. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E)

/-- **Users who are ready read a safe ledger in a sleepy run**, after every event, as in
`SleepyRun.sleepySafe`. -/
def EngineSleepySafe (on : Bool := false) : Prop := Clean S rho on →
  Sleepy (goldilocksSleepyAdvert S) rho →
    (reads rho).ReadySafe (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0

/-- **Transactions get in in a sleepy run**, as in `SleepyRun.sleepyLive`, with the certified
latency `4 X + 6`. -/
def EngineSleepyLive (on : Bool := false) : Prop := ∀ (cap : Capability) (X : ℕ+),
  cap ≠ .final → Clean S rho on →
    Sleepy (goldilocksSleepyAdvert S) rho →
      LedOn (shapeLeaders S) (goldilocksSleepyAdvert S) rho cap X 0 rho.horizon →
        (reads rho).TxLive (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed 0
          (delays rho ((goldilocksSleepyAdvert S).params.latency cap X))

/-- **What a ready user read before an outage stays**, as in `SleepyRun.persists`: every ready user
reads it from 9 delays after the outage on. -/
def EnginePersists (on : Bool := false) : Prop := ∀ T b₀ b₁ : Time,
  Clean S rho on →
  Outage (goldilocksSleepyAdvert S) rho T b₀ b₁ →
    (reads rho).ProtectedReadyFrom (delays rho (goldilocksSleepyAdvert S).params.catchUp) .confirmed
      .confirmed T (b₁ + delays rho (goldilocksSleepyAdvert S).params.recovery)

/-- **The certified guarantees of the sleepy and the outage situation**. As in the
certified statement they ask nothing of the setup's finality delays or its timeout. -/
def EngineSleepyCorrect : Prop :=
  SleepyRun (shapeLeaders S) (goldilocksSleepyAdvert S) rho
    (Sleepy (goldilocksSleepyAdvert S) rho) (Outage (goldilocksSleepyAdvert S) rho)

/-- **The certified sleepy and healthy guarantees of today's available and stable output**: those of
`SleepyRun`, and those of `HealthyRun` for all but the final ledger. The theorem `engineCorrect`
proves this for every `Clean` run. -/
structure EngineCorrect (A : HealthyAssumptions S) : Prop where
  sleepy : EngineSleepyCorrect S rho
  healthyLive : ∀ cap g, cap ≠ .final → schema.output cap = some g → ∀ i gst,
    Healthy (healthyAdvert A) rho gst →
      LedOn (shapeLeaders S) (healthyAdvert A) rho cap i (readyFrom (healthyAdvert A) rho gst)
        rho.horizon →
        (reads rho).TxLive (delays rho (healthyAdvert A).params.catchUp) g
          (healFrom (healthyAdvert A) rho cap i gst)
          (delays rho ((healthyAdvert A).params.latency cap i))
  healedSafe : ∀ cap g, cap ≠ .final → schema.output cap = some g → ∀ i gst,
    Healthy (healthyAdvert A) rho gst →
      LedOn (shapeLeaders S) (healthyAdvert A) rho cap i (readyFrom (healthyAdvert A) rho gst)
        (healFrom (healthyAdvert A) rho cap i gst) →
        (reads rho).ReadySafe (delays rho (healthyAdvert A).params.catchUp) g
          (healFrom (healthyAdvert A) rho cap i gst)

end Consensus.Layers.Slots.TodayRun
end
