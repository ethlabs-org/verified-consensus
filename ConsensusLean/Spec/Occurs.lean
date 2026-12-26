module
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Spec.Problem.Activity

@[expose] public section

/-! # The regimes occur

`Occurs L K R V`: the regimes `R` are not empty. Runs without a forged signature or a hash collision
exist in each, with static and with growing faults, and with a transaction or a read at stake.
`SleepyOccurs L K R V` is the part about the sleepy and outage regimes. -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

/-- Three regimes, for every run of a family. -/
structure Regimes (F : ProtocolFamily O) where
  healthy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Run F E → Time → Prop
  sleepy : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Run F E → Prop
  outage : ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Env V}, Run F E → Time → Time → Time → Prop

/-- The regimes of this file. -/
def regimes (L : Leaders F) (K : Advert) : Regimes F :=
  ⟨Healthy L K, Sleepy L K, Outage L K⟩

/-! ## The regimes occur -/

section Occurs

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A run at message delay `Δ` in which cryptography did not fail. -/
def CleanAt (Δ : Time) (rho : Run F E) : Prop :=
  E.ΔAC = Δ ∧ rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- The adversary is static and present: the same validators are faulty throughout, at least one
validator is faulty and at least one is honest. -/
def StaticFaults (p : EnvPoint V) : Prop :=
  p.ConstantFaults ∧ (p.faultyAt 0).Nonempty ∧ (p.honestAt 0).Nonempty

variable (L : Leaders F) (K : Advert) (R : Regimes F) (rho : Run F E)

/-- A sleepy run on which the leader pattern of `cap` at `i` recurs throughout. -/
def SleepyLed (cap : Capability) (i : K.Idx) : Prop :=
  R.sleepy rho ∧ LedOn L K rho cap i 0 rho.horizon

/-- A run healthy from GST `g` on which the leader pattern of `cap` at `i` recurs from the first
ready time on. No message arrives before `g`; every honest send reaches each awake honest node at
the next time after both the send and `g`, and at every later one. Transactions are relayed at
once throughout (`CommLog.EagerFrom`). -/
def HealthyLed (cap : Capability) (i : K.Idx) (g : Time) : Prop :=
  rho.log.EagerFrom rho.point g ∧ R.healthy rho g ∧
    LedOn L K rho cap i (readyFrom K rho g) rho.horizon

/-- An honest validator sends an ordinary message in the outage, at least one message delay before
the outage ends. Another honest validator has not seen it, alone or inside another message, at any
time before the outage ends. Both are awake throughout. -/
def LateMessage (b₀ b₁ : Time) : Prop :=
  ∃ v w o t, v ≠ w ∧ b₀ ≤ t ∧ t + E.ΔAC ≤ b₁ ∧ rho.log.sent v o t ∧ ¬ rho.log.slow o ∧
    (∀ u ∈ [v, w], rho.point.HonestAt u rho.horizon ∧ rho.point.AwakeOnClosed u 0 rho.horizon) ∧
    ∀ i ≤ rho.events.length, rho.cutTime i < b₁ → o ∉ rho.ViewIdx w i

/-- `u` is ready at `T` and reads a transaction in the stable output that was submitted by then to
an honest, awake validator. For a protocol without a stable output only the readiness is left, as in
the guarantee `SleepyRun.persists`. -/
def ReadsSomething (T : Time) (u : V) : Prop :=
  rho.point.Ready (delays rho K.params.catchUp) u T ∧
    ∀ g, O.output .stable = some g → ∃ x ∈ (reads rho).readAt g u T, rho.point.SubmittedToSome x T

end Occurs

/-- **The sleepy and outage regimes occur** among the validators `V`: at every message delay above
1, each holds on some clean run, with a transaction or a read at stake (`TxLiveActive`,
`OutageActive`). Each occurs both with a static adversary (`StaticFaults`) and with one that
compromises a validator while its transaction or its stable read is still owed protection
(`GrowthActive`, and the last lines of `outageGrowth`). `sleepy` and `sleepyGrowth` range over every
capability. For the final one they show only that such runs exist, not that anything becomes
final. -/
structure SleepyOccurs (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop where
  sleepy : ∀ cap i (Δ : Time), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt Δ rho ∧ StaticFaults rho.point ∧ SleepyLed L K R rho cap i ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) 0 (delays rho (K.params.latency cap i))
  sleepyGrowth : ∀ cap i (Δ : Time), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt Δ rho ∧ SleepyLed L K R rho cap i ∧
      GrowthActive (delays rho K.params.catchUp) 0 (delays rho (K.params.latency cap i)) rho.point
  /-- The sleepy guarantees cover very low participation: each available or stable output is served,
  at an index chosen before the delay, with at most `k` honest validators awake at any time, for
  every `k ≥ 2` at which `k` ready validators beat one faulty one at threshold `θ`. -/
  fewAwake : ∀ cap, cap ≠ .final → (O.output cap).isSome →
    ∀ k : Nat, 2 ≤ k → K.params.θ * ((k : ℚ) + 1) < (k : ℚ) →
      ∃ i, ∀ Δ : Time, 1 < Δ → ∃ (E : Env V) (rho : Run F E),
        CleanAt Δ rho ∧ StaticFaults rho.point ∧ SleepyLed L K R rho cap i ∧
        rho.point.TxLiveActive (delays rho K.params.catchUp) 0
          (delays rho (K.params.latency cap i)) ∧ rho.point.AwakeAtMost k
  /-- An outage armed as late as wished, in which a message is late. Before it, `u` is ready and, if
  the protocol has a stable output, reads a submitted transaction as stable. -/
  outage : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u
  /-- Such an outage whose protected source `u` is compromised at `κ`, with a reader ready after
  both that and the recovery point. -/
  outageGrowth : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      CleanAt Δ rho ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething K rho T u ∧ T < κ ∧ u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t

/-- **The regimes occur** among the validators `V`: the sleepy and outage regimes (`SleepyOccurs`),
and in the same way the healthy one, with a transaction and a read at stake (`TxLiveActive`,
`SafeActive`). -/
structure Occurs (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop extends SleepyOccurs L K R V where
  /-- After the heal point a transaction is owed, two readers are ready together, and one of them is
  ready again later. -/
  healthy : ∀ cap i (Δ g : Time), 1 < Δ → 0 ≤ g →
    ∃ (E : Env V) (rho : Run F E),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ HealthyLed L K R rho cap i g ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
        (delays rho (K.params.latency cap i)) ∧
      SafeActive (delays rho K.params.catchUp) (healFrom K rho cap i g) rho.point
  healthyGrowth : ∀ cap i (Δ g : Time), 1 < Δ → 0 ≤ g →
    ∃ (E : Env V) (rho : Run F E), CleanAt Δ rho ∧ HealthyLed L K R rho cap i g ∧
      GrowthActive (delays rho K.params.catchUp) (healFrom K rho cap i g)
        (delays rho (K.params.latency cap i)) rho.point

end Consensus

end
