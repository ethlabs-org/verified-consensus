module
public import ConsensusLeanTest.Layers.Modules.Generic.Engine
public import ConsensusLean.Spec.Problem.Activity

@[expose] public section

/-! # What a protocol assumes can happen

`Occurs K V`: among the validators `V` there are runs in every regime, with the luck that the
protocol asks for, without a failure of cryptography, and with a read or a transaction at stake. A
protocol that asks for an impossible draw fails this. Each regime occurs with fixed faults, and with
a validator that becomes faulty while a claim is still owed. As today (`ConsensusLean/Spec/Occurs`),
without slots and proposers. -/

namespace Consensus.Layers.Modules.Engine

open Model

variable {O : OutputSchema} {F : ProtocolFamily O}

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (K : Offer F) (rho : Run F E)

/-- A run with message delay `Δ` in which cryptography did not fail. -/
def CleanAt (Δ : Time) : Prop :=
  E.ΔAC = Δ ∧ rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- The same validators are faulty throughout; there are faulty and honest ones. -/
def FixedFaults : Prop := rho.point.ConstantFaults ∧ (rho.point.faultyAt 0).Nonempty ∧
  (rho.point.honestAt 0).Nonempty

/-- A sleepy run with luck throughout. -/
def SleepyLucky (c : Capability) (i : K.Version) : Prop :=
  Sleepy K rho ∧ Drawn rho (K.luck c i) 0 rho.horizon

/-- A healthy run with luck, in which nothing arrives before `g` and everything soon after. -/
def HealthyLucky (c : Capability) (i : K.Version) (g : Time) : Prop :=
  rho.log.EagerFrom rho.point g ∧ Healthy K rho g ∧
    Drawn rho (K.luck c i) (readyFrom K rho g) rho.horizon

/-- A transaction is owed after `t`. -/
def TxOwed (c : Capability) (i : K.Version) (t : Time) : Prop :=
  rho.point.TxLiveActive (delays rho K.catchUp) t (delays rho (K.latency c i))

/-- A transaction and a read are owed after `t`, and a validator becomes faulty meanwhile. -/
def FaultMeanwhile (c : Capability) (i : K.Version) (t : Time) : Prop :=
  GrowthActive (delays rho K.catchUp) t (delays rho (K.latency c i)) rho.point

/-- An outage after a read at `T ≥ d`, with a node to protect and one that reads later. -/
def OutageOwed (N : OutageNumbers) (d T b₀ b₁ : Time) : Prop := Outage K rho N T b₀ b₁ ∧ d ≤ T ∧
  OutageActive (delays rho K.catchUp) (delays rho N.recovery) T b₀ b₁ rho.point

end Run

/-- **The regimes occur.** -/
structure Occurs (K : Offer F) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  sleepy : ∀ c i (Δ : Time), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt rho Δ ∧ FixedFaults rho ∧ SleepyLucky K rho c i ∧ TxOwed K rho c i 0
  sleepyGrowth : ∀ c i (Δ : Time), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt rho Δ ∧ SleepyLucky K rho c i ∧ FaultMeanwhile K rho c i 0
  /-- Sleepy covers runs with very few validators awake. -/
  fewAwake : ∀ c, c ≠ .final → (O.output c).isSome → ∀ k : Nat, 2 ≤ k →
    K.θ * ((k : ℚ) + 1) < (k : ℚ) → ∃ i, ∀ Δ : Time, 1 < Δ → ∃ (E : Env V) (rho : Run F E),
      CleanAt rho Δ ∧ FixedFaults rho ∧ SleepyLucky K rho c i ∧ TxOwed K rho c i 0 ∧
        rho.point.AwakeAtMost k
  healthy : ∀ c i (Δ g : Time), 1 < Δ → 0 ≤ g → ∃ (E : Env V) (rho : Run F E),
    CleanAt rho Δ ∧ FixedFaults rho ∧ HealthyLucky K rho c i g ∧
      TxOwed K rho c i (healFrom K rho c i g) ∧
      SafeActive (delays rho K.catchUp) (healFrom K rho c i g) rho.point
  healthyGrowth : ∀ c i (Δ g : Time), 1 < Δ → 0 ≤ g → ∃ (E : Env V) (rho : Run F E),
    CleanAt rho Δ ∧ HealthyLucky K rho c i g ∧ FaultMeanwhile K rho c i (healFrom K rho c i g)
  outage : ∀ (h : (O.output .stable).isSome) (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), CleanAt rho Δ ∧ FixedFaults rho ∧
      OutageOwed K rho (K.outage h) (k * Δ) T b₀ b₁
  /-- The node whose read is protected becomes faulty at `κ`. -/
  outageGrowth : ∀ (h : (O.output .stable).isSome) (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time), CleanAt rho Δ ∧
      OutageOwed K rho (K.outage h) (k * Δ) T b₀ b₁ ∧ ReadyAt K rho u T ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧ ∃ w t, b₁ + delays rho (K.outage h).recovery ≤ t ∧ κ ≤ t ∧
        t ≤ rho.horizon ∧ ReadyAt K rho w t

end Consensus.Layers.Modules.Engine
end
