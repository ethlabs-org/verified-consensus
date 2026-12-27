module
public import ConsensusLeanTest.Layers.Execution.Model
public import ConsensusLean.Spec.Correct
public import ConsensusLean.Spec.Problem.Activity

@[expose] public section

/-! # The situations of the execution model occur

`Correct` says what holds in a sleepy run, in a healthy run and through an outage. This file says
that such runs exist, so that no guarantee is empty: at every message delay above 1, each situation
holds on some run in which cryptography holds, with the luck that progress needs and with something
at stake.

**What these occurrences do not say.** They are today's, and `Generic/Correct` asks for more: that
the transaction is new, that it was offered after the run had recovered, and that the run goes past
a missed duty. In return they ask that the transaction
travels, since its reader never gets it by submission, that no message arrives before `g`, that
somebody is faulty, and that in the outage an honest node sleeps and a message comes late.

Each situation occurs twice: with a static adversary, and with one that takes over a validator
while its transaction or its stable read is still owed protection.

`ModelSame` proves that this is today's `Occurs` (`occurs_same`). -/

namespace Consensus.Layers.Model

open Consensus.Model

variable {O : OutputSchema} {F : ProtocolFamily O} {Idx : Type}

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A run at message delay `Δ` that follows the rules, in which cryptography holds. -/
def CleanAt (Δ : Int) (rho : Run F E) : Prop :=
  E.ΔAC = Δ ∧ rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- The adversary is static and present: the same validators are faulty throughout, at least one
is faulty and at least one is honest. -/
def Static (rho : Run F E) : Prop :=
  rho.point.ConstantFaults ∧ (rho.point.faultyAt 0).Nonempty ∧ (rho.point.honestAt 0).Nonempty

/-- **A message is late in the outage**: an honest validator sends it, not marked as slow, at least
one message delay before the outage ends, and another honest one has not seen it at any time before
the end. Both are awake throughout. -/
def LateMessage (rho : Run F E) (b₀ b₁ : Int) : Prop :=
  ∃ v w o t, v ≠ w ∧ b₀ ≤ t ∧ t + E.ΔAC ≤ b₁ ∧ rho.log.sent v o t ∧ ¬ rho.log.slow o ∧
    (∀ u ∈ [v, w], rho.point.HonestAt u rho.horizon ∧ rho.point.AwakeOnClosed u 0 rho.horizon) ∧
    ∀ i ≤ rho.events.length, rho.cutTime i < b₁ → o ∉ rho.ViewIdx w i

/-- **Node `u` reads something at `T`**: it is ready, and the stable ledger that it reads, if the
protocol has one, has a transaction that was given to an honest node by then. -/
def ReadsSomething (c : Int) (rho : Run F E) (T : Int) (u : V) : Prop :=
  rho.point.Ready c u T ∧
    ∀ g, O.output .stable = some g → ∃ x ∈ (reads rho).readAt g u T, rho.point.SubmittedToSome x T

end Run

/-- **The situations occur** among the validators `V`, for a protocol with the draw `D`, the pace
`p` and the numbers `n`. -/
structure Occurs (F : ProtocolFamily O) (D : Service → Draw F Idx) (p : Service → Pace Idx)
    (n : Numbers) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  /-- A sleepy and lucky run, with a transaction owed. -/
  sleepy : ∀ s i (Δ : Int), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt Δ rho ∧ Static rho ∧ Sleepy (D s) n.sleepy rho ∧
      (D s).lucky i 0 rho.horizon (drawn rho) ∧
      rho.point.TxLiveActive (n.sleepy.catchUp * E.ΔAC) 0 ((p s).latency i * E.ΔAC)
  sleepyGrowth : ∀ s i (Δ : Int), 1 < Δ → ∃ (E : Env V) (rho : Run F E),
    CleanAt Δ rho ∧ Sleepy (D s) n.sleepy rho ∧ (D s).lucky i 0 rho.horizon (drawn rho) ∧
      GrowthActive (n.sleepy.catchUp * E.ΔAC) 0 ((p s).latency i * E.ΔAC) rho.point
  /-- The sleepy guarantees cover very low participation: each available or stable ledger is
  served, at a pace chosen before the delay, with at most `k` honest validators awake at any time,
  for every `k ≥ 2` at which `k` ready validators beat one faulty one. -/
  fewAwake : ∀ s, s ≠ .final → (O.output (cap s)).isSome →
    ∀ k : Nat, 2 ≤ k → n.sleepy.share * ((k : ℚ) + 1) < (k : ℚ) →
      ∃ i, ∀ Δ : Int, 1 < Δ → ∃ (E : Env V) (rho : Run F E),
        CleanAt Δ rho ∧ Static rho ∧ Sleepy (D s) n.sleepy rho ∧
        (D s).lucky i 0 rho.horizon (drawn rho) ∧
        rho.point.TxLiveActive (n.sleepy.catchUp * E.ΔAC) 0 ((p s).latency i * E.ΔAC) ∧
        rho.point.AwakeAtMost k
  /-- A run that is healthy from `g`, in which no message arrives before `g` and every one right
  after. Once it has recovered a transaction is owed, two readers are ready together, and one of
  them is ready again later. -/
  healthy : ∀ s i (Δ g : Int), 1 < Δ → 0 ≤ g → ∃ (E : Env V) (rho : Run F E),
    let S := system F E n.sleepy.catchUp
    CleanAt Δ rho ∧ Static rho ∧ rho.log.EagerFrom rho.point g ∧
      Healthy (D s) n.healthy rho g ∧
      (D s).lucky i ((p s).started S rho g) rho.horizon (drawn rho) ∧
      rho.point.TxLiveActive (n.sleepy.catchUp * E.ΔAC) ((p s).healed S rho i g)
        ((p s).latency i * E.ΔAC) ∧
      SafeActive (n.sleepy.catchUp * E.ΔAC) ((p s).healed S rho i g) rho.point
  healthyGrowth : ∀ s i (Δ g : Int), 1 < Δ → 0 ≤ g → ∃ (E : Env V) (rho : Run F E),
    let S := system F E n.sleepy.catchUp
    CleanAt Δ rho ∧ rho.log.EagerFrom rho.point g ∧ Healthy (D s) n.healthy rho g ∧
      (D s).lucky i ((p s).started S rho g) rho.horizon (drawn rho) ∧
      GrowthActive (n.sleepy.catchUp * E.ΔAC) ((p s).healed S rho i g) ((p s).latency i * E.ΔAC)
        rho.point
  /-- An outage in which a message is late, after a read as late as wished, by node `u`. -/
  outage : ∀ (Δ : Int) (k : Nat), 1 < Δ → ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Int) (u : V),
    CleanAt Δ rho ∧ Static rho ∧ Outage (D .stable) n.sleepy n.outage rho T b₀ b₁ ∧ k * Δ ≤ T ∧
      OutageActive (n.sleepy.catchUp * E.ΔAC) (n.recovery * E.ΔAC) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething (n.sleepy.catchUp * E.ΔAC) rho T u
  /-- Such an outage in which the node `u` whose read is protected turns faulty at `κ`, with a
  reader that is ready after that and after the recovery. -/
  outageGrowth : ∀ (Δ : Int) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Int) (u : V) (κ : Int),
      CleanAt Δ rho ∧ Outage (D .stable) n.sleepy n.outage rho T b₀ b₁ ∧ k * Δ ≤ T ∧
      OutageActive (n.sleepy.catchUp * E.ΔAC) (n.recovery * E.ΔAC) T b₀ b₁ rho.point ∧
      LateMessage rho b₀ b₁ ∧ ReadsSomething (n.sleepy.catchUp * E.ΔAC) rho T u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + n.recovery * E.ΔAC ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (n.sleepy.catchUp * E.ΔAC) w t

end Consensus.Layers.Model
end
