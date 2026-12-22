module
public import ConsensusLean.Spec.Model.Leaders
public import ConsensusLean.Spec.Model.Conditions

@[expose] public section

/-! # The definition of a correct protocol

`Correct L K`: on every run of a protocol family that follows the rules of a run, with any finite
set of validators in any environment, the property table `RunTable` holds, under the regimes
`Healthy`, `Sleepy` and `Outage` and at the numbers `K` the protocol advertises. `Occurs L K` says that the
regimes are not empty: runs with no forged signature and no hash collision exist in each, with
static and with growing faults, and with the guarantee at stake.

Everything is stated on one run of the execution model. The table takes its three regimes and its
accountability row as arguments; `RunCorrect` is the table at the regimes of this file.

Each row of the table states its own assumptions, and there are no others. What can fail outside the
protocol is a forged signature (`Run.Forgery`) or two items with one hash (`Run.HashCollision`); a
row that depends on either says so. -/

namespace Consensus

open Model Blocks

/-- What a protocol advertises: its numbers, and the leader pattern that each capability needs at
each index. A larger index usually asks less of the leaders and promises less. -/
structure Advert where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  progress : Capability → Idx → Recurrence

variable {O : OutputSchema} {F : ProtocolFamily O}

/-! ## What the claims read of a run -/

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What users read: every node's ledgers at every event cut. -/
def reads (rho : Run F E) : Trace V Tx O.Id :=
  ⟨rho.point, rho.events.length, rho.cutTime, rho.readIdx⟩

/-- Everything nodes saw while honest, up to time `d`. -/
def evidenceBy (rho : Run F E) (d : Time) : Set (protoOf F E).Object :=
  {o | ∃ v i, i ≤ rho.events.length ∧ rho.cutTime i ≤ d ∧ rho.point.HonestAt v (rho.cutTime i) ∧
    o ∈ rho.ViewIdx v i}

/-- The committee whose participation the regimes bound at `t`: the validators selected for the
leaders' observed role, or everybody if there is none. -/
def committee (L : Leaders F) (rho : Run F E) (t : Time) : Finset V :=
  match L.committee (pubOf E) t with
  | none => Finset.univ
  | some r => (rho.sel r).map rho.key.toEmbedding

/-- `n` message delays. -/
def delays (_ : Run F E) (n : Nat) : Time := (n : Time) * E.ΔAC

variable (L : Leaders F) (K : Advert) (rho : Run F E)

/-- The leader pattern of `cap` at `i` recurs on `[a, b]`, its leaders honest and ready. -/
def LedOn (cap : Capability) (i : K.Idx) (a b : Time) : Prop :=
  PatternRecurrence rho.point rho.key (fun s => rho.sel (L.role (pubOf E) s)) (L.grid (pubOf E))
    (K.progress cap i) (delays rho K.params.catchUp) a b

/-- When readers are ready after GST `g`: `max g 0` plus the catch-up and one time unit. -/
def readyFrom (g : Time) : Time := max g 0 + delays rho K.params.catchUp + 1

/-- When the guarantees of `cap` at `i` start after GST `g`. -/
def healFrom (cap : Capability) (i : K.Idx) (g : Time) : Time :=
  max g 0 + delays rho (K.params.heal cap i)

/-! ## The regimes -/

/-- **Healthy from GST `g`**: synchrony from `g`; fewer than `β·n` validators compromised by the
horizon and every honest one awake from `g` on; slow messages delivered within `slowDelay` message
delays; and fewer than `βK` of every nonempty committee compromised by the horizon. -/
def Healthy (g : Time) : Prop :=
  rho.log.PSync rho.point g ∧ rho.point.HealthyOn K.params.β g rho.horizon ∧
    rho.log.SlowWithin rho.point (delays rho K.params.slowDelay) g ∧
    rho.point.CommitteeHealthyOn (committee L rho) K.params.βK (max g 0) rho.horizon

/-- **Sleepy**: synchrony throughout; at every time the ready validators make up more than
fraction `θ` of the ready and the compromised ones (a majority at `θ = ½`), among all validators
and inside the committee unless it is empty. Validators compromised within the look-ahead count as
compromised already, not as ready. Nothing is owed for slow messages. -/
def Sleepy : Prop :=
  rho.log.PSync rho.point 0 ∧
    rho.point.SleepyOn K.params.θ (delays rho K.params.catchUp) (delays rho K.params.ahead) 0
      rho.horizon ∧
    rho.point.CommitteeSleepyOn (committee L rho) K.params.θ 0 (delays rho K.params.catchUp)
      (delays rho K.params.committeeAhead) 0 rho.horizon

/-- **Outage on `[b₀, b₁)`, armed at `T`**: `T` is at least `lag` delays before `b₀` and the
outage lasts at most `budget` delays (`OutageTimes`). Every delivery deadline up to `b₀` is kept,
and from `b₁` on the network is synchronous again; a message or transaction whose deadline falls
after `b₀` is owed only by its deadline counted from `b₁` (`CommLog.OutageNet`). Participation is
sleepy throughout, among all validators and inside every nonempty committee selected in the last
`η` delays, with two changes: a validator is ready only after the longer catch-up `max (catch-up)
(η − 1)`, which covers that look-back, and everyone awake in the look-back who is not ready counts
against the threshold. Nothing is owed for slow messages. -/
def Outage (T b₀ b₁ : Time) : Prop :=
  let η := delays rho K.params.η
  let c := max (delays rho K.params.catchUp) (η - 1)
  OutageTimes K.params E.ΔAC T b₀ b₁ ∧ rho.log.OutageNet rho.point b₀ b₁ ∧
    rho.point.EtaSleepyOn K.params.θ η c (delays rho K.params.ahead) 0 rho.horizon ∧
    ∀ δ, 0 ≤ δ → δ ≤ η →
      rho.point.CommitteeSleepyOn (fun t => committee L rho (max 0 (t - δ))) K.params.θ η c
        (delays rho K.params.committeeAhead) 0 rho.horizon

/-- Conflicting final reads convict `α·n` validators, from the two readers' own views. -/
def Accountable (g : O.Id) : Prop :=
  (reads rho).AccountablySafe rho.ViewIdx rho.Slashable K.params.α g 0

/-! ## The property table -/

/-- Cryptography failed in the run: a signature was forged or honest nodes saw a hash collision. -/
def CryptoFailure : Prop := rho.Forgery ∨ rho.HashCollision

/-- **The property table of one run**, at given regimes and a given accountability row. Every row
also assumes the rules of a run (`Run.StructuralValid`).

| row | outputs | network and participation | fails only with |
|---|---|---|---|
| `nested` | all | any | nothing |
| `finalMonotone` | final | any | nothing |
| `finalAccountable` | final | any | a hash collision |
| `nonFraming` | | any | a forged signature |
| `healthyLive` | all | healthy from a GST, leaders | a forgery or a collision |
| `healedSafe` | available, stable | healthy from a GST, leaders | a forgery or a collision |
| `sleepySafe` | available, stable | sleepy | a forgery or a collision |
| `sleepyLive` | available, stable | sleepy, leaders | a forgery or a collision |
| `persists` | stable | outage | a forgery or a collision |

A failure does not reach back in time: the run cut off before it is a run of its own, with no
failure in it, so there every row holds. -/
structure RunTable (healthy : Time → Prop) (sleepy : Prop) (outage : Time → Time → Time → Prop)
    (accountable : O.Id → Prop) : Prop where
  /-- Final is a prefix of stable, and stable of available, in every honest read. -/
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ → O.output c₂ = some g₂ →
    (reads rho).Nested g₁ g₂
  /-- An honest node's final output never rolls back. -/
  finalMonotone : ∀ g, O.output .final = some g → (reads rho).Monotone g 0
  /-- Conflicting final reads are accountable, on any network. -/
  finalAccountable : ∀ g, O.output .final = some g → accountable g ∨ rho.HashCollision
  /-- A validator honest at `d` is not convicted by what nodes saw while honest by `d`. -/
  nonFraming : ∀ v d, rho.point.HonestAt v d →
    ¬ rho.Slashable (evidenceBy rho d) v ∨ rho.Forgery
  /-- Transactions reach every output from the heal point on. -/
  healthyLive : ∀ cap g, O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g (healFrom K rho cap i gst)
        (delays rho (K.params.latency cap i)) ∨ CryptoFailure rho
  /-- Ready readers agree and never roll back. -/
  sleepySafe : ∀ cap g, cap ≠ .final → O.output cap = some g → sleepy →
    (reads rho).ReadySafe (delays rho K.params.catchUp) g 0 ∨ CryptoFailure rho
  /-- Transactions reach the available and stable outputs. -/
  sleepyLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i, sleepy →
    LedOn L K rho cap i 0 rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g 0
        (delays rho (K.params.latency cap i)) ∨ CryptoFailure rho
  /-- After asynchrony, ready readers are safe again from the heal point on. -/
  healedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst, healthy gst →
    LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap i gst) ∨
        CryptoFailure rho
  /-- What a ready node read as stable at `T`, before the outage, is a prefix of every ready read
  of the available output (of the stable one if there is none) from the recovery point on. Nothing
  is claimed between the outage's start and that point. -/
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, outage T b₀ b₁ →
    (reads rho).ProtectedReadyFrom (delays rho K.params.catchUp) g ((O.output .available).getD g)
      T (b₁ + delays rho K.params.recovery) ∨ CryptoFailure rho

/-- **The run is correct**: the property table at the regimes of this file. -/
def RunCorrect : Prop :=
  RunTable L K rho (Healthy L K rho) (Sleepy L K rho) (Outage L K rho) (Accountable K rho)

end Run

/-! ## Correctness -/

/-- **A correct protocol**: admissible numbers, a final or an available output, and, for every
finite set of validators, every environment and every run that follows the rules of a run, the
property table, in which each row names what it depends on. -/
structure Correct (L : Leaders F) (K : Advert) : Prop where
  admissible : K.params.Admissible
  serves : O.Serves
  runs : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E),
    rho.StructuralValid → RunCorrect L K rho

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

/-- A valid run at message delay `Δ` on which honest nodes saw no hash collision. -/
def CleanAt (Δ : Time) (rho : Run F E) : Prop :=
  E.ΔAC = Δ ∧ rho.ExecutionValid ∧ ¬ rho.HashCollision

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

end Occurs

/-- **The regimes occur** among the validators `V`: at every message delay above 1, every regime
holds on some clean run, with a transaction or a read at stake (`TxLiveActive`, `SafeActive`,
`OutageActive`). Each regime occurs both with a static adversary (`StaticFaults`) and with one that
compromises a validator while its transaction or its stable read is still owed protection
(`GrowthActive`, and the last lines of `outageGrowth`). -/
structure Occurs (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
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
  /-- An outage armed as late as wished. -/
  outage : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time),
      CleanAt Δ rho ∧ StaticFaults rho.point ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point
  /-- An outage whose protected source `u` is compromised at `κ`, with a reader ready after both
  that and the recovery point. -/
  outageGrowth : ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      CleanAt Δ rho ∧ R.outage rho T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
      OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁ rho.point ∧
      rho.point.Ready (delays rho K.params.catchUp) u T ∧ T < κ ∧ u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho K.params.recovery ≤ t ∧ κ ≤ t ∧ t ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) w t

end Consensus

end
