module
public import ConsensusLean.Spec.Problem.Network
public import Mathlib.Data.PNat.Basic

@[expose] public section

/-! # Numbers and regimes (L0)

A protocol's contract (`Contract`) supplies only numbers (`Params`) and a
progress requirement per capability and index. Every duration is a
coefficient of `ΔAC`. `Params.Admissible` admits realizable fractions;
`Params.OptimalFaultTolerance` separately pins the optimal fractions.
The other numbers are instance numbers that the reviewer reads;
they are not bounded: the generic outage witness of the realizability proofs
assumes of a shape contract's numbers only `Admissible`, so every `η`, `lag`,
`recovery` and every `budget ≥ 1` is realizable there (with
enough validators to satisfy `Params.Room`, `ΔAC > 1`, on every window `(T, [b₀, b₁))` with
`OutageTimes` (`0 ≤ T`, `T + lag·ΔAC ≤ b₀`, `b₁ ≤ b₀ + budget·ΔAC`), `T < b₀` and
`b₀ + ΔAC ≤ b₁`, and a horizon at or after `b₁ + recovery·ΔAC`). The direction of
each, for a larger value:

* catch-up (mixed): a reader needs `catchUp·ΔAC` awake to be ready, so fewer
  validators are ready: the participation premises (sleepy, η-sleepy) are
  stronger, and the claims cover fewer readers; the healthy progress premise
  counts only ready proposers but starts later, at
  `ready = max g 0 + catchUp·ΔAC + 1`;
* arming lag: `T + lag·ΔAC ≤ b₀` is a stronger premise;
* outage budget: `b₁ ≤ b₀ + budget·ΔAC` is a weaker premise (longer outages are
  admitted), so the persistence claim is stronger;
* look-back `η`: validators awake anywhere in the longer window count against
  the threshold, readiness covers at least that window, and more past committees
  must satisfy the bound, a stronger premise;
* recovery delay: protection starts later (`b₁ + recovery·ΔAC`), a weaker claim;
* heal points: liveness and healed safety start later, weaker claims (and
  healed safety's progress premise covers a longer window);
* latencies: later transaction deadlines, weaker claims;
* look-aheads `ahead`, `committeeAhead`: population and committee participation are
  charged with later faults, and validators compromised by then leave the honest
  support, a stronger premise (`EnvPoint.retain`; `0`: current faults);
* slow delay `slowDelay`: the healthy regime owes slow messages within `slowDelay·ΔAC`, so a
  larger number weakens that premise and strengthens the claims.

The sleepy and outage regimes owe nothing for slow messages.

The regimes themselves (`Sleepy`, `Healthy` and `Outage` of a run) are in `Spec/Correct`; they are
made of the participation and fault bounds of this file and the network conditions. The GST is a
parameter of the regimes, not of the environment; an outage run is partially synchronous with GST
`b₁`. -/

namespace Consensus

/-- The numbers of a protocol. Durations are `ΔAC`-coefficients. -/
structure Params (Idx : Type) where
  /-- Readers' catch-up `c`: a reader is ready after `c·ΔAC + 1` awake
  (`EnvPoint.Ready`: awake throughout `[t − c·ΔAC − 1, t]`, clamped at `0`). -/
  catchUp : Nat
  /-- Sleepy threshold: `θ·(|ready| + |faulty|) < |ready|`. -/
  θ : ℚ
  /-- Healthy fault bound: fewer than `β·n` faulty (`Healthy`). -/
  β : ℚ
  /-- Healthy committee fault fraction (`Healthy`). -/
  βK : ℚ
  /-- Accountable fraction of the final output. -/
  α : ℚ
  /-- Arming lag: `T + lag·ΔAC ≤ b₀`. -/
  lag : Nat
  /-- Outage budget: `b₁ ≤ b₀ + budget·ΔAC`. -/
  budget : Nat
  /-- Outage population and committee look-back `η·ΔAC` (`0`: plain sleepy).
  Outage participation uses catch-up `max cDur (η·ΔAC − 1)`, independently of readers. -/
  η : Nat
  /-- Outage recovery delay: protection holds for every ready reader from
  `b₁ + recovery·ΔAC` (`SleepyRun.persists`). -/
  recovery : Nat
  /-- Heal point per capability and index (`healFrom`). -/
  heal : Capability → Idx → Nat
  /-- Transaction latency per capability and index. -/
  latency : Capability → Idx → Nat
  /-- Slow messages arrive within `slowDelay·ΔAC` in the healthy regime. A larger number weakens
  that premise and so strengthens the claims. -/
  slowDelay : ℕ+
  /-- Participation look-ahead `ahead·ΔAC` of the sleepy and η-sleepy budgets:
  participation at `t` is counted against the validators compromised by
  `t + ahead·ΔAC` (clamped to the horizon, `EnvPoint.lookAhead`), and only
  validators still honest then count as support (`EnvPoint.retain`). `0`: the
  current faults. A larger look-ahead is a stronger premise, a weaker claim. -/
  ahead : Nat
  /-- Committee participation look-ahead, in units of `ΔAC`. -/
  committeeAhead : Nat := 0

namespace Params

variable {Idx : Type}

/-- The standard thresholds `θ = ½`, `β = ⅓`, `βK = ½`, `α = ⅓`,
look-back, look-aheads and recovery delay `0`, and slow delay `1` (an
instance sets them with
`{ standard … with η := k, recovery := D, slowDelay := r }`). -/
def standard (catchUp lag budget : Nat) (heal latency : Capability → Idx → Nat) :
    Params Idx where
  catchUp := catchUp
  θ := 1 / 2
  β := 1 / 3
  βK := 1 / 2
  α := 1 / 3
  lag := lag
  budget := budget
  η := 0
  recovery := 0
  heal := heal
  latency := latency
  slowDelay := 1
  ahead := 0

/-- Admissible numbers allow realizable participation and positive fault bounds.
The population healthy bound is at most the accountable fraction. No ordering of
the population and committee fault bounds, or optimality, is assumed. -/
structure Admissible (P : Params Idx) : Prop where
  catchUp_pos : 1 ≤ P.catchUp
  θ_range : 0 ≤ P.θ ∧ P.θ < 1
  β_range : 0 < P.β ∧ 0 < P.βK
  α_range : P.β ≤ P.α ∧ P.α ≤ 1
  budget_pos : 1 ≤ P.budget

/-- The optimal fault-tolerance fractions: a ready majority for sleepy and outage
participation, fewer than half faulty in healthy committees, and fewer than a third
faulty in the healthy population. Accountability `α` is not pinned. -/
structure OptimalFaultTolerance (P : Params Idx) : Prop where
  θ_eq : P.θ = 1 / 2
  β_eq : P.β = 1 / 3
  βK_eq : P.βK = 1 / 2

/-- Enough validators for the realizability witnesses, derived from the fractions.
At the optimal fractions this is exactly `5 ≤ n`; no fixed floor is imposed. -/
def Room (P : Params Idx) (n : Nat) : Prop :=
  P.θ * (n : ℚ) < (n : ℚ) - 2 ∧
    1 < P.β * ((n : ℚ) - 1) ∧ 1 < P.βK * ((n : ℚ) - 1)

end Params

namespace EnvPoint

variable {V : Type} [Fintype V] [DecidableEq V] (p : EnvPoint V)

/-- Sleepy participation on `[a, b]` with look-ahead `W` (a duration): at each
`t`, the participation of `t` on the view retained through `lookAhead W t`. -/
def SleepyOn (θ : ℚ) (c W a b : Time) : Prop :=
  ∀ t, a ≤ t → t ≤ b → (p.retain (p.lookAhead W t)).ReadyAbove θ c t

/-- η-sleepy participation (look-back `η`, a duration) on `[a, b]` with
look-ahead `W`. -/
def EtaSleepyOn (θ : ℚ) (η c W a b : Time) : Prop :=
  ∀ t, a ≤ t → t ≤ b → (p.retain (p.lookAhead W t)).EtaReadyAbove θ η c t

/-- Committee η-sleepy participation on a time window. The committee is read at
the observation time, while honesty is retained through the look-ahead. -/
def CommitteeSleepyOn (K : Time → Finset V) (θ : ℚ) (η c W a b : Time) : Prop :=
  ∀ t, a ≤ t → t ≤ b → (K t).Nonempty →
    let q := p.retain (p.lookAhead W t)
    if η ≤ 0 then
      θ * (((q.readyAt c t ∩ K t).card + (q.faultyAt t ∩ K t).card : Nat) : ℚ) <
        ((q.readyAt c t ∩ K t).card : ℚ)
    else
      θ * (((q.readyAt c t ∪ q.awakeIn (max 0 (t - η)) t ∪ q.faultyAt t) ∩ K t).card : ℚ) <
        ((q.readyAt c t ∩ K t).card : ℚ)

/-- Healthy participation on `[max g 0, b]` (see `Healthy`): fewer
than fraction `β` of all validators are compromised by `b` (faults only grow, so
at every time up to `b`), and every validator honest at a time of the window is
awake then (full participation). -/
def HealthyOn (β : ℚ) (g b : Time) : Prop :=
  (p.faultCount b : ℚ) < β * Fintype.card V ∧
    ∀ v t, max g 0 ≤ t → t ≤ b → p.HonestAt v t → p.env.awake v t = true

/-- In every nonempty committee selected in `[a, b]`, fewer than fraction `β`
of its members are compromised by `b`. Selection time and fault-charge time
are separate: the same selected set is counted at the horizon. -/
def CommitteeHealthyOn (K : Time → Finset V) (β : ℚ) (a b : Time) : Prop :=
  ∀ t, a ≤ t → t ≤ b → (K t).Nonempty →
    ((p.faultyAt b ∩ K t).card : ℚ) < β * (K t).card

end EnvPoint

/-- The outage times: armed at `T ≥ 0` at least `lag·ΔAC` before the window
`[b₀, b₁)`, which lasts at most `budget·ΔAC`. -/
def OutageTimes {Idx : Type} (P : Params Idx) (ΔAC T b₀ b₁ : Time) : Prop :=
  0 ≤ T ∧ T + (P.lag : Time) * ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧ b₁ ≤ b₀ + (P.budget : Time) * ΔAC

/-- What a protocol advertises: numbers (`Params`) over a nonempty index type,
and a progress requirement per capability and index. -/
structure Contract (Prog : Type) where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  progress : Capability → Idx → Prog

end Consensus

end
