module
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLean.Spec.Problem.Properties

@[expose] public section

/-! # Systems of runs

A `System` is an abstract space of runs. The statements about chain shapes and the older definition
of a correct protocol (`CorrectProtocol`) are about systems; the certified statements are about the
runs of the execution model directly (`Spec/Correct`) and do not read this file.

It holds the three regimes and the run quantities of a system (`System.Sleepy`, `System.Healthy`,
`System.Outage`), what it means that a claim holds on the valid runs, and how a progress requirement
is read from a run (`Progress`). The run quantities are read off a run's environment point and
communication log. Sleepy and Healthy also read the external selection through `External.selected`
at the observation time, and Outage also at every nonnegative selection time in its look-back. The
GST is a parameter of the regimes, not of the environment; an outage run is partially synchronous
with GST `b₁`, so the after-GST entries apply with `g = b₁` when their other premises hold: `Outage`
supplies only the `PSync b₁` part of `Healthy`, not `HealthyOn` (participation and the fault bound)
or the arrival of slow messages. -/

namespace Consensus

namespace Params

variable {Idx : Type}

/-- Admissible numbers allow realizable participation and positive fault bounds.
The population healthy bound is at most the accountable fraction. No ordering of
the population and committee fault bounds, or optimality, is assumed. -/
structure Admissible (P : Params Idx) : Prop where
  catchUp_pos : 1 ≤ P.catchUp
  θ_range : 0 ≤ P.θ ∧ P.θ < 1
  β_range : 0 < P.β ∧ 0 < P.βK
  α_range : P.β ≤ P.α ∧ P.α ≤ 1
  budget_pos : 1 ≤ P.budget

end Params

namespace EnvPoint

/-! ## Participation, as the proofs read it

The certified regimes state participation once, as `EnvPoint.SleepyIn`. The definitions below split
it into the population and a committee, without and with a look-back (`Lemmas/Problem/SleepyIn`
relates them). -/

variable {V : Type} [Fintype V] [DecidableEq V] (p : EnvPoint V)

/-- The ready validators exceed fraction `θ` of the ready and the compromised
ones: `θ · (|ready_t| + f_t) < |ready_t|`. -/
def ReadyAbove (θ : ℚ) (c t : Time) : Prop :=
  θ * ((p.readyAt c t).card + p.faultCount t : ℚ) < (p.readyAt c t).card

/-- η-sleepy participation at `t` (look-back `η`, a duration). With `η ≤ 0`
it is plain `ReadyAbove`. With `η > 0` the ready validators exceed fraction `θ`
of those honest and awake at some time in `[max 0 (t − η), t]` together with
those compromised by `t`:
`θ · |ready_t ∪ awake_[max 0 (t−η), t] ∪ faultyAt t| < |ready_t|`.
Anyone awake in the window counts against the threshold, even if never ready
(this implies the awake-count form, `EnvPoint.EtaReadyAbove.awakeForm`,
tests). The window is clamped at `0`; `ready_t` is in the union only for
monotonicity. On a retained view (`retain`) the three sets are computed on one
fixed partition, so the union keeps identities. -/
def EtaReadyAbove (θ : ℚ) (η c t : Time) : Prop :=
  if η ≤ 0 then p.ReadyAbove θ c t
  else θ * ((p.readyAt c t ∪ p.awakeIn (max 0 (t - η)) t ∪ p.faultyAt t).card : ℚ) <
    (p.readyAt c t).card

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

end EnvPoint

/-- What a protocol advertises: numbers (`Params`) over a nonempty index type,
and a progress requirement per capability and index. -/
structure Contract (Prog : Type) where
  Idx : Type
  idx_nonempty : Nonempty Idx
  params : Params Idx
  progress : Capability → Idx → Prog

/-- A system: an output schema and a space of runs; for each run its trace
of ledgers (one per output identifier), its communication log, its evidence
(what each node has seen by each cut, and how evidence convicts validators),
whether it is a valid execution, and the excuse under which claims may fail
(in the model: an observed hash collision). The model layer instantiates
every field. -/
structure System (V : Type) where
  schema : OutputSchema
  Run : Type
  trace : Run → Trace V Tx schema.Id
  Valid : Run → Prop
  Obs : Type
  /-- The run's communication; messages are the opaque observations `Obs`. -/
  log : Run → CommLog V Obs
  view : Run → V → Nat → Set Obs
  convicts : Run → Set Obs → V → Prop
  Excuse : Run → Prop

/-- External run data and its admissibility: what a run fixes before execution
besides its environment point (in the model: the PKI and the selection). -/
structure External {V : Type} (S : System V) where
  /-- The external data of runs in environment `E`. -/
  Ext : Env V → Type
  /-- The external data of a run. -/
  ext : (r : S.Run) → Ext (S.trace r).point.env
  /-- Admissible external data (in the model: the protocol's selection spec). -/
  Admits : (E : Env V) → Ext E → Prop
  /-- The population selected at an observation time. A later fault charge reads
  this same set; it does not select again at the charge time. -/
  selected : (E : Env V) → Ext E → Time → Finset V

namespace System

variable {V : Type} (S : System V) {Prog : Type}

/-- The environment point of a run. -/
abbrev pt (r : S.Run) : EnvPoint V := (S.trace r).point

/-- The catch-up duration `catchUp·ΔAC` of run `r`. -/
def cDur (K : Contract Prog) (r : S.Run) : Time := (K.params.catchUp : Time) * (S.pt r).env.ΔAC

/-- The heal point of `cap` at `i` after GST `g` in run `r`: `max g 0 + heal·ΔAC`
(catch-up is inside `heal`; for final, the first finality). -/
def heal (K : Contract Prog) (cap : Capability) (i : K.Idx) (g : Time) (r : S.Run) : Time :=
  max g 0 + (K.params.heal cap i : Time) * (S.pt r).env.ΔAC

/-- The start of progress windows after GST `g` in run `r`,
`max g 0 + catchUp·ΔAC + 1`: for `g > 0` the first time from which a node awake
since `g` is ready; for `g ≤ 0` a sufficient start (the clamp of
`EnvPoint.Ready` makes a node awake since `0` ready earlier). -/
def ready (K : Contract Prog) (g : Time) (r : S.Run) : Time := max g 0 + S.cDur K r + 1

/-- The sleepy look-ahead `ahead·ΔAC` of run `r`. -/
def aheadDur (K : Contract Prog) (r : S.Run) : Time :=
  (K.params.ahead : Time) * (S.pt r).env.ΔAC

/-- The committee participation look-ahead. -/
def committeeAheadDur (K : Contract Prog) (r : S.Run) : Time :=
  (K.params.committeeAhead : Time) * (S.pt r).env.ΔAC

/-- The recovery point of an outage `[b₀, b₁)`: `b₁ + recovery·ΔAC`, from which
every ready reader is protected (`Behaviour.persists`). -/
def recoveryAt (K : Contract Prog) (b₁ : Time) (r : S.Run) : Time :=
  b₁ + (K.params.recovery : Time) * (S.pt r).env.ΔAC

variable [Fintype V] [DecidableEq V]

/-- **Sleepy**: synchrony (`PSync 0`) and, at every time `t`, the validators
ready at `t` and still honest at `t + ahead·ΔAC` (clamped to the horizon) exceed
fraction `θ` of them and the validators compromised by then (look-ahead `aheadDur`).
The same bound holds inside every nonempty selected committee, with look-ahead
`committeeAheadDur`, no look-back, and the same reader catch-up. -/
def Sleepy (X : External S) (K : Contract Prog) (r : S.Run) : Prop :=
  (S.log r).PSync (S.pt r) 0 ∧
    (S.pt r).SleepyOn K.params.θ (S.cDur K r) (S.aheadDur K r) 0 (S.pt r).horizon ∧
    (S.pt r).CommitteeSleepyOn (X.selected (S.pt r).env (X.ext r)) K.params.θ 0
      (S.cDur K r) (S.committeeAheadDur K r) 0 (S.pt r).horizon

/-- **Healthy from GST `g`**: partial synchrony with GST `g`, fewer than
`β·n` validators compromised by the horizon, and full participation: every
validator honest at a time of `[max g 0, horizon]` is awake then (awake, not
ready: readiness restricts readers and progress only); and slow messages arrive within
`slowDelay·ΔAC`. Each nonempty committee selected in `[max g 0, horizon]`
has fewer than fraction `βK` compromised members, charged at the horizon. -/
def Healthy (X : External S) (K : Contract Prog) (g : Time) (r : S.Run) : Prop :=
  (S.log r).PSync (S.pt r) g ∧ (S.pt r).HealthyOn K.params.β g (S.pt r).horizon ∧
    (S.log r).SlowWithin (S.pt r) ((K.params.slowDelay : Time) * (S.pt r).env.ΔAC) g ∧
    (S.pt r).CommitteeHealthyOn (X.selected (S.pt r).env (X.ext r)) K.params.βK
      (max g 0) (S.pt r).horizon

/-- **Outage `[b₀, b₁)` armed at `T`** (`OutageTimes`): synchronous before
`b₀`, partially synchronous with GST `b₁`, η-sleepy throughout (look-back
`η·ΔAC`; `η = 0` is plain sleepy), with the sleepy look-ahead and participation
catch-up `max cDur (η·ΔAC − 1)`. The extra catch-up makes readiness cover the
whole look-back without changing readers' catch-up `cDur`. At every run time
`t`, the same participation bound holds inside each nonempty committee selected
at `max 0 (t − δ)`, for `0 ≤ δ ≤ η·ΔAC`, with the committee look-ahead.
Selection times are clamped at `0`, so no pre-run selection is read.
No absolute fraction of validators needs to be awake or ready, and validators
may fall asleep during the outage. -/
def Outage (X : External S) (K : Contract Prog) (T b₀ b₁ : Time) (r : S.Run) : Prop :=
  OutageTimes K.params (S.pt r).env.ΔAC T b₀ b₁ ∧ (S.log r).OutageNet (S.pt r) b₀ b₁ ∧
    (S.pt r).EtaSleepyOn K.params.θ ((K.params.η : Time) * (S.pt r).env.ΔAC)
      (max (S.cDur K r) ((K.params.η : Time) * (S.pt r).env.ΔAC - 1))
      (S.aheadDur K r) 0 (S.pt r).horizon ∧
    ∀ δ : Time, 0 ≤ δ → δ ≤ (K.params.η : Time) * (S.pt r).env.ΔAC →
      (S.pt r).CommitteeSleepyOn
        (fun t => X.selected (S.pt r).env (X.ext r) (max 0 (t - δ)))
        K.params.θ ((K.params.η : Time) * (S.pt r).env.ΔAC)
        (max (S.cDur K r) ((K.params.η : Time) * (S.pt r).env.ΔAC - 1))
        (S.committeeAheadDur K r) 0 (S.pt r).horizon

end System

namespace System

variable {V : Type}

/-- On valid runs satisfying `A`, `P` holds or the excuse holds. -/
def Holds (S : System V) (A P : S.Run → Prop) : Prop :=
  ∀ r, S.Valid r → A r → P r ∨ S.Excuse r

/-- On valid runs, `P` holds. -/
def HoldsAlways (S : System V) (P : S.Run → Prop) : Prop :=
  ∀ r, S.Valid r → P r

end System

/-- The output resilience is measured against: the available output if
provided, else the same output. -/
def resilienceTarget (O : OutputSchema) (g : O.Id) : O.Id := (O.output .available).getD g

/-- The schema serves a ledger: it provides a final output or an available
one (possibly with others). A schema that provides neither (no output at all,
or only a stable one) is not a consensus service; `Behaviour` requires this. -/
def OutputSchema.Serves (O : OutputSchema) : Prop :=
  (O.output .final).isSome ∨ (O.output .available).isSome

/-- Progress requirements (leader-based progress), read **only** from the
participation of the environment point — awake profile, fault profile, horizon —
and the external data; not from the submissions. `holds π c start stop p x`:
requirement `π` with catch-up `c` holds on the window `[start, stop]`. A smaller
window or a smaller horizon is weaker. -/
structure Progress {V : Type} (S : System V) (Prog : Type) extends External S where
  holds : Prog → Time → Time → Time → (p : EnvPoint V) → Ext p.env → Prop
  mono : ∀ {π : Prog} {c s s' e e' : Time} {p : EnvPoint V} {x : Ext p.env},
    s ≤ s' → e' ≤ e → holds π c s e p x → holds π c s' e' p x
  shrink : ∀ {π : Prog} {c s e : Time} {p : EnvPoint V} {x : Ext p.env} {b : Time},
    b ≤ p.horizon → holds π c s e p x → holds π c s e { p with horizon := b } x
  /-- Progress does not read the transaction submissions. -/
  submit_irrel : ∀ {π : Prog} {c s e : Time} {p : EnvPoint V} {x : Ext p.env}
    (σ : V → Time → List Tx), holds π c s e p x → holds π c s e { p with submit := σ } x

namespace System

variable {V : Type} (S : System V) {Prog : Type}

/-- The progress requirement of `cap` at `i` holds on `[start, stop]` in run `r`. -/
def prog (X : Progress S Prog) (K : Contract Prog) (cap : Capability) (i : K.Idx)
    (start stop : Time) (r : S.Run) : Prop :=
  X.holds (K.progress cap i) (S.cDur K r) start stop (S.pt r) (X.ext r)

end System

end Consensus

end
