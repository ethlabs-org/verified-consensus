module
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLean.Spec.Problem.Properties

@[expose] public section

/-! # Claims on valid runs, progress readers and active claims (L0)

What the endpoint `MeetsObligations` and the regimes of `Spec/Occurs` read besides the regimes and
properties: what it means that a claim holds on the valid runs of a system, how a progress
requirement is read from a run, and when a sample run really puts a claim to the test
(`EnvPoint.TxLiveActive`, `SafeActive`, `OutageActive`, `GrowthActive`). The older definition of a
correct protocol over them, `CorrectProtocol`, is in `Milestones/CorrectProtocol`. -/

namespace Consensus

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

variable {V : Type} [Fintype V] [DecidableEq V] {Prog : Type}

/-- Non-vacuity of `TxLive` (used by realizability witnesses): a transaction
submitted at `t ≥ 0` to a `u` honest and awake at `t`, and a *different* `w`
that never receives it by submission, ready at a reachable deadline
`t' ≥ max t start + ΔAC + D`, `t' ≤ horizon`. -/
def EnvPoint.TxLiveActive (p : EnvPoint V) (c start D : Time) : Prop :=
  ∃ (x : Tx) (t t' : Time) (u w : V), 0 ≤ t ∧ p.HonestAt u t ∧
    p.env.awake u t = true ∧ x ∈ p.submit u t ∧ w ≠ u ∧
    (∀ τ, x ∉ p.submit w τ) ∧
    max t start + p.env.ΔAC + D ≤ t' ∧ t' ≤ p.horizon ∧ p.Ready c w t'

/-- Safety is active after `t₀`: two distinct readers ready at one time after
`t₀`, one of them ready again at a later time within the horizon. -/
def SafeActive (c t₀ : Time) (p : EnvPoint V) : Prop :=
  ∃ u w t t', u ≠ w ∧ t₀ < t ∧ t < t' ∧ t' ≤ p.horizon ∧
    p.Ready c u t ∧ p.Ready c w t ∧ p.Ready c u t'

/-- The outage is active: armed at `T ≥ 0` before the window, which lasts at
least `ΔAC`; a node is ready at `T` (a protected source); an honest node sleeps
in the window; and a node is ready at a time from the recovery point
`b₁ + D` within the horizon (a protected reader). -/
def OutageActive (c D T b₀ b₁ : Time) (p : EnvPoint V) : Prop :=
  0 ≤ T ∧ T < b₀ ∧ b₀ + p.env.ΔAC ≤ b₁ ∧ (∃ u, p.Ready c u T) ∧
    (∃ v t, b₀ ≤ t ∧ t < b₁ ∧ p.HonestAt v t ∧ p.env.awake v t = false) ∧
    ∃ w t, b₁ + D ≤ t ∧ t ≤ p.horizon ∧ p.Ready c w t

/-- Faults grow inside the active part of a run and the dynamic scopes are
exercised: `u` is ready at `t₁` (a read that stays protected) and was submitted
`x` while honest and awake at `τ ≤ t₁`; `u` is compromised at `κ`, with
`t₁ < κ < τ + ΔAC` (before dissemination)
(so `faultyAt 0 ⊊ faultyAt κ`); `u` is the only node `x` is submitted to; a
*different* `w` is ready at `t₁` and at a deadline `t' ≥ max τ start + ΔAC + D` with
`κ ≤ t' ≤ horizon` (the transaction stays owed after its only source is
compromised, and `w` reads after `u`'s compromise). -/
def GrowthActive (c start D : Time) (p : EnvPoint V) : Prop :=
  ∃ (u w : V) (x : Tx) (τ t₁ κ t' : Time), u ≠ w ∧ 0 ≤ τ ∧ τ ≤ t₁ ∧ t₁ < κ ∧
    κ < τ + p.env.ΔAC ∧ κ ≤ t' ∧
    t' ≤ p.horizon ∧ max τ start + p.env.ΔAC + D ≤ t' ∧ p.Ready c u t₁ ∧
    p.env.awake u τ = true ∧ x ∈ p.submit u τ ∧ (∀ v s, x ∈ p.submit v s → v = u) ∧
    u ∉ p.faultyAt 0 ∧ u ∈ p.faultyAt κ ∧ p.Ready c w t₁ ∧ p.Ready c w t'

end Consensus

end
