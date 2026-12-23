module
public import ConsensusLean.Spec.Problem.Regimes
public import ConsensusLean.Spec.Problem.Properties

@[expose] public section

/-! # Active claims (L0)

When a sample run really puts a claim to the test (`EnvPoint.TxLiveActive`, `SafeActive`,
`OutageActive`, `GrowthActive`). `Spec/Occurs` asks for such runs in every regime. -/

namespace Consensus

variable {V : Type} [Fintype V] [DecidableEq V]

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
