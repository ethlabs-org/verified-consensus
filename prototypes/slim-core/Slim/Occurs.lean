module
public import Slim.Correct

@[expose] public section

/-! # The regimes occur

`Correct` says nothing about a regime that never happens. `Occurs` says that each regime happens, at
every message delay above 1, on a valid run without a hash collision, with a transaction or a read
at stake, both when the faults are there from the start and when they grow. -/

namespace Slim

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]

/-- Enough validators for the fractions: at `½, ⅓, ½` this is five. -/
def Params.Room {Idx : Type} (P : Params Idx) (n : Nat) : Prop :=
  P.θ * n < (n : ℚ) - 2 ∧ 1 < P.β * ((n : ℚ) - 1) ∧ 1 < P.βK * ((n : ℚ) - 1)

section World

variable (W : World V)

/-- The same validators are faulty throughout; there is a faulty one and an honest one. -/
def World.StaticFaults : Prop :=
  (∀ t, W.faulty t = W.faulty 0) ∧ (W.faulty 0).Nonempty ∧ ∃ v, W.HonestAt v 0

/-- A transaction is owed from `a` within `D`: some honest awake `u` was given it, and another node,
never given it, is ready at a deadline of the claim. -/
def World.LiveAtStake (c a D : Time) : Prop :=
  ∃ x t t' u w, 0 ≤ t ∧ W.HonestAt u t ∧ W.awake u t = true ∧ x ∈ W.submit u t ∧ w ≠ u ∧
    (∀ s, x ∉ W.submit w s) ∧ max t a + W.Δ + D ≤ t' ∧ t' ≤ W.horizon ∧ W.Ready c w t'

/-- Two readers are ready together after `a`, and one of them again later. -/
def World.SafeAtStake (c a : Time) : Prop :=
  ∃ u w t t', u ≠ w ∧ a < t ∧ t < t' ∧ t' ≤ W.horizon ∧ W.Ready c u t ∧ W.Ready c w t ∧ W.Ready c u t'

/-- `u` is compromised at `κ`, less than one delay after it alone was given `x`, so before the
network owed `x` to anyone. Both `u` and `w` are ready before `κ`, and `w` again at a deadline of
the liveness claim. -/
def World.GrowthAtStake (c a D : Time) : Prop :=
  ∃ u w x τ t κ t', u ≠ w ∧ 0 ≤ τ ∧ τ ≤ t ∧ t < κ ∧ κ < τ + W.Δ ∧ κ ≤ t' ∧ t' ≤ W.horizon ∧
    max τ a + W.Δ + D ≤ t' ∧ W.awake u τ = true ∧ (∀ v s, x ∈ W.submit v s → v = u) ∧
    x ∈ W.submit u τ ∧ u ∉ W.faulty 0 ∧ u ∈ W.faulty κ ∧ W.Ready c u t ∧ W.Ready c w t ∧
    W.Ready c w t'

/-- The outage lasts at least one delay, an honest node sleeps in it, `u` is ready at `T` before it,
and some node is ready at a time `t ≥ a` when `after u t` holds. -/
def World.OutageAtStake (c T b₀ b₁ a : Time) (after : V → Time → Prop) : Prop :=
  T < b₀ ∧ b₀ + W.Δ ≤ b₁ ∧ (∃ v t, b₀ ≤ t ∧ t < b₁ ∧ W.HonestAt v t ∧ W.awake v t = false) ∧
    ∃ u w t, W.Ready c u T ∧ a ≤ t ∧ t ≤ W.horizon ∧ W.Ready c w t ∧ after u t

end World

/-- From `g` on, every message sent earlier reaches every honest awake node at every time, and nothing
arrives before `g`. Transactions are relayed at once throughout. -/
def Run.EagerFrom {W : World V} (rho : Run F W) (g : Time) : Prop :=
  (∀ v o t, rho.Sent v o t → W.HonestAt v t → ∀ w a, max t g < a → a ≤ W.horizon →
    W.HonestAt w a → W.awake w a = true → rho.Received w o a) ∧
  (∀ w o t, rho.Received w o t → g ≤ t) ∧
  ∀ u x t, 0 ≤ t → W.HonestAt u t → W.awake u t = true → x ∈ W.submit u t →
    ∀ w a, t ≤ a → W.HonestAt w a → W.awake w a = true → x ∈ rho.inbox w a

/-- Some run at delay `Δ` is valid, free of collisions, and satisfies `P`. -/
def SomeRun (F : ProtocolFamily O) (V : Type) [Fintype V] [DecidableEq V] (Δ : Time)
    (P : {W : World V} → Run F W → Prop) : Prop :=
  ∃ (W : World V) (rho : Run F W), W.Δ = Δ ∧ rho.Valid ∧ ¬ rho.HashCollision ∧ P rho

/-- Three regimes, for every run of a family. -/
structure Regimes (F : ProtocolFamily O) where
  healthy : ∀ {V : Type} [Fintype V] [DecidableEq V] {W : World V}, Run F W → Time → Prop
  sleepy : ∀ {V : Type} [Fintype V] [DecidableEq V] {W : World V}, Run F W → Prop
  outage : ∀ {V : Type} [Fintype V] [DecidableEq V] {W : World V}, Run F W →
    Time → Time → Time → Prop

/-- The regimes of `Correct`. -/
def regimes (L : Leaders F) (K : Advert) : Regimes F := ⟨Healthy L K, Sleepy L K, Outage L K⟩

open Classical in
/-- **The regimes occur** among the validators `V`. -/
structure Occurs (L : Leaders F) (K : Advert) (R : Regimes F) (V : Type) [Fintype V]
    [DecidableEq V] : Prop where
  sleepy : ∀ cap i Δ, 1 < Δ → ∀ static : Bool, SomeRun F V Δ fun {W} rho =>
    let c := delays rho K.params.catchUp; let D := delays rho (K.params.latency cap i)
    R.sleepy rho ∧ LedOn L K rho cap i 0 W.horizon ∧
      if static then W.StaticFaults ∧ W.LiveAtStake c 0 D else W.GrowthAtStake c 0 D
  /-- Participation can be very low: at most `k` honest validators are ever awake at once, for every
  `k ≥ 2` that beats one faulty validator at threshold `θ`. The index does not depend on `Δ`. -/
  fewAwake : ∀ cap, cap ≠ .final → (O.output cap).isSome → ∀ k : Nat, 2 ≤ k →
    K.params.θ * (k + 1) < k → ∃ i, ∀ Δ, 1 < Δ → SomeRun F V Δ fun {W} rho =>
      R.sleepy rho ∧ LedOn L K rho cap i 0 W.horizon ∧ W.StaticFaults ∧
      W.LiveAtStake (delays rho K.params.catchUp) 0 (delays rho (K.params.latency cap i)) ∧
      ∀ t, 0 ≤ t → t ≤ W.horizon → (Finset.univ.filter fun v => W.HonestAt v t ∧ W.awake v t = true).card ≤ k
  healthy : ∀ cap i Δ g, 1 < Δ → 0 ≤ g → ∀ static : Bool, SomeRun F V Δ fun {W} rho =>
    let c := delays rho K.params.catchUp; let D := delays rho (K.params.latency cap i)
    let a := healFrom K rho cap i g
    R.healthy rho g ∧ rho.EagerFrom g ∧ LedOn L K rho cap i (readyFrom K rho g) W.horizon ∧
      if static then W.StaticFaults ∧ W.LiveAtStake c a D ∧ W.SafeAtStake c a
      else W.GrowthAtStake c a D
  /-- Outages occur as late as wished. In the growing case the protected reader is compromised. -/
  outage : ∀ Δ (k : Nat), 1 < Δ → ∀ static : Bool, SomeRun F V Δ fun {W} rho => ∃ T b₀ b₁,
    R.outage rho T b₀ b₁ ∧ k * Δ ≤ T ∧ (static = true → W.StaticFaults) ∧
      W.OutageAtStake (delays rho K.params.catchUp) T b₀ b₁ (b₁ + delays rho K.params.recovery)
        fun u t => static = true ∨ u ∈ W.faulty t

end Slim

end
