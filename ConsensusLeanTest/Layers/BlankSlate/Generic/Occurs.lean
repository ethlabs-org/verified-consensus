module
public import ConsensusLeanTest.Layers.BlankSlate.Generic.Correct
public import ConsensusLean.Spec.Problem.Activity

@[expose] public section

/-! # The assumptions can be met, and a run cut short is a run

Two statements about a model that keep `Correct` from being empty. They are today's `Occurs` and
`CutShort`, said of any model: `Occurs` field by field, with the advertised luck in the place of
the leader patterns; `CutShort` with "a possible run of the model" in the place of a run of the
engine. -/

namespace Consensus.Slate

open Consensus

universe u

variable {V α X : Type} [Fintype V] [DecidableEq V]

/-- The adversary is static and present: the same validators are faulty throughout, at least one
is faulty and at least one is honest. -/
def StaticFaults (p : EnvPoint V) : Prop :=
  p.ConstantFaults ∧ (p.faultyAt 0).Nonempty ∧ (p.honestAt 0).Nonempty

/-- A possible run at message delay `Δ` in which cryptography did not fail. -/
def Model.CleanAt (M : Model.{u} V α X) (Δ : Time) (r : M.Run) : Prop :=
  (M.shows r).point.env.ΔAC = Δ ∧ M.valid r ∧ ¬ (M.shows r).forgery ∧ ¬ (M.shows r).collision

variable (M : Model.{u} V Tx X) (ad : Advert V X)

/-- **The regimes occur**: at every message delay above 1, every advertised regime holds on some
clean run with the advertised luck, with a transaction or a read at stake (`TxLiveActive`,
`SafeActive`, `OutageActive`), both with a static adversary and with one that compromises a
validator while its transaction or its stable read is still owed protection (`GrowthActive`). -/
structure Occurs : Prop where
  sleepy : ∀ s, ad.sleepy = some s → ∀ c i (Δ : Time), 1 < Δ → ∃ r, let b := M.shows r
    M.CleanAt Δ r ∧ StaticFaults b.point ∧ Sleepy b.toWorld ad s ∧ s.chance b.toWorld c i ∧
      b.point.TxLiveActive (b.delays ad.catchUp) 0 (b.delays (s.latency c i))
  sleepyGrowth : ∀ s, ad.sleepy = some s → ∀ c i (Δ : Time), 1 < Δ → ∃ r, let b := M.shows r
    M.CleanAt Δ r ∧ Sleepy b.toWorld ad s ∧ s.chance b.toWorld c i ∧
      GrowthActive (b.delays ad.catchUp) 0 (b.delays (s.latency c i)) b.point
  /-- The sleepy guarantees cover very low participation: at most `k` honest validators awake at
  any time, for every `k ≥ 2` at which `k` ready validators beat one faulty one. -/
  fewAwake : ∀ s, ad.sleepy = some s → ∀ c, c ≠ .final →
    ∀ k : Nat, 2 ≤ k → s.θ * ((k : ℚ) + 1) < (k : ℚ) → ∃ i, ∀ Δ : Time, 1 < Δ → ∃ r,
      let b := M.shows r
      M.CleanAt Δ r ∧ StaticFaults b.point ∧ Sleepy b.toWorld ad s ∧ s.chance b.toWorld c i ∧
        b.point.TxLiveActive (b.delays ad.catchUp) 0 (b.delays (s.latency c i)) ∧
        b.point.AwakeAtMost k
  healthy : ∀ h, ad.healthy = some h → ∀ c i (Δ g : Time), 1 < Δ → 0 ≤ g → ∃ r,
    let b := M.shows r
    M.CleanAt Δ r ∧ StaticFaults b.point ∧ b.log.EagerFrom b.point g ∧
      Healthy b.toWorld ad h g ∧
      h.chance b.toWorld c i (readyFrom b.toWorld ad g) b.point.horizon ∧
      b.point.TxLiveActive (b.delays ad.catchUp) (healFrom b.toWorld ad h c i g)
        (b.delays (h.latency c i)) ∧
      SafeActive (b.delays ad.catchUp) (healFrom b.toWorld ad h c i g) b.point
  healthyGrowth : ∀ h, ad.healthy = some h → ∀ c i (Δ g : Time), 1 < Δ → 0 ≤ g → ∃ r,
    let b := M.shows r
    M.CleanAt Δ r ∧ b.log.EagerFrom b.point g ∧ Healthy b.toWorld ad h g ∧
      h.chance b.toWorld c i (readyFrom b.toWorld ad g) b.point.horizon ∧
      GrowthActive (b.delays ad.catchUp) (healFrom b.toWorld ad h c i g)
        (b.delays (h.latency c i)) b.point
  /-- An outage armed as late as wished. -/
  outage : ∀ s o, ad.sleepy = some s → ad.outage = some o → ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ r T b₀ b₁, let b := M.shows r
      M.CleanAt Δ r ∧ StaticFaults b.point ∧ Outage b.toWorld ad s o T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
        OutageActive (b.delays ad.catchUp) (b.delays o.recovery) T b₀ b₁ b.point
  /-- An outage whose protected source `u` is compromised at `κ`, with a reader ready after both
  that and the recovery point. -/
  outageGrowth : ∀ s o, ad.sleepy = some s → ad.outage = some o → ∀ (Δ : Time) (k : Nat), 1 < Δ →
    ∃ r T b₀ b₁ u κ, let b := M.shows r
      M.CleanAt Δ r ∧ Outage b.toWorld ad s o T b₀ b₁ ∧ (k : Time) * Δ ≤ T ∧
        OutageActive (b.delays ad.catchUp) (b.delays o.recovery) T b₀ b₁ b.point ∧
        b.point.Ready (b.delays ad.catchUp) u T ∧ T < κ ∧ u ∈ b.point.faultyAt κ ∧
        ∃ w t, b₁ + b.delays o.recovery ≤ t ∧ κ ≤ t ∧ t ≤ b.point.horizon ∧
          b.point.Ready (b.delays ad.catchUp) w t

omit [Fintype V] [DecidableEq V] in
/-- **A run cut short is a run**: for every possible run and every time `d` up to its horizon there
is a possible run that ends at `d`, in which every validator reads the same at the end of every
time up to `d`. So if cryptography fails only after `d`, the guarantees apply to the shorter run. -/
def Model.CutShort (M : Model.{u} V α X) : Prop :=
  ∀ r, M.valid r → ∀ d, 0 ≤ d → d ≤ (M.shows r).point.horizon → ∃ r', M.valid r' ∧
    (M.shows r').point.horizon = d ∧ ∀ c rd, (M.shows r).read c = some rd →
      ∃ rd', (M.shows r').read c = some rd' ∧ ∀ v t, t ≤ d →
        ((M.shows r').trace rd').readAt () v t = ((M.shows r).trace rd).readAt () v t

end Consensus.Slate

end
