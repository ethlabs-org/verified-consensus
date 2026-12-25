module
public import ConsensusLeanTest.Outage.Goldilocks
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.TableRule.View
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Occurs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Model.OneRun

@[expose] public section

/-! # The sleepy and outage regimes of Goldilocks occur for every setup

The sleepy guarantees hold for every setup, at `goldilocksSleepyAdvert S`. Here their assumptions
are met for every setup too, also for one that has no `ContractAssumptions` (`noAssumptions`: a
timeout of five slots).

* `sleepy_occurs`: for a fixed validator set, every field of `Occurs`. The sleepy fields and the
  outage fields give clean runs with a transaction or a stable read at stake. The healthy fields say
  nothing about Goldilocks here: `goldilocksSleepyAdvert` has no heal point and no final latency.
* `sleepy_occurs_changing`: the same for a set that changes by any mechanism, with faults bounded by
  weight. Nothing asks for a change in these runs.
* `lateOutage_every`, `lateOutage_growth_every`: outage runs in which an honest message is late and
  a transaction was read as stable (`LateOutage`), for a fixed set. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Blocks Outages

/-- The numbers are admissible. -/
theorem sleepyAdvert_admissible (S : Setup) : (goldilocksSleepyAdvert S).params.Admissible where
  catchUp_pos := show 1 ≤ 19 by decide
  θ_range := show (0 : ℚ) ≤ 1 / 2 ∧ (1 / 2 : ℚ) < 1 by norm_num
  β_range := show (0 : ℚ) < 1 / 3 ∧ (0 : ℚ) < 1 / 2 by norm_num
  α_range := show (1 / 3 : ℚ) ≤ 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1 by norm_num
  budget_pos := by
    have := S.two_le_k
    change 1 ≤ 4 * S.k - 5
    omega

/-- The fractions are the optimal ones, so five validators are enough. -/
theorem sleepyAdvert_room (S : Setup) {n : Nat} :
    (goldilocksSleepyAdvert S).params.Room n ↔ 5 ≤ n :=
  Params.OptimalFaultTolerance.room_iff ⟨rfl, rfl, rfl⟩ n

private theorem fits (S : Setup) :
    ProgressFits (goldilocksSleepyAdvert S).contract (goldilocks S) := fun _ _ _ _ => rfl

private theorem tolerant (S : Setup) :
    ProgressTolerant schema (goldilocksSleepyAdvert S).contract := fun _ _ _ =>
  ⟨(2 : ℕ+), show 0 + 2 ≤ 2 from le_rfl⟩

/-- **The regimes of the sleepy guarantees occur for every setup**, with a fixed validator set of
five or more. -/
theorem sleepy_occurs (S : Setup) (V : Type) [Fintype V] [DecidableEq V]
    (h5 : 5 ≤ Fintype.card V) :
    Occurs (goldilocksLeaders S) (goldilocksSleepyAdvert S)
      (regimes (goldilocksLeaders S) (goldilocksSleepyAdvert S)) V :=
  (iff_compiled S fun _ L => Occurs L (goldilocksSleepyAdvert S)
    (regimes L (goldilocksSleepyAdvert S)) V).2
    (occurs_of_quiet (goldilocks S) (shapeLeaders_observes S) (sleepyAdvert_admissible S) (fits S)
      (tolerant S) V (shapeLeaders_progress S V) ((sleepyAdvert_room S).2 h5)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h))

/-- **They occur for every setup while the validator set changes**, for every mechanism. -/
theorem sleepy_occurs_changing (S : Setup) (M : TableRule.Mechanism) (V : Type) [Fintype V]
    [DecidableEq V] (h5 : 5 ≤ Fintype.card V) :
    Occurs (goldilocksLeaders S) (goldilocksSleepyAdvert S)
      (Dynamic.regimes (goldilocksLeaders S) (goldilocksSleepyAdvert S)
        (TableRule.views M (TableRule.goldilocksHost S))) V :=
  TableRule.occurs_view (by omega) (TableRule.weighted_occurs_of S (sleepyAdvert_admissible S)
    (fits S) (tolerant S) M V ((sleepyAdvert_room S).2 h5))

section Late
variable (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
  (V : Type) [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V) {Δ : Time} (hΔ : 1 < Δ)
  (k : Nat) (X : ℕ+)
include hq h5 hΔ

/-- **An outage with late messages and a transaction at stake occurs for every setup**, at every
delay above 1, armed as late as wished and at every leader gap `X`. -/
theorem lateOutage_every :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V),
      StaticFaults rho.point ∧ (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksSleepyAdvert S) Δ X rho T b₀ b₁ u :=
  have : S.Stock := ⟨hq⟩
  lateOutage_of_numbers (Obligations.sleepyNumbers_every S) (sleepyAdvert_admissible S)
    ((sleepyAdvert_room S).2 h5) h5 hΔ k X

/-- **The same with growing faults**: the reader `u` is compromised at `κ`, after its stable read,
and another node is ready after both that and the recovery point. -/
theorem lateOutage_growth_every :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (u : V) (κ : Time),
      (k : Time) * Δ ≤ T ∧
      LateOutage (goldilocksLeaders S) (goldilocksSleepyAdvert S) Δ X rho T b₀ b₁ u ∧ T < κ ∧
      u ∈ rho.point.faultyAt κ ∧
      ∃ w t, b₁ + delays rho (goldilocksSleepyAdvert S).params.recovery ≤ t ∧ κ ≤ t ∧
        t ≤ rho.horizon ∧
        rho.point.Ready (delays rho (goldilocksSleepyAdvert S).params.catchUp) w t :=
  have : S.Stock := ⟨hq⟩
  lateOutage_growth_of_numbers (Obligations.sleepyNumbers_every S) (sleepyAdvert_admissible S)
    ((sleepyAdvert_room S).2 h5) h5 hΔ k X

end Late

/-- With a timeout of five slots no assumption set exists, so nothing under
`∀ A : ContractAssumptions S` speaks about such a setup. -/
theorem noAssumptions {S : Setup} (h : S.δt = 5) : IsEmpty (ContractAssumptions S) :=
  ⟨fun A => by have := A.six_le_δt; omega⟩

end Consensus.Goldilocks
end
