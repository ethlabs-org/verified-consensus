module
public import ConsensusLeanTest.Layers.Slots.TodayRunSleepy
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main

public section

/-! # The situations of `EngineCorrect` occur

Not part of the design and not measured. The runs come from the certified `GoldilocksRegimesOccur`,
at a setup with stock quorums. With optimistic confirmation on, its committees must have at least
two members. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

/-- **`EngineSleepyCorrect` is not about nothing.** At every setup, among any validators that are
enough for the fractions (at least five), at every message delay above 1, there is a clean run in
both situations:

* sleepy, with the leaders that liveness asks for;
* with an outage, before which somebody read and after which somebody reads.

In both somebody is faulty and somebody is honest. -/
theorem engineSleepyOccurs {S : Setup} (hq : S.Stock)
    {on : Bool} (ho : S.optimistic = on) (hm : on = true → ∀ gp, 2 ≤ S.vote.committeeSize gp)
    (V : Type) [Fintype V] [DecidableEq V]
    (room : (ourSleepyAdvert S).params.Room (Fintype.card V)) (Δ : Time) (hΔ : 1 < Δ) :
    let L := shapeLeaders S
    let K := ourSleepyAdvert S
    (∀ cap i, ∃ (E : Env V) (rho : Run (compiled (goldilocks S)) E), E.ΔAC = Δ ∧ Clean S rho on ∧
      StaticFaults rho.point ∧ Sleepy K rho ∧ LedOn L K rho cap i 0 rho.horizon) ∧
    ∃ (E : Env V) (rho : Run (compiled (goldilocks S)) E) (T b₀ b₁ : Time), E.ΔAC = Δ ∧
      Clean S rho on ∧ StaticFaults rho.point ∧ Outage K rho T b₀ b₁ ∧
        OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁
          rho.point := by
  have occ := (iff_compiled S fun _ L =>
    SleepyOccurs L (goldilocksSleepyAdvert S) (regimes (goldilocksSleepyAdvert S)) V).1
      ((Growing.regimes_occur S V hq.quorum_eq).1 room)
  have clean : ∀ {E : Env V} {rho : Run (compiled (goldilocks S)) E}, CleanAt Δ rho →
      E.ΔAC = Δ ∧ Clean S rho on := fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, h4, hq, ho, fun h => hm h _⟩
  refine ⟨fun cap i => ?_, ?_⟩
  · obtain ⟨E, rho, h1, h2, ⟨h3, h4⟩, -⟩ := occ.sleepy cap i Δ hΔ
    exact ⟨E, rho, (clean h1).1, (clean h1).2, h2, h3, h4⟩
  · obtain ⟨E, rho, T, b₀, b₁, -, h1, h2, h3, -, h4, -⟩ := occ.outage Δ 0 hΔ
    exact ⟨E, rho, T, b₀, b₁, (clean h1).1, (clean h1).2, h2, h3, h4⟩

/-- **The healthy part of `EngineCorrect` is not about nothing** either: from any time `g` on there
is a healthy clean run with the leaders that liveness asks for, and with two users to compare after
the heal point. -/
theorem engineOccurs {S : Setup} (A : ContractAssumptions S) (hq : S.Stock)
    {on : Bool} (ho : S.optimistic = on) (hm : on = true → ∀ gp, 2 ≤ S.vote.committeeSize gp)
    (V : Type) [Fintype V] [DecidableEq V]
    (room : (ourAdvert A).params.Room (Fintype.card V)) (Δ : Time) (hΔ : 1 < Δ) :
    let L := shapeLeaders S
    let K := ourAdvert A
    ∀ cap i g, 0 ≤ g → ∃ (E : Env V) (rho : Run (compiled (goldilocks S)) E), E.ΔAC = Δ ∧
      Clean S rho on ∧ StaticFaults rho.point ∧ Healthy K rho g ∧
        LedOn L K rho cap i (readyFrom K rho g) rho.horizon ∧
          SafeActive (delays rho K.params.catchUp) (healFrom K rho cap i g) rho.point := by
  have occ := (iff_compiled S fun _ L =>
    Occurs L (goldilocksAdvert A) (regimes (goldilocksAdvert A)) V).1
      ((Growing.regimes_occur S V hq.quorum_eq).2 A room)
  intro L K cap i g hg
  obtain ⟨E, rho, ⟨h1, k1, k2, k3⟩, h2, ⟨-, h3, h4⟩, -, h5⟩ := occ.healthy cap i Δ g hΔ hg
  exact ⟨E, rho, h1, ⟨k1, k2, k3, hq, ho, fun h => hm h _⟩, h2, h3, h4, h5⟩

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineSleepyOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineSleepyOccurs

/-- info: 'Consensus.Layers.Slots.TodayRun.engineOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineOccurs
end
