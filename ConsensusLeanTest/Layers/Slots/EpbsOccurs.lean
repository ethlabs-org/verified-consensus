module
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The situations of `EngineRuns` occur

The runs come from the certified `EpbsRegimesOccur`. They are examples, and no other statement about
the engine rests on them. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks TodayEpbs

/-- **There is a clean run in each situation.** -/
theorem engineOccurs : EngineOccurs := by
  intro ep V _ _ hq hm room Δ hΔ
  have occ := EpbsGoldilocks.Correct.regimes_occur ep V hq room
  have h4 : 4 < Fintype.card V := by
    have h : (1 : ℚ) < 1 / 3 * ((Fintype.card V : ℚ) - 1) := room.2.1
    have h : (4 : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h
  have clean : ∀ {E : Env V} {rho : Run (epbsFamily ep) E}, CleanAt Δ rho →
      E.ΔAC = Δ ∧ Clean (ep := ep) (V := V) ⟨E, rho⟩ := fun ⟨h1, h2, h3, h4'⟩ =>
    ⟨h1, h2, h3, h4', hq, le_min (by omega) hm⟩
  refine ⟨fun cap i => ?_, fun cap i g hg => ?_, ?_⟩
  · obtain ⟨E, rho, h1, h2, ⟨h3, h4⟩, -⟩ := occ.sleepy cap i Δ hΔ
    exact ⟨⟨E, rho⟩, (clean h1).1, (clean h1).2, h2, h3, h4⟩
  · obtain ⟨E, rho, h1, h2, ⟨-, h3, h4⟩, -, h5⟩ := occ.healthy cap i Δ g hΔ hg
    exact ⟨⟨E, rho⟩, (clean h1).1, (clean h1).2, h2, h3, h4, h5⟩
  · obtain ⟨E, rho, T, b₀, b₁, -, h1, h2, h3, -, h4, -⟩ := occ.outage Δ 0 hΔ
    exact ⟨⟨E, rho⟩, T, b₀, b₁, (clean h1).1, (clean h1).2, h2, h3, h4⟩

end Consensus.Layers.Slots.EpbsRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.EpbsRun.engineOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.EpbsRun.engineOccurs
end
