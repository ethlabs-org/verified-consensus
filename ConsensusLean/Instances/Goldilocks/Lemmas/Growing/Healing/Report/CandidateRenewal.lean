module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams)

/-- A completed renewal no older than the preceding two slots exists after
the first renewal deadline. -/
theorem completed_renewal_slot {sp : ACParams} {t : Time} {u : Nat}
    (ht : 0 ≤ t) (hlo : sp.ts (u + 1 : Nat) + 2 * sp.Δ < t) :
    ∃ r, u ≤ r ∧ sp.ts r + 6 * sp.Δ < t ∧ sp.slot t ≤ r + 2 := by
  have hΔ := sp.toParams.hΔ
  have hlo' := (AC.ts_le_iff_le_slot sp ht _).2 (le_refl (sp.slot t : Int))
  have hu := (AC.ts_le_iff_le_slot sp ht ((u + 1 : Nat) : Int)).1 (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ, sp.slot t = u + 1 + σ := ⟨sp.slot t - (u + 1), by omega⟩
  rw [hσ] at hlo' ⊢
  simp only [ACParams.ts] at hlo hlo' ⊢
  push_cast at hlo hlo'
  -- the renewal of the preceding slot is completed `2Δ` after the start of the current slot
  by_cases hlate : 4 * ((u : Time) + 1 + σ) * sp.Δ + 2 * sp.Δ < t
  · exact ⟨u + σ, by omega, by push_cast; linarith, by omega⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ, σ = τ + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl
      exact hlate (by push_cast; linarith))
    push_cast at hlo'
    exact ⟨u + τ, by omega, by push_cast; linarith, by omega⟩

end Consensus.Goldilocks.Healing.Growing

end
