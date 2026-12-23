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

/-- Choose the latest completed renewal window and extract its live candidate.
The update, interval viability and candidate suppliers are independent of FG
execution, honesty and arming conventions. -/
theorem candidate_of_renewal_suppliers {sp : ACParams} {FGP : Type}
    {tr : AC.GTrace sp FGP} {U : Set (AC.Blk sp.n FGP)}
    {y : Fin sp.n} {i u : Nat} {P : AC.Blk sp.n FGP}
    {ell : ACLabel (AC.goldilocksAC sp FGP)}
    (hm : Monotone tr.time) (ht : 0 ≤ tr.time i)
    (hlo : sp.ts (u + 1 : Nat) + 2 * sp.Δ < tr.time i)
    (Viable : Nat → Nat → AC.Blk sp.n FGP → Prop)
    (hupdate : ∀ r, u ≤ r → sp.ts r + 6 * sp.Δ < tr.time i →
      ∃ j D CV, AC.FastUpdateAt tr y j r D CV ∧ Anc U P D ∧ Viable r j D)
    (hcandidate : ∀ r j D CV, u ≤ r → j < i →
      AC.FastUpdateAt tr y j r D CV → Anc U P D → Viable r j D →
      sp.slot (tr.time i) ≤ r + 2 →
      ∃ B ∈ AC.toFGCandidates sp (tr.state y i) ell.frame (tr.time i), Anc U P B) :
    ∃ B ∈ AC.toFGCandidates sp (tr.state y i) ell.frame (tr.time i), Anc U P B := by
  obtain ⟨r, hur, hupd, hσr⟩ := completed_renewal_slot ht hlo
  obtain ⟨j, D, CV, hfu, hPD, hv⟩ := hupdate r hur hupd
  have hji : j < i := by
    obtain ⟨ellj, C, hu, _⟩ := hfu
    by_contra hn
    have := hm (show i ≤ j by omega)
    linarith [hu.2.2.1]
  exact hcandidate r j D CV hur hji hfu hPD hv hσr

end Consensus.Goldilocks.Healing.Growing

end
