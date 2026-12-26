module
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Combined.TodayLocksObligations
import Mathlib.Tactic.Linarith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A check of the obligations of today's locks

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Today

open Chain

open Goldilocks.AC in
theorem sameExpiry : SameExpiry := by
  classical
  intro FGP sp L Φ t s blocks hsub hinj
  have e : {e | ∃ M ∈ asHeld sp L Φ t s blocks, M.kind = "fast" ∧ e = M.last} =
      {e | ∃ l ∈ liveLocks sp L Φ t, l.fast = true ∧ l.slot < s ∧ e = l.expiry} := by
    ext e
    constructor
    · rintro ⟨M, ⟨l, hl, h1, h2, C, hC, h3, -, h4, h5⟩, h6, rfl⟩
      rw [h6] at h5
      by_cases hT : C ∈ Φ.tree
      · by_cases hf : l.fast = true
        · exact ⟨_, ⟨l, hl, C, hT, h3, h1, rfl⟩, hf, h2, h4⟩
        · simp [hT, hf] at h5
      · simp [hT] at h5
    · rintro ⟨_, ⟨l, hl, C, hC, h3, h1, rfl⟩, hf, h2, rfl⟩
      have hf : l.fast = true := hf
      exact ⟨⟨"fast", C, l.expiry⟩, ⟨l, hl, h1, h2, C, hsub hC, h3, rfl, rfl, by simp [hC, hf]⟩, rfl, rfl⟩
  unfold addsUp fastExpiry
  dsimp only
  rw [e]
  split <;> rfl

open Goldilocks.AC in
theorem passedCount : PassedCount := by
  classical
  intro FGP sp hck C
  have hΔ : (0 : Int) < sp.toParams.Δ := sp.toParams.hΔ
  have hslot : sp.slot (sp.toParams.slotTime 2) = 2 := by
    refine Nat.findGreatest_eq_iff.2 ⟨?_, fun _ => le_rfl, fun n h1 _ h2 => ?_⟩
    · rw [sp.slotTime_eq]
      have h1 : (1 : Int) ≤ sp.toParams.Δ := hΔ
      refine (Int.le_toNat (show (0 : Int) ≤ _ by push_cast; linarith)).2 (show ((2 : Nat) : Int) ≤ _ by push_cast; linarith)
    · rw [sp.slotTime_eq, sp.slotTime_eq] at h2
      have h2 : (4 * sp.toParams.Δ : Int) * n ≤ 4 * sp.toParams.Δ * (2 : Nat) := h2
      have h4 : (0 : Int) < n - 2 := by omega
      push_cast at h2
      nlinarith [mul_pos hΔ h4]
  have he : liveLocks sp {⟨C.root, 0, true, 2⟩} ⟨∅, C, ∅⟩ (sp.toParams.slotTime 2) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hB, _⟩ => hB.elim
  refine ⟨{⟨C.root, 0, true, 2⟩}, ⟨∅, C, ∅⟩, sp.toParams.slotTime 2, 1, ?_, hslot, ?_⟩
  · rintro _ rfl
    exact ⟨rfl, hslot.le, rfl, rfl⟩
  · have e : {e | ∃ M ∈ {M : Lock _ | ∃ l ∈ ({⟨C.root, 0, true, 2⟩} : Set Goldilocks.AC.Lock), M = ⟨"fast", C, l.expiry⟩}, M.kind = "fast" ∧ e = M.last} = {2} := by
      ext e
      constructor
      · rintro ⟨_, ⟨_, rfl, rfl⟩, -, rfl⟩; rfl
      · rintro rfl; exact ⟨_, ⟨_, rfl, rfl⟩, rfl, rfl⟩
    unfold addsUp fastExpiry
    dsimp only
    rw [e, he]
    simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false, Set.not_nonempty_empty, ite_false, Set.singleton_nonempty, ite_true, csSup_singleton]
    omega

end Consensus.Layers.Today
end
