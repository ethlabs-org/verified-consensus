module
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The outage window and its slot labels -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks


open Goldilocks.AC (ACParams)

/-- The outage window starts `k` slots before the cover label, clamped to the horizon: the locks
that carry a read through the outage are written from saved rows of these slots. -/
def outageWinStart (sp : ACParams) (b₀ hor : Time) : Time :=
  min (sp.ts ((coverLabel sp b₀ : Int) - sp.k)) hor

/-- The outage window ends at the update of the last slot that can vote by the cover lock, clamped
to the horizon. The window is `8k + 6` delays long. -/
def outageWinEnd (sp : ACParams) (b₀ hor : Time) : Time :=
  min (sp.ts (coverLabel sp b₀ + sp.k : Nat) + 6 * sp.Δ) hor

theorem outageWinStart_eq (sp : ACParams) (b₀ hor : Time) :
    outageWinStart sp b₀ hor = min (sp.ts ((coverLabel sp b₀ : Int) - sp.k)) hor := by rfl

theorem outageWinEnd_eq (sp : ACParams) (b₀ hor : Time) :
    outageWinEnd sp b₀ hor = min (sp.ts (coverLabel sp b₀ + sp.k : Nat) + 6 * sp.Δ) hor := by rfl

theorem outageWinEnd_le_horizon (sp : ACParams) (b₀ hor : Time) :
    outageWinEnd sp b₀ hor ≤ hor := by rw [outageWinEnd_eq]; exact min_le_right _ _

theorem outageWinStart_le {sp : ACParams} {b₀ hor : Time} {s : Int}
    (hs : (coverLabel sp b₀ : Int) - sp.k ≤ s) : outageWinStart sp b₀ hor ≤ sp.ts s :=
  (min_le_left _ _).trans ((ts_le_iff sp).2 hs)

/-- Everything up to the update of a slot that can vote by the cover lock is in the window. -/
theorem le_outageWinEnd {sp : ACParams} {b₀ hor t : Time} {s : Nat}
    (hs : s ≤ coverLabel sp b₀ + sp.k) (ht : t ≤ sp.ts s + 6 * sp.Δ) (hth : t ≤ hor) :
    t ≤ outageWinEnd sp b₀ hor :=
  le_min (ht.trans (add_le_add_left ((ts_le_iff sp).2 (by exact_mod_cast hs)) _)) hth

/-- The first slot label whose vote offset reaches the stop. -/
noncomputable def outageRestoredLabel (sp : ACParams) (b₁ : Time) : Nat := by
  classical
  exact if h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ then Nat.find h else 0

theorem outageRestoredLabel_eq (sp : ACParams) (b₁ : Time) :
    outageRestoredLabel sp b₁ = (by
      classical
      exact if h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ then Nat.find h else 0) := by
  classical
  rfl

variable {sp : ACParams} {T b₀ b₁ hor : Time}

/-- The cover-label gates, budget, window and look-back in node units. -/
theorem outage_window_numbers (hT : 0 ≤ T) (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀)
    (hb : b₀ ≤ b₁) (hbud : b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ)
    (hhor : 0 ≤ hor) :
    let j₀ := coverLabel sp b₀
    (sp.ts j₀ + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (j₀ + 1 : Nat) + 2 * sp.Δ ∧
      b₁ - b₀ ≤ (4 * (sp.k : Time) - 5) * sp.Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ sp.ts (j₀ + sp.k : Nat) + sp.Δ ∧ sp.ts j₀ + sp.Δ < b₁ ∧
      ∀ t, t ≤ sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ → t ≤ hor →
        t ≤ outageWinEnd sp b₀ hor) ∧
    (0 ≤ outageWinStart sp b₀ hor ∧
      outageWinStart sp b₀ hor ≤ sp.ts ((j₀ : Int) - sp.k)) ∧
    max 0 (outageWinEnd sp b₀ hor - (8 * sp.k + 6) * sp.Δ) ≤
      outageWinStart sp b₀ hor := by
  intro j₀
  have hΔ := sp.toParams.hΔ
  have hk : (0 : Time) ≤ sp.k := by positivity
  have hb0 : 2 * sp.Δ ≤ b₀ := by linarith [mul_nonneg hk hΔ.le]
  obtain ⟨hg₁, hg₂⟩ := coverLabel_gates (sp := sp) hb0
  have hkj := (armed_label_lt (σ := 0) hT hlag
    (by simpa [Goldilocks.AC.ACParams.ts] using hT)).2
  have hkj' : (sp.k : Int) < j₀ := by exact_mod_cast hkj
  have hjnonneg : (0 : Time) ≤ (j₀ : Int) - sp.k := by
    exact_mod_cast (show (0 : Int) ≤ (j₀ : Int) - sp.k by omega)
  change 4 * sp.Δ * (j₀ : Int) + 2 * sp.Δ ≤ b₀ at hg₁
  change b₀ < 4 * sp.Δ * (j₀ : Int) + 6 * sp.Δ at hg₂
  have hS : 0 ≤ sp.ts ((j₀ : Int) - sp.k) := mul_nonneg (by positivity) hjnonneg
  rw [outageWinStart_eq, outageWinEnd_eq]
  have hz := min_le_left (sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ) hor
  have hzh := min_le_right (sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ) hor
  have hη : (0 : Time) ≤ (8 * sp.k + 6) * sp.Δ := by positivity
  refine ⟨⟨hg₁, ?_, by linarith, hb, ?_, ?_, fun t ht hth => le_min ht hth⟩,
    ⟨le_min hS hhor, min_le_left _ _⟩,
    le_min (max_le hS (by
      refine (sub_le_sub_right hz _).trans ?_
      simp only [Goldilocks.AC.ACParams.ts]
      push_cast
      linarith)) (max_le hhor (by linarith))⟩
  all_goals
    simp only [Goldilocks.AC.ACParams.ts]
    push_cast
    linarith

theorem outageRestoredLabel_spec (hT : 0 ≤ T)
    (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀) (hb : b₀ ≤ b₁)
    (hbud : b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ) :
    b₁ ≤ sp.ts (outageRestoredLabel sp b₁) + sp.Δ ∧
      ∀ s : Nat, b₁ ≤ sp.ts s + sp.Δ → outageRestoredLabel sp b₁ ≤ s := by
  classical
  have hn := (outage_window_numbers hT hlag hb hbud (hor := 0) le_rfl).1.2.2.2.2.1
  have h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ := ⟨_, hn⟩
  simp only [outageRestoredLabel_eq, h, ↓reduceDIte]
  exact ⟨Nat.find_spec h, fun s hs => Nat.find_min' h hs⟩

end Consensus.ProtocolBlocks

end
