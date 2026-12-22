module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State
public import ConsensusLean.Dynamic.Spec.Binding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Quorum

public section

/-! # The dual-quorum family of dynasty configurations

Each configuration's model tests both frozen snapshots against one third of their weight;
two configurations are compatible exactly when they share a snapshot. -/

namespace Consensus.Goldilocks

private theorem mass_mono {n : Nat} (w : Weight (Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : mass w S ≤ mass w T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem below_mono {n : Nat} {w : Weight (Fin n)} {F' F : Finset (Fin n)}
    (h : F' ⊆ F) (hf : Valset.Below w F (1 / 3)) : Valset.Below w F' (1 / 3) := by
  refine ⟨hf.1, lt_of_le_of_lt ?_ hf.2⟩
  exact_mod_cast mass_mono w h

private theorem below_third {n : Nat} {w : Weight (Fin n)} {F : Finset (Fin n)}
    (hf : Valset.Below w F (1 / 3)) : 3 * mass w F < total w := by
  have hq : (3 : ℚ) * mass w F < total w := by linarith [hf.2]
  exact_mod_cast hq

private theorem weighted_honest {n : Nat} (p : Snapshot (Fin n)) (F : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) : Dynasty.quorum p (Finset.univ \ F) := by
  have h : (2 * total p.weights + 2) / 3 ≤ mass p.weights (Finset.univ \ F) :=
    FG.weighted_honest_quorum p.weights F (below_third hf)
  exact ⟨hf.1, by omega⟩

private theorem weighted_share {n : Nat} (p : Snapshot (Fin n)) (F S T : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) (hs : Dynasty.quorum p S)
    (ht : Dynasty.quorum p T) : ∃ v ∈ S ∩ T, v ∉ F := by
  have hS : (2 * total p.weights + 2) / 3 ≤ mass p.weights S := by have := hs.2; omega
  have hT : (2 * total p.weights + 2) / 3 ≤ mass p.weights T := by have := ht.2; omega
  exact FG.weighted_quorum_share p.weights F S T (below_third hf) hS hT

/-- Dual-quorum configurations are compatible exactly when they share one frozen
snapshot. -/
noncomputable def QuorumFamily.dynasty (n : Nat) (App : Type) :
    QuorumFamily (Dynasty.Cfg n App) n where
  model c := {
    Q := Dynasty.dualQuorum c
    mono := by
      intro S T h hs
      exact ⟨⟨hs.1.1, le_trans hs.1.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩,
        ⟨hs.2.1, le_trans hs.2.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩⟩
    Ok := fun F => Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3)
    Ok_mono := fun h hf => ⟨below_mono h hf.1, below_mono h hf.2⟩
    honest := fun F hf => ⟨weighted_honest _ F hf.1, weighted_honest _ F hf.2⟩
    share := fun F S T hf hs ht => weighted_share _ F S T hf.1 hs.1 ht.1 }
  Compat c d := ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p
  shareAcross := by
    rintro c d F S T ⟨p, hc, hd⟩ hf hg hs ht
    have budget : Valset.Below p.weights F (1 / 3) := by
      rcases hc with rfl | rfl
      exacts [hf.1, hf.2]
    have left : Dynasty.quorum p S := by
      rcases hc with rfl | rfl
      exacts [hs.1, hs.2]
    have right : Dynasty.quorum p T := by
      rcases hd with rfl | rfl
      exacts [ht.1, ht.2]
    exact weighted_share p F S T budget left right

theorem QuorumFamily.dynasty_quorum (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (S : Finset (Fin n)) :
    ((dynasty n App).model c).Q S ↔ Dynasty.dualQuorum c S := by rfl

theorem QuorumFamily.dynasty_budget (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (F : Finset (Fin n)) :
    ((dynasty n App).model c).Ok F ↔
      Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3) := by rfl

theorem QuorumFamily.dynasty_compatible (n : Nat) (App : Type) (c d : Dynasty.Cfg n App) :
    (dynasty n App).Compat c d ↔ ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p := by rfl

end Consensus.Goldilocks

end
