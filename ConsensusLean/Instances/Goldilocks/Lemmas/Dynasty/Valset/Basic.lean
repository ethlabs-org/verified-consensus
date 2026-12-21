module
public import ConsensusLean.Dynamic.Spec.Shape
public import ConsensusLean.Dynamic.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus

end Consensus

namespace Consensus.Valset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : WSystem V}

omit [DecidableEq V] in
theorem mass_pull (e : Slot V ≃ V) (w : Weight (Slot V)) (A : Finset V) :
    mass (pull e w) A = mass w (A.map e.symm.toEmbedding) := by
  simp only [mass, pull, Finset.sum_map, Equiv.toEmbedding_apply]

omit [DecidableEq V] in
theorem total_pull (e : Slot V ≃ V) (w : Weight (Slot V)) :
    total (pull e w) = total w := by
  rw [total, mass_pull]
  simp only [Equiv.toEmbedding, Finset.map_univ_equiv, total]

omit [DecidableEq V] in
/-- Faulting only the validator of a light slot meets the one-third and two-thirds bounds. -/
theorem below_light (e : Slot V ≃ V) (w : Weight (Slot V)) {v : Slot V}
    (hv : 3 * w v < total w) :
    Below (pull e w) {e v} (1 / 3) ∧ Below (pull e w) {e v} (2 / 3) := by
  have htot : total (pull e w) = total w := total_pull e w
  have hmass : mass (pull e w) {e v} = w v := by
    simp [mass, pull]
  have hpos : 0 < total w := by omega
  have hq : (w v : ℚ) * 3 < total w := by exact_mod_cast (by omega : w v * 3 < total w)
  have hpos' : (0 : ℚ) < total w := by exact_mod_cast hpos
  refine ⟨⟨htot ▸ hpos, ?_⟩, ⟨htot ▸ hpos, ?_⟩⟩ <;> rw [hmass, htot] <;> linarith

/-- Realizability is a separate weighted obligation: stock fit/tolerance alone
cannot imply it for arbitrary policies (a single weighted whale may preclude a
faulty-and-honest clean witness). Do not advertise such a sufficiency theorem. -/
theorem dynamic_regimes_of_obligations {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info]
    (F : DynamicShapeAdapter O Info V) (K : CapabilityContract Blocks.ProgressReq)
    (h : DynamicShapeObligations F K) : Review.DynamicRegimesRealizable F K.base := h.active

end
/-- A horizon fault budget gives the pair budget at every look-ahead: both members of
each test are below one third at the horizon, every look-ahead is clamped to the
horizon, and faults only grow. -/
theorem pairBudget_of_horizonBudget {V : Type} [Fintype V] {S : WSystem V}
    {I : Interface S} {r : S.Run}
    (h : HorizonBudget S I r) (ahead : Time) : PairBudget S I ahead r := by
  intro v i hi hv a b hab
  left
  obtain ⟨⟨hpos, hlt⟩, -⟩ := h v i hi hv a b hab
  refine ⟨hpos, ?_⟩
  have hsub : (S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i)) ⊆
      (S.pt r).faultyAt (S.pt r).horizon :=
    (S.pt r).faultyAt_mono (min_le_right _ _)
  have hm : (mass a.snapshot.weights
      ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) : ℚ) ≤
      mass a.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) := by
    exact_mod_cast Finset.sum_le_sum_of_subset hsub
  have ht : (0 : ℚ) < total a.snapshot.weights := by exact_mod_cast hpos
  linarith

end Consensus.Valset
end
