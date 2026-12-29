module
public import ConsensusLeanLayers.Slots.Map
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Everybody in a committee of a healthy run votes, or counts among the others -/

namespace Consensus.Layers.Slots.World

variable {V M B : Type} {w : World V M B} [Fintype V] [DecidableEq V]

/-- **In a healthy run each committee member votes, or counts among the others.** -/
theorem healthyFull {g : Time} (hb : w.back ≤ 0) (ha : 0 ≤ w.ahead) {s : Nat}
    (hS : w.ready s ⊆ w.voters s)
    (hH : ∀ v t, max g 0 ≤ t → t ≤ w.time s 2 → w.point.HonestAt v t → w.point.env.awake v t = true)
    (hs : max g 0 + w.catchUp + 1 ≤ w.time s 0) (hz : w.time s 2 ≤ w.point.horizon) :
    w.committee s ⊆ w.voters s ∪ w.others s := by
  intro x hx
  have h02 := w.time_mono s (show 0 ≤ 2 by omega)
  by_cases hF : (w.view s).HonestAt x (w.time s 2)
  · refine Finset.mem_union_left _ (hS (Finset.mem_inter.2 ⟨?_, hx⟩))
    have hr : (w.view s).Ready w.catchUp x (w.time s 2) := by
      refine ⟨hF, fun u hu hu' => hH x u ?_ hu'
        (view_honest hF (hu'.trans (by linarith)) (hu'.trans hz))⟩
      have := le_max_right 0 (w.time s 2 - w.catchUp - 1)
      linarith
    simpa [EnvPoint.readyAt] using hr
  · refine Finset.mem_union_right _ ?_
    unfold others
    rw [ite_eq_left hb]
    exact Finset.mem_inter.2 ⟨not_not.1 hF, hx⟩

end Consensus.Layers.Slots.World
end
