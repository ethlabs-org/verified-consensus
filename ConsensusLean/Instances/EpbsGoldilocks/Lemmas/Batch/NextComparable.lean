module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The blocks behind a node and behind the anchor

The beacon of a node with a root in the frame is a block of the frame with this root. The anchor's
root is in the frame, if the frame holds its root `F`. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The beacon of a node with a root in the frame carries that root. -/
theorem beacon_spec {x : Node} (h : ∃ B ∈ Φ.tree, B.root = x.root) :
    beacon sp Φ x ∈ Φ.tree ∧ (beacon sp Φ x).root = x.root := by
  classical
  unfold beacon
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The anchor has a root in the frame. -/
theorem anchor_root (hF : Φ.F ∈ Φ.tree) :
    ∃ B ∈ Φ.tree, B.root = (anchor sp A Φ t).root := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
  · rw [h]; exact ⟨Φ.F, hF, rfl⟩
  · rw [← h]; exact live_root hl

end Consensus.EpbsGoldilocks.AC

end
