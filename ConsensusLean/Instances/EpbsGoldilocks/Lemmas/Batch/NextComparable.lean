module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # An honest next-slot HEAD vote stays on the candidate's line

The cut-down A1.1 step of G4(b): a voter of a later slot whose merged view of the candidate's
slot holds more than two thirds of the seats as unique resolved votes above the candidate, whose
anchor after the batch unlock is on the candidate's line, and whose walk domain contains that
line, votes at or above the candidate. The domain hypothesis is the FG viability of the line;
the readiness hypothesis is the sample timeliness of its FULL ancestors. -/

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
