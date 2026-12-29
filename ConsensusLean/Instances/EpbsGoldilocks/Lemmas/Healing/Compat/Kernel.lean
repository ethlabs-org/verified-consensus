module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The ballots behind a count

In one frame: every actual signer of a node has a held ballot that extends the node and names a
block of the frame. A score of at least `m`, without a wildcard, comes from `m` participants with
exactly one held ballot each, which is resolved and counts for the score. -/

public section

namespace Consensus.EpbsGoldilocks.Compat

variable {n : Nat}

variable {Φ : Frame n}

open Classical in
/-- Every actual signer of `x` has a held ballot extending `x` whose root is in the frame. -/
theorem mem_actual {V : Declaration n Node} {x : Node} {k : Fin n}
    (hk : k ∈ Confirmation.actual Φ V x) :
    ∃ b ∈ V.held, b.signer = k ∧ Extends Φ x b.target ∧ ∃ B ∈ Φ.tree, B.root = b.target.root := by
  unfold Confirmation.actual at hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hb, hx, hr⟩ := Finset.mem_filter.mp hb
  exact ⟨b, hb, rfl, hx, hr⟩

/-- **The direct supporters behind a score.** A score of at least `m` (without wildcard) names
`m` participants, each with exactly one held ballot, resolved and positive. -/
theorem exists_score_set {D : Declaration n Node} {P : Node → Prop} :
    ∃ T : Finset (Fin n), T.card = D.score P ∧ T ⊆ D.participants ∧
      ∀ k ∈ T, ∃ b ∈ D.held, b.signer = k ∧ b ∈ D.support ∧ P b.target ∧
        ∀ b' ∈ D.held, b'.signer = k → b' = b := by
  classical
  refine ⟨D.participants.filter fun i =>
      let own := D.held.filter fun v => v.signer = i
      if 1 < own.card then false = true else ∃ v ∈ own, v ∈ D.support ∧ P v.target,
    by unfold Declaration.score; convert rfl, Finset.filter_subset _ _, fun k hk => ?_⟩
  obtain ⟨-, hk⟩ := Finset.mem_filter.mp hk
  by_cases h : 1 < (D.held.filter fun v => v.signer = k).card
  · simp only [h, ite_true] at hk
    cases hk
  simp only [h, ite_false] at hk
  obtain ⟨b, hb, hs, hp⟩ := hk
  obtain ⟨hbh, rfl⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hbh, rfl, hs, hp, fun b' hb' hk' => ?_⟩
  exact Finset.card_le_one.mp (not_lt.mp h) b' (Finset.mem_filter.mpr ⟨hb', hk'⟩) b hb

end Consensus.EpbsGoldilocks.Compat

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

end AC

end Consensus.EpbsGoldilocks

end
