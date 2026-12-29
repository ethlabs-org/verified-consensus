module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Kernel of post-reset fast-lock compatibility

State-level steps of the cross-node fast-lock argument, in one frame. A fast lock is written
either by the optimistic step (three quarters of the committee among the actual signers) or
by the regular step (half of the committee as non-equivocating resolved supporters, below a
strict majority of the participants).

* Two such signer sets of one slot meet, e.g. a three-quarter set and a half set in some signer.
  A common signer whose counted ballot is the same on both sides makes the
  two targets comparable (`comparable_of_common`).
* Across slots, `unlock` moves every older lock onto the line of a target that half of the
  committee supports or opposes by equivocation (`unlock_comparable_of_opposed`). The hypothesis
  that the counted ballots are in the reader's *resolved* support is where an optimistic lock's
  `actual` count, which reads held ballots, must meet the unlock count, which reads resolved
  ones.
* A fast lock whose honest counted ballots all extend `x` is comparable with `x`. -/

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
