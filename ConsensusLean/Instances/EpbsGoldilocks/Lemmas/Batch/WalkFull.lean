module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # Scores under honest votes above a node

The honest votes of a slot may be anywhere above a node `x₀`, not at it: an equivocating proposer
of the next slot may split them between children of `x₀`. All of them count for the ancestors of
`x₀`, and none for a node off its line. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n}

open Classical in
/-- Honest signers whose only held vote is above `x₀` are counted for every ancestor of `x₀`,
and for no node off `x₀`'s line. -/
theorem score_bounds_above (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {D : Declaration sp.n Node} {x₀ x : Node} (seats H : Finset (Fin sp.n))
    (hPart : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x₀ a.target ∧
      ∀ a' ∈ D.held, a'.signer = k → a' = a) (w : Bool := false) :
    (Extends Φ x x₀ → H.card ≤ D.score (Extends Φ x) w) ∧
      (¬ Extends Φ x x₀ ∧ ¬ Extends Φ x₀ x → D.score (Extends Φ x) w ≤ (seats \ H).card) := by
  have h := score_bounds_of (T := Extends Φ x₀) (p := Extends Φ x) seats H hPart hVotes w
  exact ⟨fun hx => h.1 fun _ hy => hx.trans hy, fun hx => h.2 fun _ hy hxy =>
    (extends_total hRoot hy hxy).elim hx.2 hx.1⟩

end Consensus.EpbsGoldilocks.AC

end
