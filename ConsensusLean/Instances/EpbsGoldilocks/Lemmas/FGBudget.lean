module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The faulty validators as keys

The keys that are not honest at a time are as many as the validators that are faulty then. This is
the count that the finality lemmas take. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The keys not honest at `t` are exactly the faulty validators at `t`. -/
theorem honestKeys_compl_ncard (r : (epbsSystem ep V).Run) (t : Time) :
    ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ.ncard =
      r.2.point.faultCount t := by
  have he : ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt t) : Set V) := by
    ext k
    simp [EnvPoint.HonestAt]
  rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
  · rfl
  · rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _

end Consensus.EpbsGoldilocks

end
