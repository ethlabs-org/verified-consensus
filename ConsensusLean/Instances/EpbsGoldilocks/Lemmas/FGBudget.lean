module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The FG fault budget of an ePBS run

The FG proofs consume two facts about the faulty validators `F` at a read, each a budget on
their weight `∑ v ∈ F, w v` against the FG quorum `⌈2W/3⌉` of the total weight `W`:

* `FGMeetBudget w F`: `F` weighs less than a quorum, so every quorum has a signer outside `F`;
* `FGShareBudget w F`: `F` weighs less than `2⌈2W/3⌉ − W`, the least weight two quorums share,
  so any two quorums share a signer outside `F`.

Stock FG is the unit weight `w = fun _ => 1`, where the first budget is the count `|F| < q`
(`fgMeetBudget_unit`). Healthy supplies the budget: at most a third of the weight
(`fgShareBudget_of_faultCount`). A read turns a unit budget into the count of keys not honest at
the read time (`FGMeetBudget.honestKeys`), the form the stock FG store lemmas take. -/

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
