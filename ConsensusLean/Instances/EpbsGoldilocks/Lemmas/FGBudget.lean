module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGBudget.Count
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The FG fault budget of an ePBS run

The FG proofs consume two facts about the faulty validators `F` at a read, each a budget on
their weight `∑ v ∈ F, w v` against the FG quorum `⌈2W/3⌉` of the total weight `W`:

* `FGMeetBudget w F`: `F` weighs less than a quorum, so every quorum has a signer outside `F`;
* `FGShareBudget w F`: `F` weighs less than `2⌈2W/3⌉ − W`, the least weight two quorums share,
  so any two quorums share a signer outside `F`.

Stock FG is the unit weight `w = fun _ => 1`, where the budgets are the counts
`|F| < q` and `|F| < 2q − n` (`fgMeetBudget_unit`, `fgShareBudget_unit`). The regimes supply the
budgets: Healthy at most a third of the weight (`healthy_fgShareBudget`), Sleepy less than half
(`sleepy_fgMeetBudget`), Outage less than a quorum (`outage_fgMeetBudget`). A read turns a unit
budget into the count of keys not honest at the read time (`FGMeetBudget.honestKeys`,
`FGShareBudget.honestKeys`), the form the stock FG store lemmas take. -/

public section

namespace Consensus.EpbsGoldilocks

section Budget

variable {α : Type} [Fintype α] {w : α → Nat} {F F' : Finset α}

/-- The faulty set `F` weighs less than an FG quorum `⌈2W/3⌉`. -/
def FGMeetBudget (w : α → Nat) (F : Finset α) : Prop :=
  ∑ v ∈ F, w v < (2 * ∑ v, w v + 2) / 3

/-- The faulty set `F` weighs less than `2⌈2W/3⌉ − W`, the least weight two quorums share. -/
def FGShareBudget (w : α → Nat) (F : Finset α) : Prop :=
  ∑ v ∈ F, w v < 2 * ((2 * ∑ v, w v + 2) / 3) - ∑ v, w v

theorem fgMeetBudget_iff : FGMeetBudget w F ↔ ∑ v ∈ F, w v < (2 * ∑ v, w v + 2) / 3 := Iff.rfl

theorem fgShareBudget_iff :
    FGShareBudget w F ↔ ∑ v ∈ F, w v < 2 * ((2 * ∑ v, w v + 2) / 3) - ∑ v, w v := Iff.rfl

omit [Fintype α] in
private theorem sum_one (S : Finset α) : ∑ _v ∈ S, (1 : Nat) = S.card := by simp

/-- At unit weight the meet budget is the stock count `|F| < q`. -/
theorem fgMeetBudget_unit (F : Finset α) :
    FGMeetBudget (fun _ => 1) F ↔ F.card < (2 * Fintype.card α + 2) / 3 := by
  rw [fgMeetBudget_iff, sum_one, sum_one, Finset.card_univ]

/-- At unit weight the share budget is the stock count `|F| < 2q − n`. -/
theorem fgShareBudget_unit (F : Finset α) :
    FGShareBudget (fun _ => 1) F ↔
      F.card < 2 * ((2 * Fintype.card α + 2) / 3) - Fintype.card α := by
  rw [fgShareBudget_iff, sum_one, sum_one, Finset.card_univ]

theorem FGMeetBudget.mono (h : FGMeetBudget w F) (hs : F' ⊆ F) : FGMeetBudget w F' :=
  fgMeetBudget_iff.mpr (lt_of_le_of_lt (Finset.sum_le_sum_of_subset hs) (fgMeetBudget_iff.mp h))

theorem FGShareBudget.mono (h : FGShareBudget w F) (hs : F' ⊆ F) : FGShareBudget w F' :=
  fgShareBudget_iff.mpr
    (lt_of_le_of_lt (Finset.sum_le_sum_of_subset hs) (fgShareBudget_iff.mp h))

/-- The share budget is the stronger one. -/
theorem FGShareBudget.meet (h : FGShareBudget w F) : FGMeetBudget w F := by
  have := fgShareBudget_iff.mp h
  exact fgMeetBudget_iff.mpr (by omega)

/-- Less than a third of the weight is within the share budget. -/
theorem fgShareBudget_of_third (h : 3 * ∑ v ∈ F, w v < ∑ v, w v) : FGShareBudget w F :=
  fgShareBudget_iff.mpr (by omega)

/-- Less than half of the weight is within the meet budget. -/
theorem fgMeetBudget_of_half (h : 2 * ∑ v ∈ F, w v < ∑ v, w v) : FGMeetBudget w F :=
  fgMeetBudget_iff.mpr (by omega)

/-- Under the meet budget every quorum has a signer outside `F`. -/
theorem FGMeetBudget.exists_not_mem (h : FGMeetBudget w F) {S : Finset α}
    (hS : (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ S, w v) : ∃ v ∈ S, v ∉ F := by
  classical
  by_contra! hc
  have := Finset.sum_le_sum_of_subset (f := w) (fun v hv => hc v hv)
  have := fgMeetBudget_iff.mp h
  omega

end Budget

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

/-- Under the unit meet budget at `t`, fewer than `q` keys are not honest at `t`. -/
theorem FGMeetBudget.honestKeys {t : Time}
    (h : FGMeetBudget (fun _ => 1) (r.2.point.faultyAt t)) :
    ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (2 * Fintype.card V + 2) / 3 := by
  rw [honestKeys_compl_ncard]
  exact (fgMeetBudget_unit _).mp h

/-- Under the unit share budget at `t`, fewer than `2q − n` keys are not honest at `t`. -/
theorem FGShareBudget.honestKeys {t : Time}
    (h : FGShareBudget (fun _ => 1) (r.2.point.faultyAt t)) :
    ({k | r.2.point.HonestAt (r.2.key k) t} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V := by
  rw [honestKeys_compl_ncard]
  exact (fgShareBudget_unit _).mp h

omit [DecidableEq V] in
/-- Fewer than a third of the validators faulty at `t` is within the unit share budget. -/
theorem fgShareBudget_of_faultCount {p : EnvPoint V} {t : Time}
    (h : (p.faultCount t : ℚ) < 1 / 3 * Fintype.card V) :
    FGShareBudget (fun _ => 1) (p.faultyAt t) := by
  refine fgShareBudget_of_third ?_
  have h3 : 3 * p.faultCount t < Fintype.card V := by
    exact_mod_cast (show (3 : ℚ) * p.faultCount t < Fintype.card V by linarith only [h])
  rw [sum_one, sum_one, Finset.card_univ]
  exact h3

/-- **Healthy:** the faulty validators at the horizon are within the unit share budget. -/
theorem healthy_fgShareBudget {g : Time}
    (h : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    FGShareBudget (fun _ => 1) (r.2.point.faultyAt r.2.horizon) :=
  fgShareBudget_of_faultCount h.2.1.1

/-- **Sleepy:** the faulty validators at the horizon are within the unit meet budget. -/
theorem sleepy_fgMeetBudget (h : SleepyRun r) (h0 : 0 ≤ r.2.horizon) :
    FGMeetBudget (fun _ => 1) (r.2.point.faultyAt r.2.horizon) := by
  refine fgMeetBudget_of_half ?_
  rw [sum_one, sum_one, Finset.card_univ]
  exact FGBudget.sleepy_faultCount_half h h0

/-- **Outage:** the faulty validators at any time up to the horizon are within the unit meet
budget. -/
theorem outage_fgMeetBudget {T b₀ b₁ : Time} (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) :
    FGMeetBudget (fun _ => 1) (r.2.point.faultyAt t) :=
  (fgMeetBudget_unit _).mpr (FGBudget.outage_faultCount_lt h ht horizon)

end Consensus.EpbsGoldilocks

end
