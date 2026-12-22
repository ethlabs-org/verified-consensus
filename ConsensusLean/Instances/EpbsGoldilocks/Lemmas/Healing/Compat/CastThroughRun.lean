module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.MajorityThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Run wrappers for the refined and optimistic origins of the cast walk-through

Proposition (2) of the start-prefix pair, at run level, for two origins of the proposer's anchor:

- `cast_through_refined_run`: a FULL or EMPTY lock target, with the status carry discharged by
  Refined's `statusCarry_all_of_drained_admissible` (a high lock family in a drained admissible
  run).
- `cast_through_quorum_run`: the target of an honest optimistic read of the previous slot. Its
  three-quarter quorum (`optimistic_quorum`) is relayed into the cast views
  (`optSupporters_in_cast_views`); the views' participants are seats, and an equivocating
  participant is not honest at the horizon (`views_honest_unique`), so under the committee bound
  `walk_through_of_quorum` applies. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The honest ballot carry of a slow source lock in a drained run.** SC's `ballotAbove_of_slow`
gives the beacon carry and, for a FULL or EMPTY target not high at the reset height,
`slowStatus_of_not_high` the status; a high refined target takes the status carry of a high family
(`hHigh`, Refined's `statusCarry_all` conclusion for `L`). -/
theorem honestCarry_of_slow_drained [ep.Stock] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) {s : Nat} (hLs : L.slot < s)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z)
    (hHigh : L.target.status ≠ .pending → HighAt r (resetHeight r g) L.target.root →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        RunExtends r L.target b.target) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target :=
  honestCarry_of_slow hv hnc hLs (ballotAbove_of_slow hv hnc hD hσ hL hnz hf)
    (fun hst => by
      by_cases hH : HighAt r (resetHeight r g) L.target.root
      · exact hHigh hst hH
      · exact slowStatus_of_not_high hv hnc hD hσ hL hnz hf hH) hjz

end Consensus.EpbsGoldilocks

end
