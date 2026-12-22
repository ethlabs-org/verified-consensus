module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Height
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts

public section

/-! # The premises of the regime proofs, for any quorum rule

The trusted regimes bound the number of faulty validators, which says something about certificates
only at the stock rule. The proofs take these premises instead:

* `HealthyFor`: `System.Healthy` with `QuorumFacts` in place of the bound;
* `RunHealthy`, `RunSleepy`: a clean run with the premises of its regime;
* `DrainedFrom`: the trusted `DrainedAt` at a height `rh` with the facts of `ResetBound`, in place
  of `resetHeight`.

`FewFaulty` is the bound itself. `RunHealthy` and `DrainedFrom` still carry it in the field `few`,
for the proofs that count. The quorum lanes replace each use by a fact about the rule; then the
field goes. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The premise of the healthy proofs**, healthy from `g`: `System.Healthy` with the facts about
the quorum rule in place of the bound on the number of faulty validators. -/
structure HealthyFor (r : (epbsSystem ep V).Run) (g : Time) : Prop where
  sync : ((epbsSystem ep V).log r).PSync ((epbsSystem ep V).pt r) g
  quorum : ∀ hn, QuorumFacts (runTrace r.2 hn) (honestAt r.2) r.2.horizon
  awake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t → r.1.awake v t = true
  slow : ((epbsSystem ep V).log r).SlowWithin ((epbsSystem ep V).pt r)
    (((epbsContract ep).params.slowDelay : Time) * r.1.ΔAC) g
  committee : ((epbsSystem ep V).pt r).CommitteeHealthyOn
    ((epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).toExternal.ext r)) (epbsContract ep).params.βK (max g 0) r.2.horizon

/-- Fewer than a third of the validators are faulty by the horizon. -/
abbrev FewFaulty (r : (epbsSystem ep V).Run) : Prop :=
  (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V

/-- A clean run that is healthy from `g`. -/
structure RunHealthy (r : (epbsSystem ep V).Run) (g : Time) : Prop where
  clean : CleanRun r
  healthy : HealthyFor r g
  few : FewFaulty r

/-- **The faulty validators alone never pass a certificate** that an honest node accepts in the run.
`hn` says that there is a validator; without one there is no trace. -/
def FaultyShort (r : (epbsSystem ep V).Run) : Prop :=
  ∀ hn, FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon

theorem faultyShort_iff {r : (epbsSystem ep V).Run} : FaultyShort r ↔
    ∀ hn, FaultyFail (runTrace r.2 hn) (honestAt r.2) r.2.horizon := Iff.rfl

/-- A clean sleepy run on which the faulty validators alone never pass a certificate. -/
structure RunSleepy (r : (epbsSystem ep V).Run) : Prop where
  clean : CleanRun r
  fail : FaultyShort r
  sleepy : (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r

/-- **`DrainedAt` for the proofs**: the reset height is a parameter `rh` with the facts of
`ResetBound`, and the healthy premise counts no validators. -/
structure DrainedFrom (r : (epbsSystem ep V).Run) (g : Time) (rh : Nat) (a : Time) (u : Nat)
    (z : Time) : Prop where
  slots : ep.fgSlots ≤ ep.timeout
  margin : g ≤ 4 * r.1.ΔAC * u - r.1.ΔAC
  healthy : HealthyFor r g
  reset : ResetPremisesAt r g rh a z
  drain : drainTime ep r a ≤ u
  le_horizon : z ≤ r.2.horizon
  bound : ResetBound r g rh r.2.horizon
  few : FewFaulty r

theorem DrainedFrom.run {r : (epbsSystem ep V).Run} {g : Time} {rh : Nat} {a : Time} {u : Nat}
    {z : Time} (h : DrainedFrom r g rh a u z) (hc : CleanRun r) : RunHealthy r g :=
  ⟨hc, h.healthy, h.few⟩

end Consensus.EpbsGoldilocks
end
