module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.TableRule.View

@[expose] public section

/-! # ePBS Goldilocks is correct while its validator set changes (statement) -/

namespace Consensus.EpbsGoldilocks
open Goldilocks.TableRule Goldilocks.DynastyRule

/-- The parameters `ep`, counting finality with dynasties. -/
def withDynasties (ep : EpbsParams) : EpbsParams := { ep with quorum := dynasty.quorum }

/-- **ePBS Goldilocks with dynasties is correct while its validator set changes.** For every
parameter set, at the leaders and numbers of static ePBS. The node counts with the sets that it
shows. As for a fixed set, the regimes occur whatever the timeout. Only the healthy guarantees, and
the runs that show changes (`ChangesOccur`), need it to be at least three times the number of FG
slots.

Only requests in beacon blocks change the set. A request that is only in a payload can appear in a
final read without changing it. -/
def EpbsDynamicCorrect : Prop :=
  (∀ c, (epbsSchema.output c).isSome) ∧
  ∀ ep : EpbsParams,
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    let N := epbsHost (withDynasties ep)
    let W := views dynasty N
    let D := fun i => 3 * (4 * (K.params.latency .final i + 1))
    (∀ pub hn, (N pub hn).CountsWith dynasty) ∧ K.params.OptimalFaultTolerance ∧
      Dynamic.AlwaysCorrect W (epbsTxs (withDynasties ep)) (1 / 3) ∧ Dynamic.SleepyCorrect L K W ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes L K W) V) ∧
      (3 * ep.fgSlots ≤ ep.timeout → Dynamic.HealthyCorrect L K W D ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
          Dynamic.ChangesOccur L K W D V)

end Consensus.EpbsGoldilocks
end
