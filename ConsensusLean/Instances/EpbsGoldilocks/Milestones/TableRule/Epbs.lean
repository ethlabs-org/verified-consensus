module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect
public import ConsensusLean.Instances.Goldilocks.TableRule.View

@[expose] public section

/-! # ePBS Goldilocks is correct while its validator set changes by any policy (statement)

**Not certified.** `EpbsWith M r` is the text of the certified `EpbsDynamicCorrect`, with a
mechanism `M` in the place of dynasties and `r` handoffs in the place of three. At `dynasty` and `3`
the two are the same by definition (`epbsDynamicCorrect`, `Proofs/Dynasty/Main`). -/

namespace Consensus.EpbsGoldilocks
open Goldilocks.TableRule

/-- The parameters `ep`, counting finality with `M`. -/
def withPolicy (M : Mechanism) (ep : EpbsParams) : EpbsParams := { ep with quorum := M.quorum }

/-- **ePBS Goldilocks is correct while its validator set changes by `M`**, and every finalized
request takes effect within `r` handoffs, each of four final latencies and four delays, and the
catch-up. -/
def EpbsWith (M : Mechanism) (r : Nat) : Prop :=
  (∀ c, (epbsSchema.output c).isSome) ∧
  ∀ ep : EpbsParams,
    let L := epbsLeaders (withPolicy M ep)
    let K := epbsAdvert (withPolicy M ep)
    let N := epbsHost (withPolicy M ep)
    let W := views M N
    let D := fun i => r * (4 * (K.params.latency .final i + 1))
    (∀ pub hn, (N pub hn).CountsWith M) ∧ K.params.OptimalFaultTolerance ∧
      Dynamic.AlwaysCorrect W (epbsTxs (withPolicy M ep)) (1 / 3) ∧
      EpbsSleepyCorrect (withPolicy M ep) (Dynamic.regimes L K W) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes L K W) V) ∧
      (3 * ep.fgSlots ≤ ep.timeout →
        EpbsHealthyCorrect (withPolicy M ep) (Dynamic.regimes L K W) ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
          (rho : Model.Run (epbsFamily (withPolicy M ep)) E), rho.StructuralValid →
          EpbsRequestsRun W D rho ∨ rho.Forgery ∨ rho.HashCollision) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
          Dynamic.ChangesOccur L K W D V)

end Consensus.EpbsGoldilocks
end
