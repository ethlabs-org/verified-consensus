module
public import ConsensusLeanLayers.Slots.Changing
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyCorrect

@[expose] public section

/-! # ePBS Goldilocks while its validator set changes: the statement

`EpbsChanging` has the sleepy and the healthy part of the certified `EpbsDynamicCorrect` word for
word. It leaves out what stays with the library, as `GoldilocksChanging` does: what holds on every
run (`AlwaysCorrect`), that each capability has an output, that the node counts with the sets that
it shows, the optimal fault tolerance, and the runs that show that the situations and changes
occur. -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks.TableRule Goldilocks.DynastyRule EpbsGoldilocks

/-- **ePBS Goldilocks keeps its guarantees while its validator set changes**, as
`GoldilocksChanging` says for Goldilocks. The healthy guarantees need a timeout of at least three
times the number of FG slots. Payloads carry the requests, so transactions and requests get in where
good slots recur (`EpbsRequestsRun`). -/
def EpbsChanging : Prop := ∀ ep : EpbsParams,
  let K := epbsAdvert (withDynasties ep)
  let W := views dynasty (epbsHost (withDynasties ep))
  EpbsSleepyCorrect (withDynasties ep) (Dynamic.regimes K W) ∧
    (3 * ep.fgSlots ≤ ep.timeout →
      EpbsHealthyCorrect (withDynasties ep) (Dynamic.regimes K W) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
          (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.StructuralValid →
          EpbsRequestsRun W (lag 3 K) rho ∨ rho.Forgery ∨ rho.HashCollision)

end Consensus.Layers.Slots.Changing
end
