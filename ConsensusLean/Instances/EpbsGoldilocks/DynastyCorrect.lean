module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec
public import ConsensusLean.Instances.Goldilocks.TableRule.View

@[expose] public section

/-! # ePBS Goldilocks is correct while its validator set changes (statement) -/

namespace Consensus.EpbsGoldilocks
open Goldilocks.TableRule Goldilocks.DynastyRule

section Requests

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (W : ∀ pub, Dynamic.SetView (epbsFamily ep) pub) (D : ℕ+ → Nat)
  (rho : Model.Run (epbsFamily ep) E)

/-- **Requests to change the validator set, on a healthy run of ePBS**: the two clauses of
`Dynamic.RequestsRun`, for a protocol in which payloads carry the requests. A request counts from
the first block that builds on its payload. **So nobody is promised to join or leave while good
slots do not recur.** A request that is already finalized takes effect whatever the builders do. -/
structure EpbsRequestsRun : Prop where
  /-- If good slots recur, every request submitted to an honest awake node is finalized by every
  ready node by the deadline of the final output. -/
  finalized : ∀ N X gst, (Dynamic.regimes (epbsAdvert ep) W).healthy rho gst →
    GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho gst) rho.horizon →
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho gst)
      rho.horizon →
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom (epbsAdvert ep) rho .final X gst) + E.ΔAC +
        delays rho ((epbsTxAdvert ep N).params.latency .final X) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v t' →
        x ∈ (W (Model.pubOf E)).requests (Dynamic.stateAt rho v ((reads rho).endCut t'))
  /-- Every finalized request takes effect: `D X` delays and a catch-up after an honest node has
  finalized some requests, or after the heal point, every set that decides a next step of a ready
  node applies them all, in order and before any other. There is a next step, and it has a set. -/
  effective : ∀ X gst, (Dynamic.regimes (epbsAdvert ep) W).healthy rho gst →
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho gst)
      rho.horizon →
    ∀ u k v j, Dynamic.HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v (rho.cutTime j) →
      max (rho.cutTime k) (healFrom (epbsAdvert ep) rho .final X gst) + delays rho (D X) +
        delays rho (epbsAdvert ep).params.catchUp ≤ rho.cutTime j →
      Dynamic.NextSets (W (Model.pubOf E)) (Dynamic.stateAt rho v j) fun H =>
        (W (Model.pubOf E)).requests (Dynamic.stateAt rho u k) <+: H

end Requests

/-- The parameters `ep`, counting finality with dynasties. -/
def withDynasties (ep : EpbsParams) : EpbsParams := { ep with quorum := dynasty.quorum }

/-- **ePBS Goldilocks with dynasties is correct while its validator set changes.** For every
parameter set, at the leaders and numbers of static ePBS. The node counts with the sets that it
shows. As for a fixed set, the regimes and good slots occur whatever the timeout. Only the healthy
guarantees, and the runs that show changes (`ChangesOccur`), need it to be at least three times the
number of FG slots.

The guarantees are those of static ePBS at the regimes of a changing set. So transactions, and
requests to join or leave (`EpbsRequestsRun`), are promised to get in if good slots recur. Safety
needs none. **Its bound on the faulty is about the sets that the chain really uses**, and builders
decide which requests get into them. As requests are not authenticated, a faulty builder can also
forge one. -/
def EpbsDynamicCorrect : Prop :=
  (∀ c, (epbsSchema.output c).isSome) ∧
  ∀ ep : EpbsParams,
    let L := epbsLeaders (withDynasties ep)
    let K := epbsAdvert (withDynasties ep)
    let N := epbsHost (withDynasties ep)
    let W := views dynasty N
    let D := fun i => 4 * K.params.latency .final i
    (∀ pub hn, (N pub hn).CountsWith dynasty) ∧ K.params.OptimalFaultTolerance ∧
      Dynamic.AlwaysCorrect W (epbsTxs (withDynasties ep)) (1 / 3) ∧
      EpbsSleepyCorrect (withDynasties ep) (Dynamic.regimes K W) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
        Occurs L K (Dynamic.regimes K W) V ∧
          GoodSlotsOccur (withDynasties ep) (Dynamic.regimes K W) V) ∧
      (3 * ep.fgSlots ≤ ep.timeout →
        EpbsHealthyCorrect (withDynasties ep) (Dynamic.regimes K W) ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
          (rho : Model.Run (epbsFamily (withDynasties ep)) E), rho.StructuralValid →
          EpbsRequestsRun W D rho ∨ rho.Forgery ∨ rho.HashCollision) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) →
          Dynamic.ChangesOccur L K W D V)

end Consensus.EpbsGoldilocks
end
