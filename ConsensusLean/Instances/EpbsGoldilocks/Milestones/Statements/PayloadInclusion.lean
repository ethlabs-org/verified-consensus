module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # Good builders recur (statement, untrusted)

`EpbsBuilderLive`: if every window of `N` slots has a good slot, every transaction submitted to an
honest, awake validator reaches the ledgers inside a payload. It is a proposal: no certified
statement reaches this module.

**A good builder** (`GoodBuilder`) is one whose payload has every available transaction that the
chain of its block does not have yet. Nothing is asked about who it is or how the proposer chose
it: it may be faulty, an outside builder, or the proposer itself.

**A good slot** (`GoodSlot`) is one in which all of this comes together.

* The block has a good builder.
* The payload is out in time: an honest validator holds it one delay into the slot (`PayloadOut`).
  A builder can include everything and then keep the payload back or send it too late.
* The proposer is ready at the slot start and honest one delay later, as in the leader patterns of
  `epbsAdvert`. The block of any other proposer may never be on the chain.
* More than half of the payload committee seats that can vote are honest and ready
  (`PayloadCommittee`). Otherwise faulty members can vote a payload down that everybody holds. No
  regime bounds the faulty share of this committee.

**They have to meet in one slot.** If good builders recur and good proposers recur, each in its own
windows, they can miss each other forever: one in the odd slots, the other in the even ones. -/

namespace Consensus.EpbsGoldilocks

open Model Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-- **The ledger `o` of `v` at `t` lists `x`, and lists it in a payload**: a block on the chain of
that ledger is FULL, and its payload has `x`. -/
def PayloadLists (r : (epbsSystem ep V).Run) (o : Output) (v : V) (t : Time) (x : Tx) : Prop :=
  x ∈ ((epbsSystem ep V).trace r).readAt o v t ∧
    ∃ B, B.slot ≠ 0 ∧ OnChain ep r o v t B .full ∧ x ∈ decodeTxs B.acPayload.bid.digest

/-- **Liveness through payloads** of the ledger `o` from `start` on, with delay `D`: `Trace.TxLive`
with `PayloadLists` in place of membership in the ledger. -/
def PayloadTxLive (o : Output) (start D : Time) : Prop :=
  ∀ x t t', rho.point.SubmittedToSome x t → max t start + E.ΔAC + D ≤ t' → t' ≤ rho.horizon →
    ∀ v, rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v t' →
      PayloadLists (ep := ep) ⟨E, rho⟩ o v t' x

/-- **Liveness on one run in which good slots recur**, at the regimes of `EpbsCorrect`. -/
structure BuilderLiveRun : Prop where
  /-- In a sleepy run, the confirmed ledger. -/
  sleepyConfirmed : ∀ N, Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    GoodSlotsOn rho N 0 rho.horizon → PayloadTxLive rho .confirmed 0 (delays rho (4 * N + 12))
  /-- In a healthy run, the confirmed ledger from the heal point on. -/
  healthyConfirmed : 3 * ep.fgSlots ≤ ep.timeout → ∀ N gst,
    Healthy (epbsLeaders ep) (epbsAdvert ep) rho gst →
    GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho gst) rho.horizon →
    PayloadTxLive rho .confirmed (healFrom (epbsAdvert ep) rho .available N gst)
      (delays rho (4 * N + 12))
  /-- In a healthy run, the finalized ledger from the heal point on, if the leader pattern of
  finality recurs too, at its own gap `X`. -/
  healthyFinalized : 3 * ep.fgSlots ≤ ep.timeout → ∀ (N X : ℕ+) gst,
    Healthy (epbsLeaders ep) (epbsAdvert ep) rho gst →
    GoodSlotsOn rho N (readyFrom (epbsAdvert ep) rho gst) rho.horizon →
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho gst)
      rho.horizon →
    PayloadTxLive rho .finalized (healFrom (epbsAdvert ep) rho .final X gst)
      (delays rho (4 * (N + X + 3 * ep.fgSlots) + 3))

/-- **ePBS Goldilocks is live where good slots recur**, for every parameter set that counts FG
quorums with the stock rule, or cryptography failed. -/
def EpbsBuilderLive : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
      rho.StructuralValid → BuilderLiveRun rho ∨ rho.Forgery ∨ rho.HashCollision

end Consensus.EpbsGoldilocks

end
