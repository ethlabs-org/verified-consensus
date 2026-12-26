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

/-- `B` is a block that its proposer sent for slot `s`. -/
def SentBlock (s : Slot) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ u t o it k, rho.releases u o t ∧ o.msg = .item it ∧ o.auth = .signed k (.proposer s) ∧
    it.slot = s ∧ B = it.beacon ep.genesisRoot (rho.hash it) k

/-- `v` is honest at the event cut `i`. -/
def HonestBy (v : V) (i : Nat) : Prop :=
  i ≤ rho.events.length ∧ rho.point.HonestAt v (rho.cutTime i)

/-- `A` is a block that an honest node has accepted. -/
def Accepted (A : Beacon (Fintype.card V)) : Prop :=
  ∃ v i, HonestBy rho v i ∧ (rho.stateBefore i v).st.node.fg.blocks A.root = some A

/-- **`x` is in a payload on the chain that `B` extends**: in the payload of the parent, if `B`
builds on that payload and not only on the block, or on the chain that the parent extends. A block
names the payload that it builds on, and in this model a payload is its own digest. -/
inductive OnChainOf (x : Tx) : Beacon (Fintype.card V) → Prop
  | parent {A B} : Accepted rho A → B.parent = some A.root →
      B.acPayload.parentPayload = some A.acPayload.bid.digest →
      x ∈ decodeTxs A.acPayload.bid.digest → OnChainOf x B
  | earlier {A B} : Accepted rho A → B.parent = some A.root → OnChainOf x A → OnChainOf x B

/-- **`x` is available for slot `s`**: it was submitted to an honest, awake validator more than
three delays before the slot. A builder bids two delays before the slot, and a transaction takes up
to one delay to reach everybody. -/
def Available (x : Tx) (s : Slot) : Prop :=
  ∃ t, rho.point.SubmittedToSome x t ∧ t + 3 * E.ΔAC < 4 * E.ΔAC * s

/-- **The builder of `B` is good**: its payload has every available transaction that the chain does
not have yet. -/
def GoodBuilder (B : Beacon (Fintype.card V)) : Prop :=
  ∀ x, Available rho x B.slot → OnChainOf rho x B ∨ x ∈ decodeTxs B.acPayload.bid.digest

/-- **The payload of `B` is out in time**: an honest node holds it one delay into the slot. -/
def PayloadOut (B : Beacon (Fintype.card V)) : Prop :=
  ∃ v i P, HonestBy rho v i ∧ rho.cutTime i ≤ 4 * E.ΔAC * B.slot + E.ΔAC ∧
    (rho.stateBefore i v).st.node.ac.holds P ∧ P.Binds B id

open Classical in
/-- **More than half of the payload committee seats of slot `s` that can vote are honest and
ready.** The committee votes two delays into the slot, and the votes are read by five delays into
it. Only honest validators that sleep at the vote cannot vote. -/
def PayloadCommittee (s : Slot) : Prop :=
  let t : Time := 4 * E.ΔAC * s
  let vote := rho.point.lookAhead (2 * E.ΔAC) t
  let read := rho.point.lookAhead (5 * E.ΔAC) t
  let K := rho.sel (.ptc s)
  (K.filter fun k => rho.point.HonestAt (rho.key k) read → E.awake (rho.key k) vote = true).card <
    2 * (K.filter fun k => rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) (rho.key k)
      vote ∧ rho.point.HonestAt (rho.key k) read).card

/-- **A good slot**: an honest, ready proposer whose block has a good builder, a payload that is out
in time, and a good payload committee. -/
def GoodSlot (s : Slot) : Prop :=
  HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) s
      (delays rho (epbsAdvert ep).params.catchUp) (4 * E.ΔAC * s) (delays rho 1) ∧
    (∀ B, SentBlock rho s B → GoodBuilder rho B ∧ PayloadOut rho B) ∧ PayloadCommittee rho s

/-- **Good slots recur on `[a, b]`**: every window of `N` slots from `max a 0` on that ends by `b`
and by the horizon has one, as in `PatternRecurrence`. -/
def GoodSlotsOn (N : ℕ+) (a b : Time) : Prop :=
  ∀ t, max a 0 ≤ t → t + delays rho (4 * N) ≤ b → t + delays rho (4 * N) ≤ rho.horizon →
    ∃ s : Nat, t < 4 * E.ΔAC * s ∧ 4 * E.ΔAC * s ≤ t + delays rho (4 * N) ∧ GoodSlot rho s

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
