module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # Submitted transactions get in through payloads (statement, untrusted)

`EpbsPayloadLive`: if slots whose proposer builds its own payload recur, every transaction submitted
to an honest, awake validator reaches the ledgers inside a payload. It is proved
(`Proofs/PayloadInclusion/Main`, `epbs_payload_live`) and not certified: no certified statement
reaches this module.

**Why the conclusion names a payload.** `EpbsCorrect` already puts the transaction in the ledger,
and sooner: in this model a beacon block carries transactions in its own `input`. A second liveness
claim about the ledger alone would follow from it and say nothing about payloads. So the conclusion
here is that a payload on the reader's chain lists the transaction (`PayloadLists`). That would
remain if beacon blocks carried no transactions.

**The premise** (`PayloadSlotsOn`) has the form of the leader patterns of `epbsAdvert`: every window
of `X` slots has a good slot. A good slot (`PayloadSlot`) has a ready proposer that is honest one
delay later, a block with the proposer's own bid, and a payload committee with a ready honest
majority. The premise says what has to recur, and not which rule for proposers or bids makes it
recur. With the default parameters every validator bids and an honest proposer takes another
builder's bid when it holds one, so good slots are then the exception.

**The latency**, in delays, counted from one delay after the submission or the start of the claim:

| ledger | today (`epbsAdvert`) | through a payload |
| --- | --- | --- |
| confirmed | `4 X + 6` | `4 X + 10` |
| finalized | `4 (Y + 3 fgSlots) + 1` | `4 (X + Y + 3 fgSlots) + 1` |

`X` is the gap between good slots (between ready proposers in the column for today), `Y` the gap of
the four-proposer pattern of finality. A confirmed payload takes one slot more than its block. The
finalized ledger takes the wait for a good slot, `X` slots, and nothing more.

**To certify it** these changes to trusted text are needed; none is made here.

* `EpbsPayloadLive` joins `Challenge.lean`, or `EpbsCorrect` gets it as one more part.
* Its definitions have to be trusted then. They rest on a layer that no trusted file uses today:
  `epbsSystem` with `cDur` and `trace` (`ConsensusLean/Milestones/{System,SysOf}`), and
  `SignedProposal`, `localAt` and `Reads.atCut` under `Proposed` and `OnChain`. The better way is to
  rewrite the statement with the words of `Spec/Correct` and the run (`delays`, `reads`,
  `stateBefore`, `releasesAt`). The other way is to trust that whole layer.
* The definition of correctness (`Spec/Correct`) can stay as it is. Its leader patterns
  (`Advert.progress`, `LedOn`) read only who is selected, awake and honest. A good slot also depends
  on the bid in the block, so the premise cannot be one of them unless `LedOn` may read blocks.
* `EpbsRegimesOccur` needs runs in which good slots recur; without them the premise could be empty.
  The test library has one small healthy run (`healthy_payload_live`).
* The texts that say that liveness promises nothing about payloads change: the comment of
  `EpbsCorrect`, the README, and the section of `TRUST.md` on the certified statements. -/

namespace Consensus.EpbsGoldilocks

open Model Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- **More than half of the payload committee of slot `s` is ready two delays into the slot, when it
votes, and honest three delays later.** Both times are clamped to the horizon, like those of
`HonestReadyIn`. The regimes bound the faults of the voting committees and of all validators. A
payload committee is another sample, so this is an assumption of its own. -/
def PayloadCommittee (r : (epbsSystem ep V).Run) (s : Nat) : Prop :=
  let t : Time := 4 * r.1.ΔAC * s
  let p := r.2.point
  (r.2.sel (.ptc s)).card < 2 * ((r.2.sel (.ptc s)).filter fun k =>
    p.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k)
        (p.lookAhead (2 * r.1.ΔAC) t) ∧
      p.HonestAt (r.2.key k) (p.lookAhead (5 * r.1.ΔAC) t)).card

/-- **The ledger `o` of `v` at `t` lists `x`, and lists it in a payload**: a block on the chain of
that ledger is FULL, and its payload has `x`. The model takes a payload as its own digest. -/
def PayloadLists (r : (epbsSystem ep V).Run) (o : Output) (v : V) (t : Time) (x : Tx) : Prop :=
  x ∈ ((epbsSystem ep V).trace r).readAt o v t ∧
    ∃ B, B.slot ≠ 0 ∧ OnChain ep r o v t B .full ∧ x ∈ decodeTxs B.acPayload.bid.digest

variable {E : Env V} (rho : Model.Run (epbsFamily ep) E)

/-- **A good slot for a payload**: its proposer is ready at the slot start and honest one delay
later, as in the leader patterns; its block carries the proposer's own bid; and its payload
committee has a ready honest majority. -/
def PayloadSlot (s : Nat) : Prop :=
  HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) s
      (delays rho (epbsAdvert ep).params.catchUp) (4 * E.ΔAC * s) (delays rho 1) ∧
    (∀ i B, Proposed ep ⟨E, rho⟩ i B → B.slot = s → B.acPayload.bid.builder = B.proposer) ∧
    PayloadCommittee (ep := ep) ⟨E, rho⟩ s

/-- **Good slots recur on `[a, b]`**: every window of `X` slots from `max a 0` on that ends by `b`
and by the horizon has one, as in `PatternRecurrence`. -/
def PayloadSlotsOn (X : ℕ+) (a b : Time) : Prop :=
  ∀ t, max a 0 ≤ t → t + delays rho (4 * X) ≤ b → t + delays rho (4 * X) ≤ rho.horizon →
    ∃ s : Nat, t < 4 * E.ΔAC * s ∧ 4 * E.ΔAC * s ≤ t + delays rho (4 * X) ∧ PayloadSlot rho s

/-- **Liveness through payloads** of the ledger `o` from `start` on, with delay `D`: `Trace.TxLive`
with `PayloadLists` in place of membership in the ledger. -/
def PayloadTxLive (o : Output) (start D : Time) : Prop :=
  ∀ x t t', rho.point.SubmittedToSome x t → max t start + E.ΔAC + D ≤ t' → t' ≤ rho.horizon →
    ∀ v, rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) v t' →
      PayloadLists (ep := ep) ⟨E, rho⟩ o v t' x

/-- **Liveness through payloads on one run**, at the regimes of `EpbsCorrect`. -/
structure PayloadLiveRun : Prop where
  /-- In a sleepy run, the confirmed ledger. -/
  sleepyConfirmed : ∀ X, Sleepy (epbsLeaders ep) (epbsAdvert ep) rho →
    PayloadSlotsOn rho X 0 rho.horizon → PayloadTxLive rho .confirmed 0 (delays rho (4 * X + 10))
  /-- In a healthy run, the confirmed ledger from the heal point on. -/
  healthyConfirmed : 3 * ep.fgSlots ≤ ep.timeout → ∀ X gst,
    Healthy (epbsLeaders ep) (epbsAdvert ep) rho gst →
    PayloadSlotsOn rho X (readyFrom (epbsAdvert ep) rho gst) rho.horizon →
    PayloadTxLive rho .confirmed (healFrom (epbsAdvert ep) rho .available X gst)
      (delays rho (4 * X + 10))
  /-- In a healthy run, the finalized ledger from the heal point on, if the leader pattern of
  finality recurs too, at its own gap `Y`. -/
  healthyFinalized : 3 * ep.fgSlots ≤ ep.timeout → ∀ (X Y : ℕ+) gst,
    Healthy (epbsLeaders ep) (epbsAdvert ep) rho gst →
    PayloadSlotsOn rho X (readyFrom (epbsAdvert ep) rho gst) rho.horizon →
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final Y (readyFrom (epbsAdvert ep) rho gst)
      rho.horizon →
    PayloadTxLive rho .finalized (healFrom (epbsAdvert ep) rho .final Y gst)
      (delays rho (4 * (X + Y + 3 * ep.fgSlots) + 1))

/-- **ePBS Goldilocks is live through payloads**, for every parameter set that counts FG quorums
with the stock rule, or cryptography failed. -/
def EpbsPayloadLive : Prop :=
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
      rho.StructuralValid → PayloadLiveRun rho ∨ rho.Forgery ∨ rho.HashCollision

end Consensus.EpbsGoldilocks

end
