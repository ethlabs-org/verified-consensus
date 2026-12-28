module
public import ConsensusLean.Spec.Occurs
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

@[expose] public section

/-! # ePBS Goldilocks is correct: the certified statements

`EpbsCorrect` and `EpbsRegimesOccur` are the two ePBS statements that the comparator certifies
(`Challenge.lean`); the other ePBS claims stay proved lemmas (`docs/decisions.md` §"Trusted surface
and Challenge scope"). `EpbsCorrect` gives guarantees on each run that follows the rules
(`Spec/Correct`); `EpbsRegimesOccur` requires witness runs for each regime (`Spec/Occurs`), and one
on which good slots recur. Both use `epbsLeaders` and `epbsAdvert`. This module holds no other
closed statement, because every closed `Prop` of a milestone statements module is a comparator root.

**Transactions depend on builders.** They reach the ledger only in payloads. So the text promises
that they get in only under a premise of its own next to the regimes of `Spec/Correct`: good slots
recur (`GoodSlotsOn`). The premise is enough, not necessary. No safety guarantee needs it.

**The premise is about the builders that get chosen, not about builders that exist.** An honest
proposer takes the first bid from outside that it holds for its slot. Bids cost nothing and may come
early. So a single faulty validator can win every slot and withhold every payload, and then good
slots need not recur. -/

namespace Consensus.EpbsGoldilocks
open Blocks

/-- Slots of four delays, each led by its proposer role. The regimes watch the slot's C1 committee,
the seats that cast HEAD votes (`participationRole` of `epbsFamily`). -/
def epbsLeaders (ep : EpbsParams) : Model.Leaders (epbsFamily ep) where
  grid pub := ⟨4 * pub.ΔAC, Int.mul_pos (by decide) pub.ΔAC_pos⟩
  role _ s := Role.proposer s

/-- What ePBS Goldilocks advertises: its numbers and its leader patterns, at every outer gap of
`X ≥ 1` slots. The pattern is one proposer for the available and stable
outputs, and four proposers `fgSlots` apart for the final one. A pattern starts within every `X`
slots: every window that opens inside the stretch a claim names and still fits in it, the
pattern's span included, has a start slot from which the whole pattern is led by honest ready
proposers (`PatternRecurrence`). Each proposer is also honest one delay later, or at the horizon
if that is earlier. -/
def epbsAdvert (ep : EpbsParams) : Advert where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := { Params.standard (Idx := ℕ+) 12 (4 * ep.k + 6) (4 * ep.k - 5)
    (fun _ X => 24 * ep.k + 20 * ep.timeout + 36 * (X : Nat) + 76)
    (fun cap X => if cap = .final then 4 * ((X : Nat) + 3 * ep.fgSlots) + 1
      else 4 * (X : Nat) + 6) with
    η := 8 * ep.k + 6, recovery := 9, slowDelay := ep.fgDelay, ahead := 5,
    committeeAhead := 5 }
  progress := fun cap X => { gap := X, hold := 1, pattern := if cap = .final then
    ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩ else Pattern.single }

/-! ## Good slots -/

section GoodSlots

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
def BlockAccepted (A : Beacon (Fintype.card V)) : Prop :=
  ∃ v i, HonestBy rho v i ∧ (rho.stateBefore i v).st.node.fg.blocks A.root = some A

/-- **`x` is in a payload on the chain that `B` extends**: in the payload of the parent, if `B`
builds on that payload and not only on the block, or on the chain that the parent extends. A block
names the payload that it builds on, and in this model a payload is its own digest. -/
inductive OnChainOf (x : Tx) : Beacon (Fintype.card V) → Prop
  | parent {A B} : BlockAccepted rho A → B.parent = some A.root →
      B.acPayload.parentPayload = some A.acPayload.bid.digest →
      x ∈ decodeTxs A.acPayload.bid.digest → OnChainOf x B
  | earlier {A B} : BlockAccepted rho A → B.parent = some A.root → OnChainOf x A → OnChainOf x B

/-- **`x` is available for slot `s`**: it was submitted to an honest, awake validator more than
three delays before the slot. A builder bids two delays before the slot, and under synchrony a
transaction takes up to one delay to reach everybody who is honest and awake. -/
def Available (x : Tx) (s : Slot) : Prop :=
  ∃ t, rho.point.SubmittedToSome x t ∧ t + 3 * E.ΔAC < 4 * E.ΔAC * s

/-- **The builder of `B` is good**: its payload has every available transaction that the chain does
not have yet. The builder may be faulty, somebody else, or the proposer itself. -/
def GoodBuilder (B : Beacon (Fintype.card V)) : Prop :=
  ∀ x, Available rho x B.slot → OnChainOf rho x B ∨ x ∈ decodeTxs B.acPayload.bid.digest

/-- **The payload of `B` is out in time**: some node, honest at that moment, held it by one delay
into the slot, if the run lasts that long. An outside builder that follows the protocol publishes in
two ways. An eager one publishes at once, and only for the block that reserved its bid. Any other
waits, within its release window, for HEAD votes for `B` from three fifths of the slot's whole HEAD
committee (`releaseCount`). So its payload can be late while many sleep or votes are missing. -/
def PayloadOut (B : Beacon (Fintype.card V)) : Prop :=
  4 * E.ΔAC * B.slot + E.ΔAC ≤ rho.horizon →
    ∃ v i P, HonestBy rho v i ∧ rho.cutTime i ≤ 4 * E.ΔAC * B.slot + E.ΔAC ∧
      (rho.stateBefore i v).st.node.ac.holds P ∧ P.Binds B id

open Classical in
/-- **More than half of the payload committee seats of slot `s` that could vote are honest and
ready.** The committee votes two delays into the slot, and the votes are read by five delays into
it. Both times are cut at the end of the run. A seat could not vote if its validator is asleep at
the vote and still honest when the votes are read. All others count: also a validator that is awake
but not ready yet, and one that is faulty by the time of the read, even if it slept at the vote. -/
def PayloadCommittee (s : Slot) : Prop :=
  let t : Time := 4 * E.ΔAC * s
  let vote := rho.point.lookAhead (2 * E.ΔAC) t
  let read := rho.point.lookAhead (5 * E.ΔAC) t
  let K := rho.sel (.ptc s)
  (K.filter fun k => rho.point.HonestAt (rho.key k) read → E.awake (rho.key k) vote = true).card <
    2 * (K.filter fun k => rho.point.Ready (delays rho (epbsAdvert ep).params.catchUp) (rho.key k)
      vote ∧ rho.point.HonestAt (rho.key k) read).card

/-- **A good slot**: an honest, ready proposer whose block has a good builder, a payload that is out
in time, and a good payload committee. The definition does not ask that a block is sent: on every
valid run an honest, ready proposer sends one at every slot after 0 that starts within the run
(`exists_proposed_of_ready`). -/
def GoodSlot (s : Slot) : Prop :=
  HonestReadyIn rho.point rho.key (fun s => rho.sel (.proposer s)) s
      (delays rho (epbsAdvert ep).params.catchUp) (4 * E.ΔAC * s) (delays rho 1) ∧
    (∀ B, SentBlock rho s B → GoodBuilder rho B ∧ PayloadOut rho B) ∧ PayloadCommittee rho s

/-- **Good slots recur on `[a, b]`**: every window of `N` slots from `max a 0` on that ends by `b`
and by the horizon has one, as in `PatternRecurrence`. -/
def GoodSlotsOn (N : ℕ+) (a b : Time) : Prop :=
  ∀ t, max a 0 ≤ t → t + delays rho (4 * N) ≤ b → t + delays rho (4 * N) ≤ rho.horizon →
    ∃ s : Nat, t < 4 * E.ΔAC * s ∧ 4 * E.ΔAC * s ≤ t + delays rho (4 * N) ∧ GoodSlot rho s

end GoodSlots

/-- The numbers for transactions if every `N` slots have a good slot: those of `epbsAdvert`, with
the wait for a good slot in the latency. They count from one delay after the submission or the heal
point, whichever is later. A transaction is then in the available ledger after `4 N + 12` delays,
and in the final one after `4 (N + X + 3 fgSlots) + 3`. -/
def epbsTxAdvert (ep : EpbsParams) (N : ℕ+) : Advert where
  Idx := ℕ+
  idx_nonempty := inferInstance
  params := { (epbsAdvert ep).params with
    latency := fun cap (X : ℕ+) => if cap = .final then 4 * ((N : Nat) + X + 3 * ep.fgSlots) + 3
      else 4 * (N : Nat) + 12 }
  progress := (epbsAdvert ep).progress

/-- **ePBS is correct when sleepy**, at the sleepy and outage regimes of `R`: ready readers agree
and never roll back, whatever the builders do; and the guarantees of `SleepyRun` hold if good slots
recur, for which only its liveness clause needs them. Or cryptography failed. -/
def EpbsSleepyCorrect (ep : EpbsParams) (R : Regimes (epbsFamily ep)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
    rho.StructuralValid →
    ((∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → R.sleepy rho →
        (reads rho).ReadySafe (delays rho (epbsAdvert ep).params.catchUp) g 0) ∧
      ∀ N, SleepyRun (epbsLeaders ep) (epbsTxAdvert ep N) rho
        (R.sleepy rho ∧ GoodSlotsOn rho N 0 rho.horizon) (R.outage rho)) ∨
    rho.Forgery ∨ rho.HashCollision

/-- **ePBS is correct when healthy**, at the healthy regime of `R`, and where the leader pattern of
the output recurs (`LedOn`, also in `HealthyRun`): ready readers of the available and stable outputs
are safe from the heal point on, whatever the builders do; and the guarantees of `HealthyRun` hold
if good slots recur, for which only its liveness clause needs them. Or cryptography failed. -/
def EpbsHealthyCorrect (ep : EpbsParams) (R : Regimes (epbsFamily ep)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Model.Run (epbsFamily ep) E),
    rho.StructuralValid →
    let K := epbsAdvert ep
    ((∀ cap g, cap ≠ .final → epbsSchema.output cap = some g → ∀ X gst, R.healthy rho gst →
        LedOn (epbsLeaders ep) K rho cap X (readyFrom K rho gst) (healFrom K rho cap X gst) →
        (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap X gst)) ∧
      ∀ N, HealthyRun (epbsLeaders ep) (epbsTxAdvert ep N) rho fun gst =>
        R.healthy rho gst ∧ GoodSlotsOn rho N (readyFrom K rho gst) rho.horizon) ∨
    rho.Forgery ∨ rho.HashCollision

/-- The transactions in an ePBS object, decoded as the ledger decodes them (`Family.out`):

* a beacon block of a slot after 0 (the ledger skips slot 0), signed in the proposer role of its own
  slot, lists those of the payload that it commits to, if its proposer builds that payload itself;
* a bid, signed by its builder in the builder role, lists those of the payload that it commits to;
* all other objects list none.

A block with another builder's bid lists none. The node refuses the block unless it
carries the matching bid signed by that builder. That signed bid lists the payload transactions. The
model takes a payload as its own digest, so the digest in a bid is the payload that it commits to.
An envelope lists none, although it contains a payload: a payload reaches the ledger only if a
block's bid commits to it, and that bid is in one of the two objects above. -/
def epbsTxs (ep : EpbsParams) (pub : Model.Public) : (epbsFamily ep pub).Object → List Tx
  | .mk (.signed k (.proposer s)) (.item it) _ =>
      if s ≠ 0 ∧ it.slot = s ∧ it.header.bid.builder = k then decodeTxs it.header.bid.digest else []
  | .mk (.signed k .builder) (.data (.ac (.bid b))) _ =>
      if b.builder = k then decodeTxs b.digest else []
  | _ => []

/-- **ePBS Goldilocks is correct.** It provides all three ledgers (available and stable are one
output), and for every parameter set that counts FG quorums with the stock rule:

* it is always correct (`AlwaysRun`): among other things, conflicting final reads convict a third of
  the validators, or honest nodes saw a hash collision;
* it is correct when sleepy, with a sleepy majority: safe whatever the builders do, and live if good
  slots recur;
* it is correct when healthy, with fewer than a third of all validators and fewer than half of
  every nonempty HEAD committee faulty, if the timeout is at least three times the number of FG
  slots: where the leader pattern recurs, again safe whatever the builders do, and live if good
  slots recur too.

For the reader to judge: the catch-up is 12 delays, and the outage budget `4k − 5` is positive at
every `k ≥ 2`.

Liveness is about transactions submitted to honest, awake nodes. **It needs builders**: if every
payload is withheld, no transaction gets in, and a payload committee with a faulty majority can keep
transactions out. No regime asks that payloads are published, and none bounds the faulty members of
the payload committee. -/
def EpbsCorrect : Prop :=
  (∀ c, (epbsSchema.output c).isSome) ∧
  ∀ ep : EpbsParams, (∀ gp, ep.quorum gp = .stock gp.n gp.hn) →
    AlwaysCorrect (epbsFamily ep) (epbsTxs ep) (1 / 3) ∧
    (epbsAdvert ep).params.OptimalFaultTolerance ∧
    EpbsSleepyCorrect ep (regimes (epbsAdvert ep)) ∧
    (3 * ep.fgSlots ≤ ep.timeout →
      EpbsHealthyCorrect ep (regimes (epbsAdvert ep)))

/-- **Good slots occur** at the regimes `R`, among the validators `V`: for every transaction `x`,
gap `X` of the final pattern and message delay above 1 there is a clean run that is sleepy
throughout and healthy from time 0. Every window of three slots or more has a good one, and all
leader patterns recur. `x` is submitted, and the run reaches its deadline in the finalized ledger,
with a ready reader to whom nobody submitted it. So for each `x`, `X` and `Δ` one run meets what
every liveness clause asks of a run, at this `X` and with good slots every three slots. The healthy
guarantees also need the bound on the timeout. The delay is above 1 because the example delivers a
message at the next time step, which is late at delay 1. The statement itself does not ask for such
a delivery. -/
def GoodSlotsOccur (ep : EpbsParams) (R : Regimes (epbsFamily ep)) (V : Type) [Fintype V]
    [DecidableEq V] : Prop :=
  ∀ (x : Tx) (X : ℕ+) (Δ : Time), 1 < Δ →
    let K := epbsAdvert ep
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E), CleanAt Δ rho ∧ R.sleepy rho ∧
      R.healthy rho 0 ∧ GoodSlotsOn rho 3 0 rho.horizon ∧
      (∀ cap i, LedOn (epbsLeaders ep) K rho cap i 0 rho.horizon) ∧
      ∃ t v, rho.point.SubmittedToSome x t ∧ (∀ τ, x ∉ rho.submit v τ) ∧
        rho.point.Ready (delays rho K.params.catchUp) v rho.horizon ∧
        max t (healFrom K rho .final X 0) + E.ΔAC +
          delays rho ((epbsTxAdvert ep 3).params.latency .final X) ≤ rho.horizon

/-- **The assumptions of `EpbsCorrect` can be met**, with enough validators for the fractions
(`Params.Room`; here at least five): its regimes occur, and good slots recur on a run that is both
sleepy and healthy. This holds whatever the timeout. The healthy guarantees themselves still need
the bound on the timeout. -/
def EpbsRegimesOccur : Prop :=
  ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
    (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → (epbsAdvert ep).params.Room (Fintype.card V) →
      Occurs (epbsLeaders ep) (epbsAdvert ep) (regimes (epbsAdvert ep)) V ∧
        GoodSlotsOccur ep (regimes (epbsAdvert ep)) V

end Consensus.EpbsGoldilocks

end
