module
public import ConsensusLeanTest.Layers.Optimistic.Output
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations

@[expose] public section

/-! # What users of today's ePBS see: the statements

A user can ask a node after every event, and gets the ledger of `refinedTip`: the common part of the
node's record (`latestConfirmed`) and of its head (`outputHead`). The paper level says what nodes
confirm, at a count or early. This file connects the two.

* `ShownRead`: what is shown is the common part of record and head on places, as for any level
  (`Chain/Output`). So a payload can be shown, and so can the decision to go on without one.
* `RecordRead`: the record is always a place that the node confirmed at a count, or early.
* `EngineShows`: the claims about an output hold for it, with the same definitions as for today's
  Goldilocks (`Display.Guarantees`, `Quick.AtOnce`), whenever slots are good.
* `LedgerRead`: the ledger that users read follows from the place that is shown, and grows with it.
* `EngineSleepyCorrect`: so the certified guarantees of the sleepy and the outage situation hold.

**The head** is read off today's node. It differs from the head of a voter in three ways, which a
proof has to go through:

* **It starts from all locks that are live**, also from those whose last slot this is. They bind no
  vote any more once the node has voted. A voter's locks have moved with the votes that it used, and
  the live locks have moved only as far as the node stored them.
* **It uses all votes that the node has**: of the slot before until 2 delays into a slot, and of the
  slot itself after that. No vote is too late, and no vote that only a proposal lists counts. The
  payload committee settles a tie about the payload of the slot before, counted as by a voter.
* **There is no vote domain**, so it can go to a block that came too late for a vote.

Nothing here is proved yet. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-! ## What is shown -/

/-- **What node `v` shows** after the first `i` events: the tip of today's confirmed output. Its
clock is that of its own last event. -/
noncomputable def shown (v : V) (i : Nat) : Spot r :=
  let L := Reads.atCut r v i
  spot r (AC.refinedTip (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time)

/-- The head at that moment. -/
noncomputable def headThen (v : V) (i : Nat) : Spot r :=
  let L := Reads.atCut r v i
  spot r (AC.outputHead (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time)

/-- The step in which the first `i` events end, in full delays from the start of the run. A moment
past the last event counts as the end of the run: a node shows there what it shows at the end, and
`Display.Survives` asks at every moment. -/
noncomputable def step (i : Nat) : Nat :=
  (r.2.cutTime (min i r.2.events.length) / r.1.ΔAC).toNat

/-- **The output of the run**, at the moments between two events. A node is asked if it is honest,
has been awake since the start of the slot before the one whose votes give its head, and has already
acted at this time. Before it acts it shows what it showed at the end of the time before.

`has` speaks of blocks only. A count can confirm a payload that the node does not have. The record
keeps it, and the head shows it once the payload is there. -/
noncomputable def display : Display V (Spot r) where
  record v i := spot r (Reads.atCut r v i).node.ac.latestConfirmed
  head := headThen r
  root v i := ⟨⟨(Reads.atCut r v i).node.fg.F.root⟩, .open⟩
  has v i := {X | ∃ A ∈ (Reads.atCut r v i).node.fg.tree, A.root = X.block.root}
  reads v i := i ≤ r.2.events.length ∧ (Reads.atCut r v i).time = r.2.cutTime i ∧
    r.2.point.HonestAt v (r.2.cutTime i) ∧
      r.2.point.AwakeOnClosed v (time r (4 * (slotAt (step r i) - 1))) (r.2.cutTime i)
  slot i := slotAt (step r i)
  next i := step r i / 4 + 1

section Steps

variable [Ordered r]

/-! ## The steps -/

/-- **What is shown is the common part** of the record and the head, at every node that is honest,
also one that has just woken up. The root takes the place of a record that is not in the tree. -/
def ShownRead : Prop := Clean r → ∀ v i, i ≤ r.2.events.length →
  r.2.point.HonestAt v (r.2.cutTime i) →
    IsGreatest {C | (display r).Shows v i C} (shown r v i)

/-- **Every record was confirmed**, whatever the network does: it is genesis, or a place that the
node confirmed at a count that was due by then, or one that it confirmed early in a slot that had
begun. A count confirms nothing against a lock of the node. Locks whose last slot has begun stop it
too, and so do optimistic ones of this slot, in the engine as in the level. -/
def RecordRead : Prop := ∀ c W η : Time, Clean r → 4 * r.1.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) → ∀ v i, i ≤ r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime i) →
      let X := (display r).record v i
      X = ⊥ ∨ (∃ s, time r (4 * s + 6) ≤ r.2.cutTime i ∧ (outcome r c W η).confirms v s X) ∨
        ∃ s, time r (4 * s) ≤ r.2.cutTime i ∧ ∃ w ∈ (quick r).all v s, w.block = X

/-- **What users see is safe and has all that was confirmed**, from a good start. These are the
claims of `Chain/Output`, where confirmed means at a count or early:
* any two readers see places on one chain, and a reader keeps what it saw;
* what one reader sees, every reader sees from the count of the next slot on;
* a reader sees what it confirmed, and from 2 delays into the slot on what it confirmed early;
* it sees the block of a sole honest proposer from the count of its slot on;
* what was seen `k` slots before an outage is seen again after it.

All of them ask that the slots are good up to the one whose votes give the head. That others can see
an early confirmation only after the count of the next slot is so in Goldilocks too
(`Optimistic.OthersLater`). -/
def EngineShows : Prop := ∀ c W η : Time, Clean r → 4 * r.1.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) → 3 * (honest r)ᶜ.ncard < 2 * Nat.card V →
    Today.FewOthers (committee r c W η) (heardRun r c W η) →
      let o := outcome r c W η
      (display r).Guarantees ((quick r).either o) ep.k ep.k (outages := True) ∧
        ∀ v s C, o.Settled ep.k 0 s → (quick r).Shows v s C → ∀ i, s ≤ (display r).slot i →
          (display r).reads v i → o.Settled ep.k 0 ((display r).slot i) → (display r).Shows v i C

/-- **The ledger follows the place that is shown.** A place gives one ledger, at whatever node, and
a higher place gives a longer one: a block adds its input, and its payload counts only where the
place says that it came. -/
def LedgerRead : Prop := Clean r → ∃ ledger : Spot r → Ledger,
  (∀ C C', C ≤ C' → (∃ v i, i ≤ r.2.events.length ∧ C' ∈ (display r).has v i) →
    ledger C <+: ledger C') ∧
    ∀ v i, i ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime i) →
      (reads r.2).read Output.confirmed v i = ledger (shown r v i)

end Steps

/-! ## The certified guarantees -/

/-- **What we advertise**: the certified numbers and leader patterns, with a latency that is 3
delays longer, as for Goldilocks (`TodayRun.ourAdvert`). For the available and the stable capability
this is `4 X + 9`. -/
noncomputable def ourAdvert (ep : EpbsParams) : Advert :=
  { epbsAdvert ep with
    params := { (epbsAdvert ep).params with
      latency := fun cap X => (epbsAdvert ep).params.latency cap X + 3 } }

/-- **The certified guarantees of the sleepy and the outage situation**, through the levels, on
every clean run:
* ready readers agree and never roll back;
* transactions get in, with a latency of `4 X + 9` instead of `4 X + 6`;
* what a ready node read before an outage, every ready node reads from 9 delays after it on.

They are about transactions, and so they hold even if every payload is withheld. The other half of
the certified statement is not claimed here: the healthy situation needs that the engine's run is
renewed (`TodayEpbsQuick.Recovers`), and `AlwaysRun` is about the final ledger, transactions and
keys. -/
def EngineSleepyCorrect : Prop := Clean r →
  SleepyRun (epbsLeaders ep) (ourAdvert ep) r.2 (Sleepy (epbsLeaders ep) (ourAdvert ep) r.2)
    (Outage (epbsLeaders ep) (ourAdvert ep) r.2)

end Consensus.Layers.Slots.EpbsRun
end
