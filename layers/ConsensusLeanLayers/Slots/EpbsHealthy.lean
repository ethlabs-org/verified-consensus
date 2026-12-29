module
public import ConsensusLeanLayers.Combined.TodayEpbsOutput
public import ConsensusLeanLayers.Slots.EpbsShownObligations

@[expose] public section

/-! # The healthy guarantees of today's ePBS output: the statements

`HealthyRun` is what the certified statement claims of a healthy run. It has two parts. Here they
are for the output `confirmed`, which serves the available and the stable capability, in the words
and with the numbers of the certified statement.

`Clean` leaves out runs in which a forged signature or a hash collision occurs, as the certified
statement does.

The timeout is at least three times the number of FG slots, as in the certified statement. Safety
asks nothing of payloads: it holds even if every payload is withheld. Transactions get in where good
slots recur (`GoodSlotsOn`).

**`AsksRead` is the link that they rest on**, besides `ShownRead`: what the engine says after each
event fits the paper level at moments (`TodayEpbsQuick.Asks`). It is proved in `EpbsAsksRead`, and
the two statements in `EpbsHealthyProof`. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain TodayEpbs
open Optimistic (Moments)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-! ## The link -/

/-- **After each event today's nodes are as the level says**, whatever the network does. There are
moments, one for each number of events, and heads, that fit the level. They ask the same readers in
the same slots as the engine's display, and show them the same.

The last clause is about readers only. When two nodes act at the same time, their events come one
after the other. In between, the second still shows what it showed before, and nobody asks it. -/
def AsksRead : Prop := ∀ [Ordered r] (c W η : Time), Clean r → 4 * r.1.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) → 3 * (honest r)ᶜ.ncard < 2 * Nat.card V →
    ∃ (M : Moments V (Spot r) Nat) (head : V → Nat → Spot r),
      TodayEpbsQuick.Asks ep.k ep.c (committee r c W η) slot Slots.Name.root (heardRun r c W η)
        (mail r) (record r) justified (knows r) (quick r) M head ∧
      let d := M.display (quick r) (heardRun r c W η) (parts r c W η) head
      (∀ v i, d.reads v i ↔ (display r).reads v i) ∧ (∀ i, d.slot i = (display r).slot i) ∧
        (∀ i, d.next i = (display r).next i) ∧
          ∀ v i, (display r).reads v i → ∀ C, d.Shows v i C ↔ (display r).Shows v i C

/-! ## The certified guarantees -/

/-- **Users who are ready read a safe ledger from the heal point on**, as in
`HealthyRun.healedSafe`: any two reads are compatible, and what one node shows only grows. This is
about reads after every event. -/
def EngineHealedSafe : Prop := ∀ (cap : Capability) (X : (epbsAdvert ep).Idx) (gst : Time),
  cap ≠ .final → Clean r → (ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) →
    Healthy (epbsAdvert ep) r.2 gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst)
        (healFrom (epbsAdvert ep) r.2 cap X gst) →
        (reads r.2).ReadySafe (delays r.2 (epbsAdvert ep).params.catchUp) .confirmed
          (healFrom (epbsAdvert ep) r.2 cap X gst)

/-- **Transactions reach every ready reader** from the heal point on, as in
`HealthyRun.healthyLive`, if every `N` slots have a good one until the end of the run. The latency
is the certified `4 N + 12` delays. The delay in which a transaction spreads comes on top. Leaders
need to come only until the heal point. -/
def EngineHealthyLive : Prop := ∀ (cap : Capability) (X : (epbsAdvert ep).Idx) (N : ℕ+)
  (gst : Time), cap ≠ .final → Clean r → (ep.fgSlots ≤ ep.timeout ∧ 6 ≤ ep.timeout) →
    Healthy (epbsAdvert ep) r.2 gst →
      LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 cap X (readyFrom (epbsAdvert ep) r.2 gst)
        (healFrom (epbsAdvert ep) r.2 cap X gst) →
        GoodSlotsOn r.2 N (readyFrom (epbsAdvert ep) r.2 gst) r.2.horizon →
          (reads r.2).TxLive (delays r.2 (epbsAdvert ep).params.catchUp) .confirmed
            (healFrom (epbsAdvert ep) r.2 cap X gst)
            (delays r.2 ((epbsTxAdvert ep N).params.latency cap X))

end Consensus.Layers.Slots.EpbsRun
end
