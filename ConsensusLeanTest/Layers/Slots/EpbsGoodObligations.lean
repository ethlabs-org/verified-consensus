module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
public import ConsensusLeanTest.Layers.Slots.Map

@[expose] public section

/-! # Which situations give good slots in today's ePBS: the statements

`EngineRuns` says that a run of today's ePBS engine is a run of the paper level. The claims of the
level ask for more: good slots, few others in every slot, and for progress a sole honest proposer.
Here is what today's certified situations give of this, `Sleepy`, `Outage` and `Healthy` of
`ConsensusLean/Spec/Correct` with the numbers of `epbsAdvert`.

| The claims ask for | Certified premise |
| --- | --- |
| a good slot | `PSync` or `OutageNet`, and the condition on the HEAD committee |
| `Passed`, votes of the payload committee go round | `PSync` or `OutageNet` only |
| few others in a slot | the condition on the HEAD committee |
| more than a third honest | the condition on all validators, at the end of the run |
| a sole honest proposer | a leader of `LedOn`: selected, ready, honest one delay later |
| no voter gets a second block (`Mail.lone`) | the same leader, and no forged signature |

`EngineSleepyGood`, `EngineOutageGood` and `EngineHealthyGood` put this together. The steps are
`Owes`, `GoodRead`, `PassedRead`, `OutageRead`, `LeaderRead` and `HeardRuns`. The step from the
network to slots is that of `Slots/Map`, which knows no protocol. Nothing here is proved yet. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-! ## The outcome of the run -/

section Outcome

variable [Ordered r] (c W η : Time)

/-- What the limits of a node are at a time. -/
noncomputable abbrev bounds (v : V) (t : Nat) : Framed.Limits (Spot r) :=
  (knows r v t).limits (record r)

/-- **The run, with only those others whose vote reaches a node.** The level asks that the others
are few in every slot, also in those after the end of the run, of which today's conditions say
nothing. No other vote changes what a node does. -/
noncomputable def heardRun : Chain.Run V (Spot r) :=
  let R := run r c W η
  { R with others := fun s => {x ∈ R.others s | ∃ X, (∃ v d, (x, X) ∈ R.seen v s d) ∨
      ∃ v, ∃ w ∈ (quick r).all v s, (x, X) ∈ w.votes.all} }

/-- The protocol of the level, for this run. -/
noncomputable abbrev parts : Chain.Parts V (Spot r) :=
  TodayEpbsQuick.protocol slot Slots.Name.root ep.k ep.c (committee r c W η) (bounds r)
    (heardRun r c W η) (mail r) (quick r)

/-- **The outcome**, about which `TodayEpbsQuick.Claims` speaks. -/
noncomputable def outcome : Chain.Outcome V (Spot r) :=
  heeding ((quick r).outcome (parts r c W η) (heardRun r c W η)) (heardRun r c W η) (mail r)

/-- `HeardRuns` for given numbers: the rules of the level hold for the run with these others. -/
def Follows : Prop :=
  TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root (heardRun r c W η) (mail r)
      (record r) justified (knows r) (honest r) (quick r) ∧
    Reports slot Slots.Name.root (bounds r) (heardRun r c W η) (mail r)
      (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (bounds r) (parts r c W η).ballot
        (heardRun r c W η) (quick r)) (members r c W η)

/-- **What a slot gives for the claims**: it is good, and the votes of its payload committee go
round. -/
def SlotFine (s : Nat) : Prop := (outcome r c W η).good s ∧ Passed (heardRun r c W η) (mail r) s

end Outcome

/-! ## The steps -/

/-- **Leaving out others whose vote reaches nobody changes nothing.** So `EngineRuns` holds for
`heardRun` too. -/
def HeardRuns : Prop := EngineRuns r → ∀ c W η : Time, Clean r → 4 * r.1.ΔAC ≤ W →
  (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) → 3 * (honest r)ᶜ.ncard < 2 * Nat.card V →
    ∃ _ : Ordered r, Follows r c W η

/-- **What the nodes owe to the map** (`Slots/Map`): what honest nodes send, that nobody speaks for
them, what a vote tells of its voter, and that a ready leader proposes. A payload that a node takes,
it passes on like a block. The 6 delays of catch-up are what a node needs to vote. -/
def Owes : Prop := ∀ c W η : Time, Clean r → 0 ≤ W → 6 * r.1.ΔAC ≤ c →
  let w := epbsToday r c W η
  w.Sends ∧ w.Unforged ∧ w.Voting ∧ w.Proposes

/-- **A good slot of the world is a good slot of the run**, also for the early confirmations, if its
votes are due before the run ends. -/
def GoodRead : Prop := ∀ [Ordered r] (c W η : Time), Clean r →
  let w := epbsToday r c W η
  ∀ s, w.time s 2 ≤ r.2.horizon →
    (w.OnTime s → (outcome r c W η).onTime s) ∧ (w.Good s → (outcome r c W η).good s)

/-- **The votes of the payload committee go round** in a slot in which the network keeps its
deadlines. It does so from 3 delays into the slot on after GST `g`, or until 1 delay into the next
slot before the outage begins at `b`. No committee has to be large for this. -/
def PassedRead : Prop := ∀ [Ordered r] (c W η : Time), Clean r →
  let w := epbsToday r c W η
  ∀ s, ((∃ g, r.2.log.PSync r.2.point g ∧ max g 0 ≤ w.time s 3) ∨
      ∃ b, r.2.log.SyncUntil r.2.point b ∧ w.time s 5 ≤ b) →
    Passed (heardRun r c W η) (mail r) s

/-- **An outage of the world is an outage of the run**, if the first good slot after it is on time
before the run ends. -/
def OutageRead : Prop := ∀ [Ordered r] (c W η : Time), Clean r →
  let w := epbsToday r c W η
  ∀ m e, w.Outage ep.k ep.k m e → w.time e 2 ≤ r.2.horizon →
    (outcome r c W η).Outage ep.k ep.k m e

/-- **A leader of the certified pattern is a sole honest proposer** of the level. It is selected for
slot `s + 1`, ready when the slot starts, and still honest one delay later, when others vote (`hold`
in `epbsAdvert`). Only one validator is selected for a slot. So the honest proposer is the only one
who can sign a block of it, and it signs one. Then no voter gets a second block, which is what
`Mail.lone` asks. -/
def LeaderRead : Prop := ∀ [Ordered r] (c W η : Time), Clean r → 6 * r.1.ΔAC ≤ c →
  let w := epbsToday r c W η
  ∀ s p, p ∈ w.leader (s + 1) → r.2.point.Ready c p (w.time (s + 1) 0) →
    w.time (s + 1) 1 ≤ r.2.horizon → r.2.point.HonestAt p (w.time (s + 1) 1) →
      Passed (heardRun r c W η) (mail r) s → ∃ Q, (outcome r c W η).onlyLeader s p Q

/-! ## The certified situations -/

/-- The certified numbers. The catch-up is 19 delays, and in an outage the longer one that covers
the look-back. Who turns faulty within 5 delays counts as faulty already. -/
noncomputable def lookBack : Time := delays r.2 (epbsAdvert ep).params.η
/-- See `lookBack`. -/
noncomputable def lookAhead : Time := delays r.2 (epbsAdvert ep).params.committeeAhead
/-- See `lookBack`. -/
noncomputable def catchUp : Time := delays r.2 (epbsAdvert ep).params.catchUp
/-- See `lookBack`. -/
noncomputable def longCatchUp : Time := max (catchUp r) (lookBack r - 1)

/-- **A sleepy run has only good slots**, and the others are few in every slot. The first part is
what `EngineRuns` asks for besides `Clean`. -/
def EngineSleepyGood : Prop :=
  Clean r → Sleepy (epbsLeaders ep) (epbsAdvert ep) r.2 →
    3 * (honest r)ᶜ.ncard < 2 * Nat.card V ∧ ∃ _ : Ordered r,
      let c := catchUp r
      let W := lookAhead r
      Today.FewOthers (committee r c W 0) (heardRun r c W 0) ∧
        ∀ s, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r c W 0 s

/-- **An outage of the network is an outage of the level.** Slot `m` is the last whose votes arrive
before it, and slot `e` the first whose votes are cast after it. All other slots that the run
reaches are good, and the others are few throughout, also during the outage. -/
def EngineOutageGood : Prop := ∀ T b₀ b₁ : Time,
  Clean r → Outage (epbsLeaders ep) (epbsAdvert ep) r.2 T b₀ b₁ →
    3 * (honest r)ᶜ.ncard < 2 * Nat.card V ∧ ∃ _ : Ordered r,
      let c := longCatchUp r
      let W := lookAhead r
      let η := lookBack r
      Today.FewOthers (committee r c W η) (heardRun r c W η) ∧
        ∃ m e, time r (4 * m + 2) ≤ b₀ ∧ b₀ < time r (4 * m + 6) ∧
          b₁ ≤ time r (4 * e + 1) ∧ time r (4 * e + 1) < b₁ + 4 * r.1.ΔAC ∧
          (time r (4 * e + 2) ≤ r.2.horizon → (outcome r c W η).Outage ep.k ep.k m e) ∧
          ∀ s, s < m ∨ e ≤ s → time r (4 * s + 2) ≤ r.2.horizon → SlotFine r c W η s

/-- **A healthy run has good slots** from the first one that starts a catch-up after GST, and few
others in each slot that starts after GST. Before that nothing is known. So the claims of
`TodayEpbsQuick`, which ask for a good start, do not follow from this: that needs a claim about
recovery, and ePBS has none at this level yet. -/
def EngineHealthyGood : Prop := ∀ g : Time,
  Clean r → Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 g →
    3 * (honest r)ᶜ.ncard < Nat.card V ∧ ∃ _ : Ordered r,
      let c := catchUp r
      let W := lookAhead r
      (∀ s, max g 0 ≤ time r (4 * s) → 2 * ((heardRun r c W 0).others s).ncard <
          (committee r c W 0 s).ncard) ∧
        ∀ s, readyFrom (epbsAdvert ep) r.2 g ≤ time r (4 * s) →
          time r (4 * s + 2) ≤ r.2.horizon → SlotFine r c W 0 s

end EpbsRun

/-! ## The situations occur -/

namespace EpbsRun

open Consensus EpbsGoldilocks Model Blocks TodayEpbs

/-- **`EngineRuns` is not about nothing.** Among any validators that are enough for the fractions
(at least five), for each setup with the stock quorum and at least two seats in the HEAD committee,
and at every message delay above 1, there is a clean run in each situation:
* sleepy, with the leaders that liveness asks for, for each output;
* healthy from any time `g` on, with these leaders, and with two users to compare after the heal
  point;
* with an outage, before which somebody read and after which somebody reads.

In all of them somebody is faulty and somebody is honest. The runs come from the certified
`EpbsRegimesOccur`. -/
def EngineOccurs : Prop := ∀ (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V],
  (∀ gp, ep.quorum gp = .stock gp.n gp.hn) → 2 ≤ ep.headSeats →
    (epbsAdvert ep).params.Room (Fintype.card V) → ∀ Δ : Time, 1 < Δ →
      let L := epbsLeaders ep
      let K := epbsAdvert ep
      (∀ cap i, ∃ r : (epbsSystem ep V).Run, r.1.ΔAC = Δ ∧ Clean r ∧ StaticFaults r.2.point ∧
        Sleepy L K r.2 ∧ LedOn L K r.2 cap i 0 r.2.horizon) ∧
      (∀ cap i g, 0 ≤ g → ∃ r : (epbsSystem ep V).Run, r.1.ΔAC = Δ ∧ Clean r ∧
        StaticFaults r.2.point ∧ Healthy L K r.2 g ∧
          LedOn L K r.2 cap i (readyFrom K r.2 g) r.2.horizon ∧
            SafeActive (delays r.2 K.params.catchUp) (healFrom K r.2 cap i g) r.2.point) ∧
      ∃ (r : (epbsSystem ep V).Run) (T b₀ b₁ : Time), r.1.ΔAC = Δ ∧ Clean r ∧
        StaticFaults r.2.point ∧ Outage L K r.2 T b₀ b₁ ∧
          OutageActive (delays r.2 K.params.catchUp) (delays r.2 K.params.recovery) T b₀ b₁
            r.2.point

end Consensus.Layers.Slots.EpbsRun
end
