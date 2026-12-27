module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsQuick
public import ConsensusLeanTest.Layers.Combined.TodayRecovery

@[expose] public section

/-! # Recovery of today's ePBS with optimistic confirmation: the statement

The chain is renewed as in `Combined/TodayRecovery`, and what is claimed is that of
`Optimistic/Recovery`, on places. What is different in ePBS:

* **The renewal speaks of heights, and a height belongs to a block.** Its payload adds none: a block
  and both ways to go on after it have the same height. So the lock that renews the chain can be on
  a block, on its payload, or on going on without it. A payload that comes late, for a block from
  before slot `g`, renews nothing.
* **A new lock does not move when it is written.** It can lie where the limits of its node let no
  head go. This brings no old place back: such a lock is still on something that a count found or
  that three quarters voted for, and the node moves it at its next vote like any other.
* **Progress asks more**, as in `TodayEpbs.heeding`: the votes of the payload committee go round,
  and no voter gets a second block of the slot. The renewal does not ask this. -/

namespace Consensus.Layers.TodayEpbsQuick

open Chain Epbs Finality Framed TodayEpbs

/-- **Recovery.** Once the chain is renewed in slot `a`, all that `Today.Recovers` claims holds from
this slot on, and what is shown early is safe. It is fast one slot later. The others are few from
slot `g` on, and each slot has a committee. This is `Optimistic.Recovers`, for places. -/
def Recovers (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (g H a : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      Runs k c committee slot rank r P f justified K honest q → (∀ s, (committee s).Nonempty) →
        (∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) →
        3 * {v | f.Offends v}.ncard < Nat.card V → Today.Renewed f G r g H a (o := o) →
          Today.Recovered f G r a (o := o) ∧ q.Safe o 1 a ∧ q.Live G.size committee o 1 (a + 1)

/-- **Payloads get in again**, from the slot of the renewal on. Goldilocks has no such claim. -/
def PayloadsReturn (V B : Type) [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) :
    Prop :=
  ∀ (committee : Nat → Set V) (slot rank : B → Nat) (r : Run V (Place onPayload))
    (P : Mail V B) (f : Record V (Place onPayload))
    (justified : Place onPayload → Option (Nat × Place onPayload))
    (K : V → Nat → Known (Place onPayload)) (honest : Set V) (q : Quick V (Place onPayload))
    (g H a : Nat),
      let G := protocol slot rank k c committee (fun v t => (K v t).limits f) r P q
      let o := heeding (q.outcome G r) r P
      Runs k c committee slot rank r P f justified K honest q → (∀ s, (committee s).Nonempty) →
        (∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) →
        3 * {v | f.Offends v}.ncard < Nat.card V → Today.Renewed f G r g H a (o := o) →
          PayloadIn G r P (o := o) (g := a)

end Consensus.Layers.TodayEpbsQuick
end
