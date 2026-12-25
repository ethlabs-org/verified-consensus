module
public import ConsensusLean.Milestones.System
public import ConsensusLean.Spec.Occurs

@[expose] public section

/-! # Continuation after healing

Take a run that heals from a bad network and whose honest validators fall asleep afterwards.
`Sleepy` and `Healthy` (`Spec/Correct`) do not cover its available and stable ledgers from then on:
`Sleepy` needs synchrony from the start, and `Healthy` needs every honest validator awake through
the end. `Continues L K` covers it. It is an untrusted side property, stated for any leaders and
advert, and no certified statement reaches it.

**The hand-over at `T`** (`Handover`), after GST `g`. Up to `T` the run is healthy: fewer than `β·n`
validators compromised by `T`, every honest one awake from `max g 0` to `T`, slow messages within
their bound, and fewer than `βK` of every nonempty committee selected in that time compromised by
`T`. From `T` to the horizon it is sleepy, among all validators and inside the committees: honest
validators may sleep and more may be compromised, while the ready ones outnumber the compromised
ones at the standard `θ = ½`. Synchrony holds from `g` to the horizon. Two more premises reach
beyond `T`:

* `crossing`: a nonempty committee selected from `max g 0` to `T`, and not after the horizon, has
  fewer than half of its members compromised six delays later, or by the horizon if that is earlier.
  The sleepy regime bounds only the committees selected from `T` on;
* `convicted`: what any two honest nodes have seen convicts fewer than `α·n` validators. At the
  standard fractions almost half of the validators may be compromised by the end. In Goldilocks and
  ePBS Goldilocks the available ledger follows finality, and without this premise late signatures
  could complete old honest votes into a conflicting finalization.

**The guarantees** (`ContinuedRun`) are those of `HealthyRun` for the available and the stable
output, with the same heal point, latency and leader patterns, for every hand-over at or after the
heal point. Nothing is claimed for the final output: after `T` too few validators may be honest and
awake to finalize.

`HandoverOccurs` says that the premises can be met with a transaction and a read at stake after `T`,
in the two ways that the healthy regime excludes: while an honest validator sleeps, and after at
least `β·n` validators are compromised. -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O}

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- What any two nodes saw while honest convicts fewer than `α·n` validators. -/
def ConvictedBelow (α : ℚ) (rho : Run F E) : Prop :=
  ∀ u v i j, i ≤ rho.events.length → j ≤ rho.events.length →
    rho.point.HonestAt u (rho.cutTime i) → rho.point.HonestAt v (rho.cutTime j) →
      ((convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card : ℚ) <
        α * Fintype.card V

variable (L : Leaders F) (K : Advert) (rho : Run F E)

/-- **Healthy from GST `g` up to the hand-over time `T`, sleepy from `T` on**, with few convicted
throughout. -/
structure Handover (g T : Time) : Prop where
  sync : rho.log.PSync rho.point g
  /-- Slow messages arrive within `slowDelay` message delays (`CommLog.SlowWithin`), for deadlines
  up to `T`. Nothing is owed for later deadlines. -/
  slow : rho.log.Arrives rho.point rho.log.slow
    (fun a => max a g + delays rho K.params.slowDelay - 1) T
  /-- Few compromised by `T`, and every honest validator awake on `[max g 0, T]`. -/
  healthy : rho.point.HealthyOn K.params.β g T
  healthyCommittee : rho.point.CommitteeHealthyOn (committee rho) K.params.βK (max g 0) T
  sleepy : rho.point.SleepyOn K.params.θ (delays rho K.params.catchUp) (delays rho K.params.ahead) T
    rho.horizon
  sleepyCommittee : rho.point.CommitteeSleepyOn (committee rho) K.params.θ 0
    (delays rho K.params.catchUp) (delays rho K.params.committeeAhead) T rho.horizon
  /-- A committee selected from `max g 0` to `T`, and not after the horizon, keeps an honest
  majority for six delays, or to the horizon if that is earlier. -/
  crossing : ∀ t, max g 0 ≤ t → t ≤ min T rho.horizon → (committee rho t).Nonempty →
    2 * (rho.point.faultyAt (min (t + delays rho 6) rho.horizon) ∩ committee rho t).card <
      (committee rho t).card
  convicted : ConvictedBelow K.params.α rho

/-- **Continued guarantees**, at a given hand-over regime, for the available and the stable
output. -/
structure ContinuedRun (handover : Time → Time → Prop) : Prop where
  /-- Ready readers agree and never roll back from the heal point through the horizon, if the leader
  pattern recurs up to the heal point. -/
  continuedSafe : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst T, handover gst T →
    healFrom K rho cap i gst ≤ T →
    LedOn L K rho cap i (readyFrom K rho gst) (healFrom K rho cap i gst) →
      (reads rho).ReadySafe (delays rho K.params.catchUp) g (healFrom K rho cap i gst)
  /-- Transactions get in from the heal point through the horizon, if the leader pattern recurs
  through the horizon. -/
  continuedLive : ∀ cap g, cap ≠ .final → O.output cap = some g → ∀ i gst T, handover gst T →
    healFrom K rho cap i gst ≤ T →
    LedOn L K rho cap i (readyFrom K rho gst) rho.horizon →
      (reads rho).TxLive (delays rho K.params.catchUp) g (healFrom K rho cap i gst)
        (delays rho (K.params.latency cap i))

end Run

/-- **Continues after healing**: the continued guarantees, or cryptography failed. -/
def Continues (L : Leaders F) (K : Advert) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V) (rho : Run F E), rho.StructuralValid →
    ContinuedRun L K rho (Handover K rho) ∨ rho.Forgery ∨ rho.HashCollision

/-- **The hand-over regime occurs** among the validators `V`: at every message delay above 1 and
every GST `g ≥ 0`, for the available and the stable output at every index, clean runs hand over at a
`T` at or after the heal point, with the leader pattern recurring throughout and both claims at
stake afterwards: a transaction is owed, and two readers are ready together, one of them again
later. -/
structure HandoverOccurs (L : Leaders F) (K : Advert) (V : Type) [Fintype V] [DecidableEq V] :
    Prop where
  /-- Some honest validator is asleep at every time after `T`, while the claims are at stake. -/
  asleep : ∀ cap i (Δ g : Time), cap ≠ .final → 1 < Δ → 0 ≤ g →
    ∃ (E : Env V) (rho : Run F E) (T : Time) (s : V), CleanAt Δ rho ∧ Handover K rho g T ∧
      healFrom K rho cap i g ≤ T ∧ LedOn L K rho cap i (readyFrom K rho g) rho.horizon ∧
      (∀ t, T < t → t ≤ rho.horizon → rho.point.HonestAt s t ∧ E.awake s t = false) ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) T (delays rho (K.params.latency cap i)) ∧
      SafeActive (delays rho K.params.catchUp) T rho.point
  /-- At least `β·n` validators are compromised by a time `κ`, and the claims are at stake after
  `κ`. -/
  compromised : ∀ cap i (Δ g : Time), cap ≠ .final → 1 < Δ → 0 ≤ g →
    ∃ (E : Env V) (rho : Run F E) (T κ : Time), CleanAt Δ rho ∧ Handover K rho g T ∧
      healFrom K rho cap i g ≤ T ∧ LedOn L K rho cap i (readyFrom K rho g) rho.horizon ∧
      K.params.β * Fintype.card V ≤ (rho.point.faultCount κ : ℚ) ∧
      rho.point.TxLiveActive (delays rho K.params.catchUp) κ (delays rho (K.params.latency cap i)) ∧
      SafeActive (delays rho K.params.catchUp) κ rho.point

end Consensus

end
