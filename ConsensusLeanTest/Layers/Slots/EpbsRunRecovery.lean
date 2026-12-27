module
public import ConsensusLeanTest.Layers.Combined.TodayEpbsRecovery
public import ConsensusLeanTest.Layers.Slots.EpbsGoodObligations

@[expose] public section

/-! # A healthy run of today's ePBS engine recovers: the statements

`TodayEpbsQuick.Recovers` says that the level recovers once its chain is renewed. Here is that a
healthy run of the engine is renewed, and when at the latest. The slots are counted from `s₀`, the
first that starts when readers are ready.

* `good`: `EngineHealthyGood`.
* `stayed`: nobody honest sleeps after GST.
* `old`: `H` is the greatest height of a chain that a node had when slot `s₀` was over. Each node
  counts with what it had while it was honest.
* `raised`: the lock with which an honest validator signs to leave height `H + 1`. It signs only for
  a block at or below a lock.

**Which lock.** The first signature above `H` comes from a fast lock of the last two slots. On paper
it is one that the node holds after a count, or an early confirmation of the slot that has just
begun. It need not be the first lock above `H`.

**When.** The proposals of honest leaders, a finality timeout apart, raise the height by one each
time, and four such steps are enough. The library gives this for its certified numbers: at most
`32 k + 40 X + 24 T + 51` message delays after the start of slot `s₀`, where `T` is the finality
timeout and `X` the longest gap between leaders. Goldilocks has the same number and the wait of a
validator for its turn to sign, which ePBS does not have.

**Against the certified heal point.** The heal point of `epbsAdvert` is `40 k + 44 X + 28 T + 75`
delays after GST. The first count from which the run is safe again, that of slot `a`, comes at least
`8 k + 4 X + 4 T - 2` delays earlier, so 42 or more. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (r : (epbsSystem ep V).Run)

/-- **A healthy run with leaders**, with the premises of the certified `healedSafe`. The run is
healthy from `gst` on. In every `X` slots in a row there is one with a sole proposer that is honest
and ready. This holds from the time when readers are ready until the heal point, which the run
reaches. The timeout is the certified one. Slot `s₀` is the first that starts when readers are
ready. -/
structure LedRun (X : ℕ+) (gst : Time) (s₀ : Nat) : Prop where
  timeout : 3 * ep.fgSlots ≤ ep.timeout
  healthy : Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst
  led : LedOn (epbsLeaders ep) (epbsAdvert ep) r.2 .available X (readyFrom (epbsAdvert ep) r.2 gst)
    (healFrom (epbsAdvert ep) r.2 .available X gst)
  reached : healFrom (epbsAdvert ep) r.2 .available X gst ≤ r.2.horizon
  ready : readyFrom (epbsAdvert ep) r.2 gst ≤ time r (4 * s₀)
  first : time r (4 * s₀) < readyFrom (epbsAdvert ep) r.2 gst + 4 * r.1.ΔAC

/-- **Slot `a` is early**: it is at most `8 k + 10 X + 6 T + 12` slots after `s₀`, and it is counted
by the heal point. -/
def InTime (X : ℕ+) (gst : Time) (s₀ a : Nat) : Prop :=
  s₀ ≤ a ∧ a ≤ s₀ + 8 * ep.k + 10 * X + 6 * ep.timeout + 12 ∧
    time r (4 * a + 6) ≤ healFrom (epbsAdvert ep) r.2 .available X gst

/-- **A healthy run of today's ePBS engine is renewed in time.** -/
def EngineRenews : Prop := ∀ (X : ℕ+) (gst : Time) (s₀ : Nat),
  Clean r → LedRun r X gst s₀ → ∃ _ : Ordered r,
    let c := catchUp r
    let W := lookAhead r
    ∃ H a, InTime r X gst s₀ a ∧
      Today.Renewed (record r) (parts r c W 0) (heardRun r c W 0) s₀ H a (o := outcome r c W 0)

/-- **Few validators offend in a healthy run**: an honest validator never does. -/
def FewOffend : Prop := ∀ gst : Time, Clean r →
  Healthy (epbsLeaders ep) (epbsAdvert ep) r.2 gst →
    3 * {v | (record r).Offends v}.ncard < Nat.card V

/-- **A healthy run of today's ePBS engine recovers in time.** By the heal point there is a slot `a`
from which on it is safe and live, what is shown early is safe, and payloads get in. All later slots
that the run reaches are good. No premise speaks of good slots, locks or heights.

**Narrower than the certified statement:** `Live` is about proposals, not about transactions, and
this is about what nodes confirm, not about what users see. -/
def EngineRecovers : Prop := ∀ (X : ℕ+) (gst : Time) (s₀ : Nat),
  Clean r → LedRun r X gst s₀ → ∃ _ : Ordered r,
    let c := catchUp r
    let W := lookAhead r
    let G := parts r c W 0
    let R := heardRun r c W 0
    let o := outcome r c W 0
    ∃ a, InTime r X gst s₀ a ∧ Today.Recovered (record r) G R a (o := o) ∧ (quick r).Safe o 1 a ∧
      (quick r).Live G.size (committee r c W 0) o 1 (a + 1) ∧
        PayloadIn G R (mail r) (o := o) (g := a) ∧
          ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → SlotFine r c W 0 s

end Consensus.Layers.Slots.EpbsRun
end
