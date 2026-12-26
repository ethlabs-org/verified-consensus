module
public import ConsensusLeanTest.Layers.Combined.TodayCallsRecovery
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery
public import ConsensusLeanTest.Layers.Slots.TodayRenewal
public import ConsensusLeanTest.Layers.Slots.TodayRunSwitch

@[expose] public section

/-! # A healthy run of today's engine recovers: the statements

`TodayRenews` says when a healthy run is renewed, in the words of today's node states. Here this is
said of the run of nodes that `TodayRun` reads off, so that `TodayCalls.Recovers` applies. The slots
are counted from `s₀`, the first that starts when readers are ready.

| `TodayCalls.Run.Renewed` | Where it comes from in a healthy run |
| --- | --- |
| `good` | the network delivers, all honest validators are awake (`World.HealthyGood`, `GoodRead`) |
| `stayed` | nobody honest sleeps after the GST |
| `old` | `Today.Renewed.old`. A node that turns faulty gets nothing more in the run of nodes |
| `raised` | `Today.Renewed.raised`, at the step and slot of its time |
| fewer than a third offended | an honest validator never offends, and `Healthy` bounds the others |

The slot `a` is the one that is not counted yet when the lock is held. So for the time `t` of
`TodayRenews`, in message delays, it is `(t - 2) / 4`. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **A healthy run with leaders**, with the premises of `TodayRenews`: the run is healthy from
`gst` on. In every `X` slots in a row there is one for which every key that is selected to propose
is honest and ready, and still honest a delay later. This holds from the time when readers are ready
until the heal point, which the run reaches. Slot `s₀` is the first that starts when readers are
ready. -/
structure LedRun (A : ContractAssumptions S) (X : (goldilocksAdvert A).Idx) (gst : Time)
    (s₀ : Nat) : Prop where
  healthy : Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst
  led : LedOn (shapeLeaders S) (goldilocksAdvert A) rho .available X
    (readyFrom (goldilocksAdvert A) rho gst) (healFrom (goldilocksAdvert A) rho .available X gst)
  reached : healFrom (goldilocksAdvert A) rho .available X gst ≤ rho.horizon
  ready : readyFrom (goldilocksAdvert A) rho gst ≤ time E (4 * s₀)
  first : time E (4 * s₀) < readyFrom (goldilocksAdvert A) rho gst + 4 * E.ΔAC

/-- With optimistic confirmation the lock that renews the chain can be one of the slot that has just
begun. This costs 2 delays more. -/
def slack : (on : Bool) → Nat
  | false => 50
  | true => 52

/-- **Slot `a` is early**: at most `8 k + 10 X + 6 δt + 12` slots after `s₀`, and up to
`5 G / 4 + 1` more for the waits to sign, and it is counted by the heal point. -/
def InTime (A : ContractAssumptions S) (X : (goldilocksAdvert A).Idx) (gst : Time)
    (s₀ a : Nat) (on : Bool := false) : Prop :=
  4 * a ≤ 4 * s₀ + 32 * S.k + 40 * (X.1 : Nat) + 24 * S.δt + 5 * A.signGap + slack on ∧
    time E (4 * a + 6) ≤ healFrom (goldilocksAdvert A) rho .available X gst

/-- The run of nodes, with the catch-up of today's healthy readers and no look-back. The look-ahead
`W` says who counts among the others: a member that turns faulty this soon after its vote. -/
noncomputable abbrev healthyRun [Ordered S rho hn] (A : ContractAssumptions S) (W : Time)
    (on : Bool := false) :
    TodayCalls.Run (protocol S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W 0 on) :=
  run S rho hn (delays rho (goldilocksAdvert A).params.catchUp) W 0 on

section
variable {S rho hn} [Ordered S rho hn] {c W η : Time}

/-- **The run of nodes is renewed in slot `a`**, with either setting. With optimistic confirmation
the good slots are those of `outcomeOf`, and the lock can be an optimistic one of slot `a`. -/
def RenewedIn : (on : Bool) → TodayCalls.Run (protocol S rho hn c W η on) → (g H a : Nat) → Prop
  | false, r => r.Renewed
  | true, r => Optimistic.NodesRenewed r

/-- **The run of nodes has recovered in slot `a`**, with either setting: from there on it is safe
and live as long as the slots stay good, and finality stays with it. With optimistic confirmation,
what is shown early is safe too, and fast from the next slot on (`Optimistic.NodesRecovered`). -/
def RecoveredFrom : (on : Bool) → TodayCalls.Run (protocol S rho hn c W η on) → (a : Nat) → Prop
  | false, r => r.Recovered
  | true, r => Optimistic.NodesRecovered r

end

/-- **The slots of a healthy run are good**, from `s₀` on, as far as their votes are due before the
run ends. -/
def HealthyGood (on : Bool := false) : Prop := ∀ [Ordered S rho hn] (A : ContractAssumptions S)
  (X : (goldilocksAdvert A).Idx) (gst W : Time) (s₀ : Nat), Clean S rho on → 4 * E.ΔAC ≤ W →
    LedRun S rho A X gst s₀ → ∀ s ≥ s₀, time E (4 * s + 2) ≤ rho.horizon →
      (outcomeOf on (healthyRun S rho hn A W on)).good s

/-- **A healthy run of today's engine is renewed in time**, as a run of nodes. -/
def EngineRenews (on : Bool := false) : Prop := ∀ [Ordered S rho hn] (A : ContractAssumptions S)
  (X : (goldilocksAdvert A).Idx) (gst W : Time) (s₀ : Nat), Clean S rho on → 4 * E.ΔAC ≤ W →
    LedRun S rho A X gst s₀ →
      ∃ H a, InTime S rho A X gst s₀ a on ∧ RenewedIn on (healthyRun S rho hn A W on) s₀ H a

/-- **Few validators offend in a healthy run**, and more than a third stay honest. -/
def FewOffend (on : Bool := false) : Prop := ∀ [Ordered S rho hn] (A : ContractAssumptions S)
  (gst W : Time),
  Clean S rho on → Healthy (shapeLeaders S) (goldilocksAdvert A) rho gst →
    3 * {v | (text S rho hn).record.Offends v}.ncard < Nat.card V ∧
      3 * (healthyRun S rho hn A W on).honestᶜ.ncard < 2 * Nat.card V

/-- **A healthy run of today's engine recovers in time.** By the heal point there is a slot `a` from
which on it is safe and live, and all slots that the run reaches are good. No premise speaks of good
slots, locks or heights.

**Narrower than today's certified statement:** `Live` is about proposals, not yet about
transactions: it says that the block of a sole honest leader gets confirmed. That such leaders come,
and with them the transactions of users, is `EngineLive` in `TodayRunRecoveryLive`. -/
def EngineRecovers (on : Bool := false) : Prop := ∀ (A : ContractAssumptions S)
  (X : (goldilocksAdvert A).Idx) (gst W : Time) (s₀ : Nat), Clean S rho on → 4 * E.ΔAC ≤ W →
    LedRun S rho A X gst s₀ →
    ∃ _ : Ordered S rho hn, let r := healthyRun S rho hn A W on
      ∃ a, InTime S rho A X gst s₀ a on ∧ RecoveredFrom on r a ∧
        ∀ s ≥ a, time E (4 * s + 2) ≤ rho.horizon → (outcomeOf on r).good s

end Consensus.Layers.Slots.TodayRun
end
