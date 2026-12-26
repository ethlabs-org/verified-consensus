module
public import ConsensusLeanTest.Layers.Chain.Output
public import ConsensusLeanTest.Layers.Combined.TodayCallsRead
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery
public import ConsensusLeanTest.Layers.Optimistic.Output
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! # What users see of nodes that confirm early

`Optimistic/Output` says it on paper, at full delays. A node can be asked at any moment between two
calls, and an early confirmation can come with any call. Here a time is such a `Moment`, and the
record of a node changes with its calls (`recordIn`). The claims are the same definitions as on
paper (`Chain/Output`), and one is stronger: what a node confirms early, it shows from the next
moment on (`ShowsAtOnce`), also in the first 2 delays of a slot.

**Which reads this covers.** Those from 2 delays after the start of a slot until its count
(`Reader`), which is every time from 2 delays into slot 0 on. In the first 2 delays of a slot the
head still comes from the votes of the slot before. The node must be up since the start of the slot
before the one whose votes give its head. As on paper, the slot of these votes must be settled.

**When others see it.** What a reader is shown in slot `t / 4` by the clock, everybody is shown from
the count of the next slot on, at the latest 10 delays later. Without early confirmations it takes
one slot less (`OthersLater`). -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V}
  {x : Text V B}

/-- **A moment**: `(t, i)` is after the first `i` calls of step `t + 1`. The node has acted at time
`t`. Moments come one after the other in this order. -/
abbrev Moment := Nat ×ₗ Nat

/-! ## The record -/

open Classical in
/-- **What a newly confirmed block `C` makes of the record `E`**, for a node that knows `K`. It
replaces the record, unless it is part of the record already and this is in the tree. -/
noncomputable def renewed (K : Known B) (E C : B) : B :=
  if C ≤ E ∧ InTree K.chains K.root E then E else C

variable (r : TodayCalls.Run (nodes k c committee x))

/-- The record after the first `i` calls of step `t + 1`, if it was `E` at time `t`. Each early
confirmation renews it. -/
noncomputable def recordIn (v : V) (t : Nat) (E : B) : Nat → B
  | 0 => E
  | i + 1 => match confirmed r v t i with
    | none => recordIn v t E i
    | some w => renewed (r.within v t (i + 1)).known (recordIn v t E i) w.block

open Classical in
/-- **The record of node `v`** at time `t`, once it has acted. A count renews it too, if its result
is confirmed. A node that sleeps or restarts keeps its record. -/
noncomputable def record (v : V) : Nat → B
  | 0 => ⊥
  | t + 1 =>
    let E := recordIn r v t (record v t) (r.step v t).length
    let n := r.state v (t + 1)
    if r.up v (t + 1) ∧ (t + 1) % 4 = 2 ∧ n.Joined (t + 1) then
      match n.result with
      | none => E
      | some R => if n.Confirms ((t + 1) / 4 - 1) R then renewed n.known E R else E
    else E

/-- **The output**: the common part of the record that counts and the head, at every moment. All
that is shown at `(t, i)` comes from votes of slots up to `t / 4`. -/
noncomputable def display (head : V → Moment → B) : Display V B Moment where
  record v m := recordIn r v (ofLex m).1 (record r v (ofLex m).1) (ofLex m).2
  head := head
  root v m := (r.within v (ofLex m).1 (ofLex m).2).known.root
  has v m := (r.within v (ofLex m).1 (ofLex m).2).known.chains
  reads v m := Reader r v (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1)
  slot m := slotAt (ofLex m).1
  next m := (ofLex m).1 / 4 + 1

/-- **Whoever can be asked has a head** (`Leads`). -/
def LeadsAll (head : V → Moment → B) : Prop :=
  ∀ v m, (display r head).reads v m →
    Leads r v (ofLex m).1 (ofLex m).2 (slotAt (ofLex m).1) (head v m)

/-! ## The claims -/

/-- **What a node confirms early, it shows at once**: from the moment after this call on. -/
def ShowsAtOnce (head : V → Moment → B) (life g : Nat) : Prop :=
  ∀ v t i w, confirmed r v t i = some w → g ≤ t / 4 → ∀ m, toLex (t, i + 1) ≤ m →
    (display r head).reads v m → (outcome r).Settled life g ((display r head).slot m) →
      (display r head).Shows v m w.block

/-- **What is claimed of the output of nodes**, from a good start: as on paper
(`Optimistic.OutputClaims`). Confirmed means at a count or early. -/
def NodesShow (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
    (finals : V → Nat → Set (Nat × B)) (head : V → Moment → B),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → Assumed r committee finals →
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        (∀ s, 2 * (r.others s).ncard < (committee s).ncard) → LeadsAll r head →
          (display r head).Guarantees ((writes r).either (outcome r)) k k (outages := True) ∧
            ShowsAtOnce r head k 0

/-- **And once the chain is renewed in slot `a`** (`NodesRenewed`), as on paper
(`Optimistic.OutputRecovers`). It is safe from the first new block on. -/
def NodesShowAgain (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (x : Text V B) (r : TodayCalls.Run (nodes k c committee x))
    (finals : V → Nat → Set (Nat × B)) (head : V → Moment → B) (g H a : Nat),
    2 ≤ k → 2 ≤ c → x.Valid → r.Follows → Assumed r committee finals →
      3 * r.honestᶜ.ncard < 2 * Nat.card V →
        (∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) →
          3 * {v | x.record.Offends v}.ncard < Nat.card V → NodesRenewed r g H a →
            LeadsAll r head → (display r head).Recovered ((writes r).either (outcome r)) a ∧
              ShowsAtOnce r head 1 (a + 1)

end Consensus.Layers.Optimistic
end
