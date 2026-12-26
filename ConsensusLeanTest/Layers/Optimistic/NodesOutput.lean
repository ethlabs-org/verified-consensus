module
public import ConsensusLeanTest.Layers.Chain.Output
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery
public import ConsensusLeanTest.Layers.Optimistic.Output
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! # What users see of nodes that confirm early

`Optimistic/Output` says it on paper, at full delays. A node can be asked at any moment between two
calls, and an early confirmation can come with any call. Here a time is such a `Moment`, and the
record of a node changes with its calls (`recordIn`). The claims are the same definitions as on
paper (`Chain/Output`), and one is stronger: what a node confirms early, it shows from the next
moment on (`AtOnce`), also in the first 2 delays of a slot.

**Which reads this covers.** Those from 2 delays after the start of a slot until its count
(`Reads`), which is every time from 2 delays into slot 0 on. In the first 2 delays of a slot the
head still comes from the votes of the slot before. The node must be up since the start of the slot
before that one of its votes. As on paper, that slot must be settled.

**When others see it.** What a reader is shown in slot `t / 4` by the clock, everybody is shown from
the count of the next slot on, at the latest 10 delays later. Without early confirmations it takes
one slot less (`OthersLater`). -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V}
  {x : Text V B}

/-! ## Who asks, and when -/

/-- **A moment**: `(t, i)` is after the first `i` calls of step `t + 1`. The node has acted at time
`t`. Moments come one after the other in this order. -/
abbrev Moment := Nat ×ₗ Nat

section
variable {P : TodayCalls.Parts V B} (r : TodayCalls.Run P) (v : V) (m : Moment)

/-- The state of node `v` at a moment. -/
noncomputable abbrev now : TodayCalls.State P := r.within v (ofLex m).1 (ofLex m).2

/-- **Node `v` can be asked**, and gives a head for the votes of slot `j`: from 2 delays after the
start of the slot until its count. The node is up since the slot before began. It may restart
later. -/
structure Reads (j : Nat) : Prop where
  slot : 4 * j + 2 ≤ (ofLex m).1 ∧ (ofLex m).1 ≤ 4 * j + 5
  up : v ∈ r.upTo j ((ofLex m).1 - 4 * j)
  last : 0 < j → v ∈ r.upTo (j - 1) 6
  calm : ∀ l < (ofLex m).2, (r.step v (ofLex m).1)[l]? ≠ some .restart

/-! ## The head -/

/-- **Nothing that the node knows is against block `C`**: not its root, not what it knows of
finality, and no lock that is not expired. -/
structure Open (C : B) : Prop where
  root : OneChain C (now r v m).known.root
  limits : C ∈ (now r v m).known.chains → (now r v m).limits.Fits C
  locks : ∀ L ∈ P.keeper.holds (now r v m).locks ((ofLex m).1 / 4), OneChain C L.block

/-- **More than half of the votes** of slot `j` that the node has are for `C`. Those for it came
within 2 delays, with their blocks. -/
def Backs (j : Nat) (C : B) : Prop :=
  let n := now r v m
  Majority (fun _ A => A.ncard) j {y | (∃ a, (y, a) ∈ n.votes j ∧ a ≤ 4 * j + 2) ∧
    y.2 ∈ (r.state v (4 * j + 2)).known.chains ∧ n.known.root ≤ y.2} {y | ∃ a, (y, a) ∈ n.votes j} C

/-- **What is asked of a head `H`.** It extends the root, and every block that nothing is against,
if more than half of the votes are for it or a live lock is on it or above it. The walk of today's
node has this (`Slots/TodayRunEarlyHead`), and nothing else about it matters here. -/
structure Leads (j : Nat) (H : B) : Prop where
  root : (now r v m).known.root ≤ H
  passes : ∀ C, C ∈ (now r v m).known.chains → Open r v m C → (Backs r v m j C ∨
    ∃ L ∈ P.keeper.holds (now r v m).locks ((ofLex m).1 / 4), C ≤ L.block) → C ≤ H

end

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
  root v m := (now r v m).known.root
  has v m := (now r v m).known.chains
  reads v m := Reads r v m (slotAt (ofLex m).1)
  slot m := slotAt (ofLex m).1
  next m := (ofLex m).1 / 4 + 1

/-- Whoever can be asked has a head. -/
def LeadsAll (head : V → Moment → B) : Prop :=
  ∀ v m, (display r head).reads v m → Leads r v m (slotAt (ofLex m).1) (head v m)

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
        (∀ s, 2 * (r.others s).ncard < (committee s).ncard) →
          3 * {v | x.record.Offends v}.ncard < Nat.card V → NodesRenewed r g H a →
            LeadsAll r head → (display r head).Recovered ((writes r).either (outcome r)) a ∧
              ShowsAtOnce r head 1 (a + 1)

end Consensus.Layers.Optimistic
end
