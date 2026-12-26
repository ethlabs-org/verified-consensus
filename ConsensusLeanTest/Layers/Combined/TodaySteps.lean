module
public import ConsensusLeanTest.Layers.Chain.Reading
public import ConsensusLeanTest.Layers.Combined.TodayWeights

@[expose] public section

/-! # Today's Goldilocks on paper, when nodes weigh a slot differently

As `Combined/TodayWeights`, but in the chain each node has its own weights. The weights change in
steps, and `step v s t` is the step by which node `v` counts the votes of slot `s` at time `t`. In
the draft specification the steps are dynasties.

* **The head, and giving up locks**: a node uses its own step.
* **A result, and a fast lock**: a node asks for a majority, or half of the committee, under its own
  step and under both neighbours. So what it finds is a majority for every node one step away.

A slot is good only if the voters outweigh the others under each step that somebody uses, and any
two nodes are at most one step apart: one when it counts the slot, the other when it votes next.

Left out: that a voter which misses the proposal walks again with the step that it had before the
freeze. This rule makes a voter count as the proposer did. Here progress has that as a condition. -/

namespace Consensus.Layers.TodaySteps

open Chain Finality Framed ValidatorSet

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **How nodes weigh votes.** -/
structure Steps (V : Type) where
  /-- What a validator weighs in a slot under a step. -/
  weigh : (step slot : Nat) → V → Nat
  /-- The step by which a node counts the votes of a slot at a time. -/
  step : V → (slot time : Nat) → Nat
  /-- The node knew the weights early enough to take all votes of the slot. Else it finds nothing in
  the slot, and writes no lock. -/
  settled : V → (slot : Nat) → Prop

namespace Steps

variable (σ : Steps V)

noncomputable def size (e : Nat) : Nat → Set V → Nat := fun s => weight (σ.weigh e s)

/-- The steps for which node `v` checks what it finds in slot `s`: its own and both neighbours. -/
def checks (v : V) (s : Nat) : Set Nat :=
  {e | e ≤ σ.step v s (4 * s + 6) + 1 ∧ σ.step v s (4 * s + 6) ≤ e + 1}

/-- The nodes that count slot `s`: they are awake and do not skip it. -/
def counters (r : Run V B) (s : Nat) : Set V := {v ∈ r.awake s | σ.settled v s}

/-- The steps that play a part in slot `s`: those that nodes check, and those of the next voters. -/
def used (r : Run V B) (s : Nat) : Set Nat :=
  {e | (∃ v ∈ σ.counters r s, e ∈ σ.checks v s) ∨ ∃ v ∈ r.up s 5, e = σ.step v s (4 * s + 5)}

end Steps

/-! ## The protocol -/

variable (σ : Steps V) (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
  (Φ : V → Nat → Limits B) (dom : V → Nat → Set B)

/-- **Counting.** No rule uses `e`. It says by which step `Run.Good` compares voters and others. -/
noncomputable def count (e : Nat) : Count V B :=
  { byWalkIn (σ.size e) rank Φ dom with
    finds := fun v s early all => {C | σ.settled v s ∧ ∃ D, C ≤ D ∧ (Φ v (4 * s + 6)).root ≤ D ∧
      ∀ i ∈ σ.checks v s, Majority (σ.size i) s early all D}
    heads := fun v s locks S =>
      (byWalkIn (σ.size (σ.step v s S.time)) rank Φ dom).heads v s locks S }

/-- The locks of node `v`. Slow locks rest on results. -/
noncomputable def locks (v : V) : Locks V B where
  writes := (slowLocks k).and fun j n H =>
    {L | L.kind = "fast" ∧ L.block ≠ ⊥ ∧ L.last = addsUp k c j H ∧
      IsGreatest {X | (∀ e ∈ σ.checks v j, X ∈ HalfSupport (σ.size e) committee j (n j le_rfl)) ∧
        ∀ M ∈ H, OneChain X M.block} L.block}
  moves u s S := givingUp (σ.size (σ.step u s S.time)) committee s S

/-- **The protocol of the chain.** For `e` see `count`. -/
noncomputable def goldilocks (e : Nat) : Parts V B :=
  let P := fun v => (count σ rank Φ dom e).with ((locks σ k c committee v).within Φ) twoProposals
  { toCount := count σ rank Φ dom e
    ballot := twoProposals
    binds := fun r v => (P v).binds r v
    vetoes := fun r v => (P v).vetoes r v
    holds := fun r v => (P v).holds r v }

/-! ## Good slots -/

/-- **A slot is good, or on time**, under each step that plays a part. -/
def Under (r : Run V B) (what : Count V B → Nat → Prop) (s : Nat) : Prop :=
  (σ.used r s).Nonempty ∧ ∀ e ∈ σ.used r s, what (count σ rank Φ dom e) s

/-- **Nodes are at most one step apart**: whoever votes next has a step that each node checked that
counted the slot. -/
def Close (r : Run V B) (s : Nat) : Prop :=
  ∀ v ∈ σ.counters r s, ∀ w ∈ r.up s 5, σ.step w s (4 * s + 5) ∈ σ.checks v s

/-- **The outcome.** Progress is claimed for a proposal if all who vote on it count the slot before
as its proposer did.

**A node that skips a slot is not `awake` in it.** The slot can still be good, since the node votes
like all others. Nothing is claimed about what this node confirms in this slot. In every slot that
it counts it confirms again all that it has to. If all nodes skip a slot, only the claims about
votes are left for it. For outages `Outage.stayed` asks for this `awake`: who votes in an outage
must have counted, and not skipped, the slots of the window before it. Its slow lock rests on them.
-/
noncomputable def outcome (r : Run V B) : Outcome V B :=
  { r.outcome (goldilocks σ k c committee rank Φ dom 0) with
    good := fun s => Under σ rank Φ dom r r.Good s ∧ Close σ r s
    awake := σ.counters r
    onTime := Under σ rank Φ dom r r.OnTime
    onlyLeader := fun s p Q => r.OnlyLeader s p Q ∧
      ∀ v ∈ r.up s 5, σ.step v s (4 * s + 5) = σ.step p s (4 * s + 4) }

/-- The others weigh less than half of the committee, under each step that plays a part. -/
def FewOthers (r : Run V B) : Prop :=
  ∀ s, ∀ e ∈ σ.used r s, 2 * σ.size e s (r.others s) < σ.size e s (committee s)

/-! ## The claims -/

/-- **A run of the level.** Finality is as in `TodayWeights.Runs`. -/
structure Runs (sets : B → Set (V → Nat)) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) : Prop where
  ranks : rank.Injective
  chain : r.Follows (goldilocks σ k c committee rank (fun v t => (K v t).limits f) r.domain 0)
  /-- A node that finds something in a slot checked the step by which it voted just before.
  `OwnChecked` says where this comes from. -/
  own : ∀ s, ∀ v ∈ σ.counters r s, σ.step v s (4 * s + 5) ∈ σ.checks v s
  finality : f.Rules (twoThirdsOfEach sets)
  tied : Tied f justified K
    ((goldilocks σ k c committee rank (fun v t => (K v t).limits f) r.domain 0).locked r) r honest
    (enough := twoThirdsOfEach sets)
  enough : ∀ T, (sets T).Nonempty → ∃ u ∈ sets T, 3 * weight u honestᶜ < 2 * weight u Set.univ

/-- **What is claimed**: the same as in `TodayWeights.Claims`, about the outcome above. -/
def Claims (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (σ : Steps V) (sets : B → Set (V → Nat)) (committee : Nat → Set V) (rank : B → Nat)
    (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Set V), Runs σ k c committee rank sets r f justified K honest →
      let Φ := fun v t => (K v t).limits f
      Guarantees f K (goldilocks σ k c committee rank Φ r.domain 0) r k
        (outages := FewOthers σ committee r) (frozen := True)
        (few := TodayWeights.Overlap f sets ∧ TodayWeights.FewOffend f sets)
        (o := outcome σ k c committee rank Φ r.domain r)

/-! ## Where the steps come from -/

/-- **How the draft specification sets the steps.** `high v t` is the highest dynasty of all blocks
that node `v` has at time `t`. A slot is counted by this dynasty, or by the one before if this one
has not started in the slot.

* Nodes keep their blocks, so `high` only grows.
* The step of a slot only grows at a node too. If the node learns of a later dynasty, the slot moves
  at most from the one before the old highest one to the one before the new one. If it learns that
  the same dynasty starts earlier, the slot can only move into it.
* `has_stable_dynasty`: a node counts a slot only by a dynasty that it knew at the start of the
  slot. Written there: the highest dynasty that it checks is at most one above the highest that it
  held then. -/
structure ByBlocks (σ : Steps V) (high : V → (time : Nat) → Nat) : Prop where
  grows : ∀ v t t', t ≤ t' → high v t ≤ high v t'
  near : ∀ v s t, σ.step v s t ≤ high v t ∧ high v t ≤ σ.step v s t + 1
  later : ∀ v s t t', t ≤ t' → σ.step v s t ≤ σ.step v s t'
  settled : ∀ v s, σ.settled v s → σ.step v s (4 * s + 6) ≤ high v (4 * s)

/-- **`Runs.own` then holds**: the dynasty by which a node voted is among the three that it checks.
At the vote the step was no higher than at the count, and at least the highest dynasty known at the
start of the slot, less one. The same is true of every step that the node had since the start of the
slot, so also of the one before the freeze. -/
def OwnChecked : Prop := ∀ (V : Type) (σ : Steps V) (high : V → Nat → Nat), ByBlocks σ high →
  ∀ v s, σ.settled v s → ∀ t, 4 * s ≤ t → t ≤ 4 * s + 6 → σ.step v s t ∈ σ.checks v s

/-! ## What decides the claims -/

/-- **The step from a result to the next vote.** Whatever a node finds in a good slot is part of the
head of every voter of the next slot, each with its own step, if no earlier lock is against it. The
voter has to have the blocks of these locks (`Run.Ready`), as in every level with limits. -/
def StillHead (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (σ : Steps V) (sets : B → Set (V → Nat)) (committee : Nat → Set V) (rank : B → Nat)
    (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Set V), Runs σ k c committee rank sets r f justified K honest →
      let Φ := fun v t => (K v t).limits f
      let P := goldilocks σ k c committee rank Φ r.domain 0
      ∀ s, (outcome σ k c committee rank Φ r.domain r).good s → ∀ v C,
        (∃ R, r.result v s = some R ∧ C ≤ R) → r.Uncontested P (s + 1) C →
          ∀ w ∈ r.up s 5, r.Ready P w s → ∀ H, r.Head P w s (r.view P.ballot w s) H → C ≤ H

/-- **Locks survive.** A node does not give up a lock on `C` while all voters vote for `C`, if the
others weigh less than half of the committee under the node's own step. Nothing is asked of the
steps of other nodes. -/
def LocksStand (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (σ : Steps V) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (Φ : V → Nat → Limits B)
    (dom : V → Nat → Set B), let P := goldilocks σ k c committee rank Φ dom 0
    r.Follows P → ∀ s v, let e := σ.step v s (4 * s + 5)
      2 * σ.size e s (r.others s) < σ.size e s (committee s) → ∀ L : Lock B,
        (r.outcome P).AllVoteFor s L.block →
          ((locks σ k c committee v).moves v s (r.used P.ballot v s) L).block = L.block

/-- **Progress needs its condition.** There is a run without faults, in which all slots are good and
no two nodes are ever more than one step apart. Still nobody ever confirms the proposal of a sole
honest proposer: the votes of the slot before were split, the two halves count them by neighbouring
steps, and each stays with its own block.

This is no lasting stall in the draft specification. There nodes can differ only on slots near the
start of a dynasty, and `SplitEnds` says what happens after that. -/
def SplitLasts : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (σ : Steps V) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B),
    let Φ := fun v t => (K v t).limits f
    let P := goldilocks σ 2 2 committee rank Φ r.domain 0
    Runs σ 2 2 committee rank (fun _ => {fun _ => 1}) r f justified K Set.univ ∧
    (∀ s, (outcome σ 2 2 committee rank Φ r.domain r).good s ∧ r.others s = ∅) ∧
    ∃ s p Q, r.OnlyLeader s p Q ∧ ∀ s' v, ¬ r.Confirms P v s' Q.block

/-- **A split ends with its cause.** For each `n ≥ 2` there is a run like that of `SplitLasts` in
which all nodes count the slots from `n` on by the same step. Up to slot `n` the votes stay split,
and nobody confirms more than genesis. In slot `n + 1` a sole proposer proposes a block, and all
nodes confirm it in this slot. `Claims` says that this is so in every run: progress needs equal
steps only for the slot before the proposal. -/
def SplitEnds : Prop := ∀ n ≥ 2, ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (σ : Steps V) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B),
    let Φ := fun v t => (K v t).limits f
    let P := goldilocks σ 2 2 committee rank Φ r.domain 0
    Runs σ 2 2 committee rank (fun _ => {fun _ => 1}) r f justified K Set.univ ∧
    (∀ s, (outcome σ 2 2 committee rank Φ r.domain r).good s ∧ r.others s = ∅) ∧
    (∀ s ≥ n, ∀ v w t t', σ.step v s t = σ.step w s t') ∧
    (∀ s, 1 ≤ s → s ≤ n → ∃ v w, ¬ OneChain (r.vote s v) (r.vote s w)) ∧
    (∀ s ≤ n, ∀ v C, r.Confirms P v s C → C = ⊥) ∧
    ∃ p Q, r.OnlyLeader n p Q ∧ ⊥ < Q.block ∧ ∀ v, r.Confirms P v (n + 1) Q.block

end Consensus.Layers.TodaySteps
end
