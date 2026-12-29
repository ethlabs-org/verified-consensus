module
public import ConsensusLeanLayers.FastLocks.AddsUp
public import ConsensusLeanLayers.Framed.Rule
public import Mathlib.Order.Cover

@[expose] public section

/-! # Optimistic confirmation

A node need not wait for the count. As soon as three quarters of the committee of a slot have voted
for a block, it outputs the block and writes a fast lock on it. This can happen until 2 delays into
the slot, 4 delays before the count.

**Each time is a moment of its own.** Other levels look at a node when it votes and when it counts.
Here it can write in between, any number of times, and may sleep or restart right after. So a run
says for each `Write` which votes the node had then, and what finality told it. The test, the last
slot of the lock, and where all locks move are read at this moment.

A node keeps three kinds of locks apart, its `Stock`. The vote of slot `s + 1` gives up locks of
earlier slots only, and leaves the optimistic ones of slot `s` and of slot `s + 1` in place. -/

namespace Consensus.Layers.Chain

open Framed

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A node confirms `block` early.** `votes` are the votes of the slot that it has at this moment,
and `limits` its limits. For a node that falls asleep soon after, a run may name votes here that it
never got. This only allows more runs. -/
structure Write (V B : Type) where
  block : B
  votes : Look V B
  limits : Limits B

/-- What the nodes confirm early. `q v s 1` are the writes of node `v` in slot `s` before its vote,
in their order, and `q v s 2` those from its vote until 2 delays into the slot. -/
abbrev Quick (V B : Type) := V → (slot : Nat) → (delays : Nat) → List (Write V B)

/-- All writes of a slot. -/
def Quick.all (q : Quick V B) (v : V) (s : Nat) : List (Write V B) := q v s 1 ++ q v s 2

/-- Those who have a resolved vote for `C`. Who voted twice counts too. -/
def backers (S : Look V B) (C : B) : Set V := {v | ∃ X, (v, X) ∈ S.resolved ∧ C ≤ X}

/-- At least three quarters of the committee of slot `s` back `C`. -/
def ThreeQuarters (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Look V B)
    (C : B) : Prop :=
  3 * size s (committee s) ≤ 4 * size s (backers S C ∩ committee s)

/-! ## The locks of a node within a slot -/

/-- Locks where these limits move them. -/
noncomputable def _root_.Consensus.Layers.Framed.Limits.store (l : Limits B) (H : Set (Lock B)) :
    Set (Lock B) :=
  (fun L => l.pull L L) '' H

/-- **How a node writes a new lock.** -/
structure Fresh (B : Type) where
  /-- `last s H` is the last slot in which a new lock of slot `s` binds votes, if `H` are the locks
  of earlier slots. -/
  last : Nat → Set (Lock B) → Nat
  /-- The new lock moves when it is written, like the locks that the node has. If not, it first
  moves when the node next stores its locks. -/
  moved : Bool := true

/-- **Today's fast locks**, by `addsUp`. An early one expires like any other. -/
noncomputable abbrev Fresh.fast (k c : Nat) (moved : Bool := true) : Fresh B := ⟨addsUp k c, moved⟩

/-- New locks as the node writes them. -/
noncomputable def Fresh.put (e : Fresh B) (l : Limits B) (H : Set (Lock B)) : Set (Lock B) :=
  match e.moved with
  | true => l.store H
  | false => H

/-- The locks of a node in slot `s + 1`. -/
structure Stock (B : Type) where
  /-- Those that it wrote before slot `s`, and at the count of slot `s - 1`. -/
  older : Set (Lock B)
  /-- The optimistic ones of slot `s`. -/
  recent : Set (Lock B)
  /-- The optimistic ones of slot `s + 1`. -/
  new : Set (Lock B)

namespace Stock

def all (S : Stock B) : Set (Lock B) := S.older ∪ S.recent ∪ S.new

/-- All locks, where these limits move them. -/
noncomputable def stored (S : Stock B) (l : Limits B) : Stock B :=
  ⟨l.store S.older, l.store S.recent, l.store S.new⟩

/-- **A write in slot `s`.** The node stores all its locks where its limits move them now, and adds
the new one. -/
noncomputable def write (e : Fresh B) (s : Nat) (S : Stock B) (w : Write V B) : Stock B :=
  let T := S.stored w.limits
  { T with new := T.new ∪ e.put w.limits {⟨"fast", w.block, e.last s (T.older ∪ T.recent)⟩} }

/-- **When a node may confirm a block early**: the block extends its root, three quarters of the
committee back it, and no lock is against it, where the limits move the locks now. -/
def Allows (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Stock B)
    (w : Write V B) : Prop :=
  w.limits.root ≤ w.block ∧ ThreeQuarters size committee s w.votes w.block ∧
    ∀ M ∈ (S.stored w.limits).all, OneChain w.block M.block

/-- Each of these writes is allowed when it comes. -/
def AllowsAll (size : Nat → Set V → Nat) (committee : Nat → Set V)
    (e : Fresh B) (s : Nat) : Stock B → List (Write V B) → Prop
  | _, [] => True
  | S, w :: ws => S.Allows size committee s w ∧
      AllowsAll size committee e s (S.write e s w) ws

end Stock

/-! ## The level with these locks -/

section
variable (Λ : Locks V B) (Φ : V → (time : Nat) → Limits B) (e : Fresh B) (q : Quick V B)

/-- The locks after the writes of slot `s + 1` before the vote. -/
noncomputable def Quick.ready (v : V) (s : Nat) (S : Stock B) : Stock B :=
  (q v (s + 1) 1).foldl (Stock.write e (s + 1)) S

/-- What a vote in slot `s + 1` with these votes of slot `s` makes of the locks: older ones move by
their rule, and all move by the limits. -/
noncomputable def Stock.voted (v : V) (s : Nat) (S : Stock B) (L : Look V B) : Stock B where
  older := (Λ.within Φ).moved v s L S.older
  recent := (Φ v L.time).store S.recent
  new := (Φ v L.time).store S.new

open Classical in
/-- The locks just before node `v` writes in slot `s + 1` after its vote. A node that sleeps through
the vote leaves them where they are. -/
noncomputable def Quick.after (b : Ballot V B) (r : Run V B) (v : V) (s : Nat) (S : Stock B) :
    Stock B :=
  if v ∈ r.up s 5 then (q.ready e v s S).voted Λ Φ v s (r.used b v s) else q.ready e v s S

open Classical in
/-- What becomes of the locks `S` of node `v` in slot `s + 1`, until it has counted slot `s`: by its
writes, its vote, its last writes, and the count.

If the count has a result, the node stores its locks where its limits then move them. It writes new
ones on the highest blocks that no lock is against, not even an optimistic one of the slot that
has begun. -/
noncomputable def Quick.counted (b : Ballot V B) (r : Run V B) (v : V) (s : Nat) (S : Stock B) :
    Stock B :=
  let S := (q v (s + 1) 2).foldl (Stock.write e (s + 1)) (q.after Λ Φ e b r v s S)
  let l := Φ v (4 * s + 6)
  let T := if r.result v s = none then S else S.stored l
  let fits := fun X => ∀ M ∈ T.all, OneChain X M.block
  let new := {L ∈ Lock.backTo fits '' Λ.writes s (fun i _ => r.notes v i) T.older | L.block ≠ ⊥}
  ⟨T.older ∪ T.recent ∪ e.put l new, T.new, ∅⟩

/-- **The locks of node `v`** from 2 delays after the start of slot `s` until it writes in slot
`s + 1`, but for those that bind no vote of a later slot. -/
noncomputable def Quick.stock (b : Ballot V B) (r : Run V B) (v : V) : (s : Nat) → Stock B
  | 0 => ⟨∅, ∅, ∅⟩
  | s + 1 =>
    let T := q.counted Λ Φ e b r v s (Quick.stock b r v s)
    ⟨{L ∈ T.older | s + 2 ≤ L.last}, {L ∈ T.recent | s + 2 ≤ L.last}, ∅⟩

/-- **The level with locks `Λ` inside limits `Φ`, and early confirmations `q`.** A voter has written
locks in its slot already, and a proposer has not. All locks of a node stop what it outputs. -/
noncomputable def Count.withQuick (c : Count V B) (b : Ballot V B) : Parts V B where
  toCount := c
  ballot := b
  binds r v s L :=
    let S := q.stock Λ Φ e b r v s
    Lock.block '' ((if L.time = 4 * s + 5 then q.ready e v s S else S).voted Λ Φ v s L).all
  vetoes r v s := Lock.block '' (((q v (s + 1) 2).foldl (Stock.write e (s + 1))
    (q.after Λ Φ e b r v s (q.stock Λ Φ e b r v s))).stored (Φ v (4 * s + 6))).all
  holds r v s := Lock.block '' (q.stock Λ Φ e b r v s).all

/-! ## When a node writes -/

/-- **What is asked of the early confirmations that there are.** A level without them meets it. -/
structure Quick.Allowed (size : Nat → Set V → Nat) (committee : Nat → Set V) (b : Ballot V B)
    (r : Run V B) : Prop where
  /-- Only members of the committee vote. -/
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  /-- A proposal is directly on its parent: no block is between the two. -/
  direct : ∀ s v, ∀ Q ∈ r.received s v, Q.parent ⋖ Q.block
  /-- There are none in slot 0. -/
  start : ∀ v d, q v 0 d = []
  /-- The votes at each write are votes of the slot, and a voter votes once. -/
  genuine : ∀ v s, ∀ w ∈ q.all v s, w.votes.resolved ⊆ w.votes.all ∧
    ∀ x X, (x, X) ∈ w.votes.all →
      (x ∈ r.voters s ∨ x ∈ r.others s) ∧ (x ∈ r.voters s → X = r.vote s x)
  /-- A node that stays awake still has these votes. A restart loses them. -/
  own : ∀ v s d, v ∈ r.up s d → ∀ w ∈ q v s d, w.votes.all ⊆ r.seen v s d
  /-- Every write is allowed when it comes. -/
  may : ∀ v s, let S := q.stock Λ Φ e b r v s
    S.AllowsAll size committee e (s + 1) (q v (s + 1) 1) ∧
      (q.after Λ Φ e b r v s S).AllowsAll size committee e (s + 1) (q v (s + 1) 2)
  /-- **Votes have an order**: a voter that has another's vote when it writes before its own vote
  comes later. Else two voters of one slot could each be bound by a lock that rests on the vote of
  the other. -/
  order : ∀ s, ∃ place : V → Nat, ∀ v ∈ r.voters s, ∀ w ∈ q v s 1, ∀ x ∈ r.voters s,
    (x, r.vote s x) ∈ w.votes.all → place x < place v

/-- **The rule for early confirmations**: they are allowed, and each block that a node can confirm
early it does. -/
structure Quick.Rule (size : Nat → Set V → Nat) (committee : Nat → Set V) (b : Ballot V B)
    (r : Run V B) : Prop extends q.Allowed Λ Φ e size committee b r where
  /-- A block that three quarters back 2 delays into the slot is confirmed early, or one above it,
  if the node is awake since the slot before, if no lock that it had when the slot began is against
  the block, and if no other block that it confirmed early in this slot is. -/
  must : ∀ v s, v ∈ r.awake s → v ∈ r.up (s + 1) 2 → ∀ C,
    (Φ v (4 * (s + 1) + 2)).root ≤ C →
      ThreeQuarters size committee (s + 1) (r.look v (s + 1) 2 (4 * (s + 1) + 2)) C →
        (∀ M ∈ (q.stock Λ Φ e b r v s).all, OneChain C M.block) →
          (∀ w ∈ q.all v (s + 1), OneChain C w.block) → ∃ w ∈ q.all v (s + 1), C ≤ w.block

end

/-- **What nodes had when they wrote in slot `s` reaches the others** 3 delays into the slot: votes,
or two others of the same sender, and the blocks of the votes, unless a root is against them. This
is so in a good slot, also if a writer then sleeps or restarts, since it passed on what it got. But
`Run.Good` says it only of nodes that stay awake. -/
def Quick.Arrive (q : Quick V B) (r : Run V B) (s : Nat) : Prop :=
  ∀ v, ∀ w ∈ q.all v s, ∀ u ∈ r.up s 3, Backed w.votes.all (r.seen u s 3) ∧
    ∀ x ∈ w.votes.resolved, r.root u (4 * s + 3) ≤ x.2 → x.2 ∈ r.has u (4 * s + 3)

/-- **The outcome of a run with early confirmations.** A slot counts as good only if what the
writers had reaches the others. -/
def Quick.outcome (q : Quick V B) (P : Parts V B) (r : Run V B) : Outcome V B :=
  { r.outcome P with good := fun s => r.Good P.toCount s ∧ q.Arrive r s }

/-! ## What is claimed -/

section
variable (q : Quick V B)

/-- **The early output.** Before 2 delays into slot `s` are over, a block of node `v` that extends
`C` passed the test. This is not yet what its users see: if finality rules the block out, today's
node shows less, and it may fall asleep before. -/
def Quick.Shows (v : V) (s : Nat) (C : B) : Prop := ∃ w ∈ q.all v s, C ≤ w.block

/-- **What is shown early is safe from `g` on**, as long as the slots stay good. All later voters
vote for extensions of it, and every awake node confirms it from the next slot on. It is on one
chain with all that anybody confirms or shows early.

Not claimed: that the count of the same slot confirms it. That count can stop below it, since it
leaves out who voted twice (`Optimistic.CountStopsBelow`). -/
def Quick.Safe (o : Outcome V B) (life g : Nat) : Prop :=
  ∀ s v C, o.Settled life g s → q.Shows v s C →
    (∀ s' ≥ s, o.Settled life g s' → o.AllVoteFor (s' + 1) C) ∧
      (∀ s' > s, o.Settled life g s' → ∀ w ∈ o.awake s', o.confirms w s' C) ∧
        ∀ s' v' C', o.Settled life g s' → o.confirms v' s' C' ∨ q.Shows v' s' C' → OneChain C C'

/-- **It is fast when nearly all are honest**: the block of a sole honest proposer is shown 2 delays
into its slot, by all who are awake in this slot and the one before, if the slot is on time and
three quarters of its committee are voters. -/
def Quick.Live (size : Nat → Set V → Nat) (committee : Nat → Set V) (o : Outcome V B)
    (life g : Nat) : Prop :=
  ∀ s p Q, o.Settled life g s → o.onTime (s + 1) → o.onlyLeader s p Q →
    3 * size (s + 1) (committee (s + 1)) ≤
      4 * size (s + 1) (o.voters (s + 1) ∩ committee (s + 1)) →
      ∀ v ∈ o.awake s, v ∈ o.awake (s + 1) → q.Shows v (s + 1) Q.block

/-- **Nothing is shown early against a block that was confirmed `k + 1` slots before an outage**, by
any node, during the outage and after it, as long as the slots from `e` on are good. -/
def Quick.Survives (o : Outcome V B) (k life : Nat) : Prop :=
  ∀ m e v s C, o.Outage k life m e → s + k + 1 ≤ m → o.confirms v s C →
    ∀ s' > s, (∀ i, e ≤ i → i < s' → o.good i) → ∀ w D, q.Shows w s' D → OneChain C D

end

end Consensus.Layers.Chain
end
