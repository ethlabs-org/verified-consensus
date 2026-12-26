module
public import ConsensusLeanTest.Layers.Chain.Move
public import ConsensusLeanTest.Layers.Chain.Run

@[expose] public section

/-! # Optimistic confirmation

A node need not wait for the count. As soon as three quarters of the committee of a slot have voted
for a block, it outputs the block and writes a fast lock on it. This can happen until 2 delays into
the slot, 4 delays before the count.

The core stays as it is. At the count of its slot an optimistic lock joins the others, and from then
on it is held like any fast lock. New is only what it does before that:

* it binds the vote of the next slot, which does not move it, and also the vote of its own slot, if
  it was written before the node voted;
* no other lock and no output goes against it, at the count of its slot and at that of the slot
  before, which comes 2 delays into its slot.

`q v s d` are the optimistic locks that node `v` has written `d` delays after the start of slot `s`.
Only two moments matter: `d = 1` stands for "just before it votes in slot `s`", for its votes and
blocks too, and `d = 2` is the end of the time in which it writes them. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- The optimistic locks of all nodes in a run. -/
abbrev Quick (V B : Type) := V → (slot : Nat) → (delays : Nat) → Set (Lock B)

/-- Those who have a resolved vote for `C`. Who voted twice counts too. -/
def backers (S : Look V B) (C : B) : Set V := {v | ∃ X, (v, X) ∈ S.resolved ∧ C ≤ X}

/-- At least three quarters of the committee of slot `s` back `C`. -/
def ThreeQuarters (size : Nat → Set V → Nat) (committee : Nat → Set V) (s : Nat) (S : Look V B)
    (C : B) : Prop :=
  3 * size s (committee s) ≤ 4 * size s (backers S C ∩ committee s)

/-! ## The level with these locks -/

variable (Λ Λ₀ : Locks V B) (q : Quick V B)

/-- The locks of `Λ`, for a node `v` that did `D` and has the optimistic locks `q v` beside them.
`Λ₀` says what else can move an optimistic lock until the count of its slot: the limits of a node do
so, but votes do not. When the node counts slot `j`, it adds the optimistic locks of slot `j`, also
if it finds no result. All other new locks move back to where they are against no optimistic lock of
slots `j` and `j + 1`. If there is a result, `Locks.held` then trims all of them. -/
noncomputable def Quick.beside (v : V) (D : Diary V B) : Locks V B where
  writes j n H :=
    let own := Λ₀.next v D j (q v j 2)
    let fits := fun X => ∀ E ∈ Λ₀.trims v j '' own ∪ q v (j + 1) 2, OneChain X E.block
    own ∪ {L ∈ Lock.backTo fits '' Λ.writes j n H | L.block ≠ ⊥}
  moves := Λ.moves
  trims := Λ.trims

/-- The locks that node `v` holds just before it votes in slot `s + 1`, without the optimistic locks
of slot `s`. -/
noncomputable def Quick.held (b : Ballot V B) (r : Run V B) (v : V) (s : Nat) :
    Set (Lock B) :=
  (q.beside Λ Λ₀ v (r.diary b v)).held v (r.diary b v) s

/-- **The level with locks `Λ` and optimistic locks `q`.** They bind votes, stop outputs, and count
as held, from the moment when they are written. So `holds r v s` goes on until the end of the time
in which `v` writes those of slot `s + 1`. -/
noncomputable def Count.withQuick (c : Count V B) (b : Ballot V B) : Parts V B where
  toCount := c
  ballot := b
  binds r v s S := Lock.block '' (Λ.moved v s S (q.held Λ Λ₀ b r v s) ∪
    Λ₀.moved v s S (q v s 2) ∪ {L ∈ q v (s + 1) 1 | S.time = 4 * s + 5})
  vetoes r v s := Lock.block '' (Λ.left v s (r.used b v s) (q.held Λ Λ₀ b r v s) ∪
    Λ₀.left v s (r.used b v s) (q v s 2) ∪ q v (s + 1) 2)
  holds r v s := Lock.block '' (q.held Λ Λ₀ b r v s ∪ q v s 2 ∪ q v (s + 1) 2)

/-! ## When a node writes them -/

/-- **The rule for optimistic locks.** `last s H` is the last slot in which such a lock of slot `s`
binds votes, if `H` are the locks of earlier slots. `fits v t` are the blocks that node `v` may lock
at time `t`.

A node looks again after every message, and may write several locks in one slot, each higher than
the one before. So `may` says what holds for each of them, and `must` that the last one is high
enough. -/
structure Quick.Rule (size : Nat → Set V → Nat) (committee : Nat → Set V)
    (last : Nat → Set (Lock B) → Nat) (fits : V → Nat → B → Prop) (b : Ballot V B) (r : Run V B) :
    Prop where
  /-- Only members of the committee vote. -/
  members : ∀ s, r.voters s ∪ r.others s ⊆ committee s
  /-- There are none in slot 0. -/
  start : ∀ v d, q v 0 d = ∅
  grows : ∀ v s, q v s 1 ⊆ q v s 2
  /-- Three quarters back the block of each lock, as the node reads their votes when it writes it:
  its root may move on later. The block is against no other optimistic lock of the slot, and against
  no lock that the node held when it wrote it. With its vote the node has moved those of earlier
  slots. -/
  may : ∀ v s d, d = 1 ∨ d = 2 → ∀ L ∈ q v (s + 1) d,
    let older := q.held Λ Λ₀ b r v s
    let recent := q v s 2
    let S := r.used b v s
    L.kind = "fast" ∧ L.last = last (s + 1) (older ∪ recent) ∧
      (∃ t, 4 * (s + 1) ≤ t ∧ t ≤ 4 * (s + 1) + d ∧
        ThreeQuarters size committee (s + 1) (r.look v (s + 1) d t) L.block) ∧
      (∀ M ∈ q v (s + 1) d, OneChain L.block M.block) ∧
      ∀ M ∈ if d = 1 then Λ₀.moved v s S (older ∪ recent) else
        Λ.left v s S older ∪ Λ₀.left v s S recent, OneChain L.block M.block
  /-- A block that three quarters back is locked, or a later one, if the node has been awake and may
  lock the block, no lock of an earlier slot is against it, and neither is another block that three
  quarters backed at some moment before. -/
  must : ∀ v s d, d = 1 ∧ v ∈ r.up s 5 ∨ d = 2 ∧ v ∈ r.awake s → ∀ C,
    let passes := fun t => ThreeQuarters size committee (s + 1) (r.look v (s + 1) d t)
    passes (4 * (s + 1) + d) C → fits v (4 * (s + 1) + d) C →
      (∀ M ∈ q.held Λ Λ₀ b r v s ∪ q v s 2, OneChain C M.block) →
        (∀ C', passes (4 * (s + 1)) C' → OneChain C C') → ∃ L ∈ q v (s + 1) d, C ≤ L.block
  /-- **Votes have an order**: a voter that has another's vote before it votes comes later. Else two
  voters of one slot could each be bound by a lock that rests on the vote of the other. -/
  order : ∀ s, ∃ place : V → Nat, ∀ v ∈ r.voters s, ∀ x ∈ r.voters s,
    (x, r.vote s x) ∈ r.seen v s 1 → place x < place v

/-! ## What is claimed -/

/-- **The optimistic output.** Node `v` shows `C` already 2 delays into slot `s`. -/
def Quick.Shows (v : V) (s : Nat) (C : B) : Prop := ∃ L ∈ q v s 2, C ≤ L.block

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

end Consensus.Layers.Chain
end
