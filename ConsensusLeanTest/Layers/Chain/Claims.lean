module
public import ConsensusLeanTest.Layers.Chain.Votes
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! # What is claimed of an available chain

The claims speak of the outcome of a run: who voted for what, who was awake, what each node
confirmed, and which slots were good. They do not depend on how nodes work, so every level states
them with the same words.

A claim about a slot asks for good slots up to that slot, and for nothing after it. So a run that
goes bad later, or that ends, loses no claim about what came before.

The claims use two numbers. After `k` results in a row that extend a block, a node is locked on it,
and the lock binds until `life` slots after the last of these results. -/

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B]

/-- The outcome of a run, slot by slot. -/
structure Outcome (V B : Type) where
  /-- The network and the committee were good in the slot. -/
  good : Nat → Prop
  /-- The votes of the slot arrived on time, and voters outnumbered the others. What came later may
  be lost. Every good slot is like this. -/
  onTime : Nat → Prop
  /-- The honest nodes awake from the start of the slot until it is confirmed. -/
  awake : Nat → Set V
  /-- The committee members of the slot that vote as the protocol says. -/
  voters : Nat → Set V
  /-- The vote of a voter. -/
  vote : Nat → V → B
  /-- The node confirms the block in the slot. -/
  confirms : V → Nat → B → Prop
  /-- `onlyLeader s p Q`: slot `s + 1` has one proposer only, `p`, honest and awake, and it proposes
  `Q`. -/
  onlyLeader : Nat → V → Proposal V B → Prop
  /-- Whatever votes of the slot the node uses in the next one, it finds a head to vote for. -/
  hasHead : V → Nat → Prop

namespace Outcome

variable (o : Outcome V B)

/-- All voters of slot `s` vote for extensions of `C`. The `others` may vote for anything. -/
def AllVoteFor (s : Nat) (C : B) : Prop := ∀ v ∈ o.voters s, C ≤ o.vote s v

/-- The slots from `g` to `s` are good. If `g` is later than `s`, this says nothing. -/
def GoodFrom (g s : Nat) : Prop := ∀ i, g ≤ i → i ≤ s → o.good i

/-- The slots from `g` to `s` are good, and `s` is late enough: if the run did not start well
(`g > 0`), locks from before `g` need time to expire. -/
def Settled (life g s : Nat) : Prop :=
  o.GoodFrom g s ∧ g ≤ s ∧ (g = 0 ∨ g + 2 * life ≤ s + 2)

/-- **Safety from `g` on**, as long as the slots stay good: the next voters vote for extensions of
what a node confirms, every awake node confirms it in later slots, and any two confirmed blocks are
on one chain. With `g = 0` this is sleepy safety. With `g` the first good slot after an outage it is
recovery. -/
def Safe (life g : Nat) : Prop := ∀ s v C, o.Settled life g s → o.confirms v s C →
  (∀ s' ≥ s, o.Settled life g s' → o.AllVoteFor (s' + 1) C) ∧
    (∀ s' > s, o.Settled life g s' → ∀ w ∈ o.awake s', o.confirms w s' C) ∧
      ∀ s' v' C', o.Settled life g s' → o.confirms v' s' C' → OneChain C C'

/-- **Progress from `g` on**: if the only proposer of a slot is honest and awake, every awake node
confirms its new block in this slot, and in all later ones as long as the slots stay good. The slot
must meet the condition `progress`. How often that happens is not part of the model. -/
def Live (life g : Nat) (progress : Nat → Prop := fun _ => True) : Prop :=
  ∀ s p Q, o.Settled life g s → o.onlyLeader s p Q → progress (s + 1) →
    ∀ s' > s, o.GoodFrom (s + 1) s' → ∀ v ∈ o.awake s', o.confirms v s' Q.block

/-- **An outage** that starts late in slot `m`, after its votes have arrived, and lasts until slot
`e`. So the slots before `m` are good, slot `m` is on time, and fewer than `life` slots in between
may be lost altogether. Whoever counts as a voter from slot `m + 1` to slot `e` was awake in the
slots `m - k` to `m`, and so holds the locks. After its vote in slot `m + 1` it may fall asleep
before it counts slot `m`. Other honest members that vote then count among
`others`. A lock binds no vote in the slot after the one for which it was written, so locks help
only if `life` is at least 2. -/
structure Outage (k life m e : Nat) : Prop where
  before : ∀ i < m, o.good i
  last : o.onTime m
  short : m < e ∧ e ≤ m + life
  binds : 2 ≤ life
  stayed : ∀ s, m < s → s ≤ e → ∀ v ∈ o.voters s, ∀ i, m ≤ i + k → i ≤ m → i + 1 < s → v ∈ o.awake i

/-- **The output survives an outage.** Let a node confirm `C` at least `k + 1` slots before it. Then
later voters vote for extensions of `C`, also during the outage, and after it as long as the slots
from `e` on are good. In these slots every awake node confirms `C`. And from slot `m` until then, a
node that was awake before the outage confirms nothing that conflicts with `C`. -/
def Survives (k life : Nat) : Prop :=
  ∀ m e v s C, o.Outage k life m e → s + k + 1 ≤ m → o.confirms v s C →
    (∀ s' ≥ s, o.GoodFrom e s' → o.AllVoteFor (s' + 1) C) ∧
      (∀ s' ≥ e, o.GoodFrom e s' → ∀ w ∈ o.awake s', o.confirms w s' C) ∧
      ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ o.awake i) → ∀ s', m ≤ s' → s' < e →
        ∀ D, o.confirms w s' D → OneChain C D

/-- **The guarantees of a voting chain.** All levels claim these, and a level only fills in its
numbers and conditions. A node is locked after `k` results in a row, and an outage may last for
fewer than `life` slots. Each condition is `True` if the level names none. The one for `progress` is
about one slot. -/
structure Guarantees (k life : Nat) (recovers : Prop := True)
    (progress : Nat → Prop := fun _ => True) (outages : Prop := True) : Prop where
  /-- The rules can be followed. Every block has finitely many ancestors. -/
  heads : (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, o.hasHead v s
  /-- From a good start the chain is safe, and if it `recovers`, also after any disturbance. -/
  safe : ∀ g, g = 0 ∨ recovers → o.Safe life g
  /-- It is live too, in the slots that meet the condition for `progress`. -/
  live : ∀ g, g = 0 ∨ recovers → o.Live life g progress
  /-- With the condition for `outages` the output survives them. -/
  survives : outages → o.Survives k life

end Outcome

end Consensus.Layers.Chain
end
