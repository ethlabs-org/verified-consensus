module
public import ConsensusLeanTest.Layers.Generic.Correct
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Cover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # A longest-chain protocol: an available ledger only

Not Goldilocks. In a slot nobody, one or several validators may make a block. An honest one builds
on the longest chain it knows. A block is confirmed when `depth` blocks are on top of it. There are
no votes, no committees and no quorums. Safety rests on who was drawn, and on every awake node
having all that awake honest nodes had before (`Sleepy`).

Transactions come from outside (`Intake`): what users gave each node, and what each node has. That
an honest maker includes what it has is a rule (`Includes`). That a transaction reaches the makers
is part of the named condition (`Sleepy`). Nothing is said about repeated or invented
transactions. -/

namespace Consensus.Layers.LongestChain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The draw of a run**: the honest and awake validators with the right to each slot, and the
number of rights of the others, who are faulty. One right can give several blocks. -/
structure Drawn (V : Type) where
  makers : Nat → Set V
  others : Nat → Nat

/-- What happens. The blocks are given: `⊥` is genesis and `a ≤ b` says that `b` extends `a`. -/
structure Run (V B : Type) extends Drawn V where
  height : B → Nat
  /-- Honest nodes that are awake in the slot. -/
  awake : Nat → Set V
  /-- The blocks that honest validators make in the slot, each with its maker. -/
  made : Nat → Set (V × B)
  /-- The slot of a block. -/
  slot : B → Nat
  /-- The blocks that a node knows at the start of a slot. -/
  known : V → Nat → Set B
  /-- The end of the chain that a node follows at the start of a slot. -/
  tip : V → Nat → B

/-- **The rules.** -/
structure Follows (r : Run V B) : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  /-- Heights count the blocks below, and slots increase along a chain. So slot 0 has no block but
  genesis: here blocks are made from slot 1 on, and in other variants slot 0 may have one. -/
  height : ∀ b, r.height b = {a | a < b}.ncard ∧ {a | a < b}.Finite
  slots : ∀ a b, a < b → r.slot a < r.slot b
  /-- Nobody knows a block before its slot is over. -/
  past : ∀ s v, ∀ b ∈ r.known v s, b = ⊥ ∨ r.slot b < s
  /-- **The longest chain.** -/
  longest : ∀ s, ∀ v ∈ r.awake s, r.tip v s ∈ r.known v s ∧
    ∀ b ∈ r.known v s, r.height b ≤ r.height (r.tip v s)
  keeps : ∀ s, ∀ v ∈ r.awake (s + 1), v ∈ r.awake s → r.known v s ⊆ r.known v (s + 1)
  /-- A node that stays awake changes only to a longer chain. This is one variant: others settle a
  tie in another way. -/
  stays : ∀ s, ∀ v ∈ r.awake s, v ∈ r.awake (s + 1) → r.height (r.tip v (s + 1)) =
    r.height (r.tip v s) → r.tip v (s + 1) = r.tip v s
  /-- **Making a block**: who has the right makes one block, on the tip. -/
  makes : ∀ s, ∀ v ∈ r.makers s, v ∈ r.awake s ∧ ∃ b, ∀ b', (v, b') ∈ r.made s ↔ b' = b
  builds : ∀ s v b, (v, b) ∈ r.made s → v ∈ r.makers s ∧ r.slot b = s ∧ r.tip v s ⋖ b
  /-- Every other block is of a slot to which the others have a right. The same right may give any
  number of blocks, on any chains. The rule is about the blocks that some node knows and those below
  them. `B` can have more: blocks that nobody has made, or that the others have shown to nobody. -/
  rights : ∀ v s, ∀ c ∈ r.known v s, ∀ b ≤ c, b ≠ ⊥ →
    (∃ u, (u, b) ∈ r.made (r.slot b)) ∨ 0 < r.others (r.slot b)

/-- **What the chain is asked to order.** None of it says what the protocol did. -/
structure Intake (V Tx : Type) where
  /-- The transactions that users gave a node by the start of the slot. They count if the node was
  awake then (`offered`, `Sleepy`). -/
  asked : V → Nat → Set Tx
  /-- The transactions that a node has had by the start of the slot, from users or from other nodes.
  Those that are in a block already still count, so a node may drop them from its pool. -/
  has : V → Nat → Set Tx

/-- **The rule of inclusion.** An awake node has what users gave it. And an honest block, or a block
below it, holds every transaction that its maker has had by the start of the slot. So blocks have no
limit on their size. -/
def Includes {Tx : Type} (txs : B → Set Tx) (r : Run V B) (I : Intake V Tx) : Prop :=
  (∀ s, ∀ v ∈ r.awake s, I.asked v s ⊆ I.has v s) ∧
    ∀ s v b, (v, b) ∈ r.made s → ∀ x ∈ I.has v s, ∃ a ≤ b, x ∈ txs a

/-- The slots from `a` to `b` with one right only, of an honest and awake validator. -/
noncomputable def lone (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).ncard = 1 ∧ d.others s = 0}.ncard

/-- The rights of the others in the slots from `a` to `b`. -/
def rights (d : Drawn V) (a b : Nat) : Nat := ∑ s ∈ Finset.Icc a b, d.others s

/-- **What everybody hears.** The network works in the `calm` slots. The blocks that an honest and
awake node knows or makes in a slot, and the transactions that users gave it, every node that is
awake in a later slot has then, if the network works in one of the two slots. The next slot alone is
not enough: if all nodes slept through one slot, those that wake up could otherwise know only
genesis.

This assumes more than a network that delivers in time. A node that wakes up has at once every block
that any awake honest node ever had and every transaction that users gave one, even if all of those
nodes are asleep by then. So blocks and transactions are stored somewhere, and catching up takes no
time. -/
def Delivers {Tx : Type} (calm : Nat → Prop) (r : Run V B) (I : Intake V Tx) : Prop :=
  ∀ s t, s < t → calm s ∨ calm t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ (∀ b, (v, b) ∈ r.made s → b ∈ r.known u t) ∧
      I.asked v s ⊆ I.has u t

/-- **At least `depth` slots and rights** between `a` and `b`: the slots with an honest maker and
the others' rights. -/
def Long (depth : Nat) (d : Drawn V) (a b : Nat) : Prop :=
  depth ≤ {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).Nonempty}.ncard + rights d a b

/-- **Few others from slot `k` on.** In every long stretch the slots with a lone honest block are
more than twice the others' rights. Twice, because one right can serve two chains: with a lone
honest block in two of every three slots, and the others in the third, two chains can grow side by
side for ever.

So the others may have less than a third of the slots, and not less than half as in the literature.
If `depth` is 3 or less they have none at all, in a run with at least `depth` such slots and rights.
And if slots are drawn at random, some stretch of an endless run almost surely breaks the condition,
however few the others are. The claim is about runs in which none does. It gives no probability. -/
def FewOthers (depth : Nat) (d : Drawn V) (k : Nat) : Prop :=
  ∀ a b, k ≤ a → Long depth d a b → 2 * rights d a b < lone d a b

/-- **The named condition**: the network always works, and the others are always few. -/
def Sleepy {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V Tx) : Prop :=
  Delivers (fun _ => True) r I ∧ FewOthers depth r.toDrawn 0

/-- **Healthy after slot `g`**: from then on the network works and the others are few. Until then
they have at most one right to each slot, and nothing need arrive. Nobody has to be awake all the
time. -/
def Healthy {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V Tx) (g : Int) : Prop :=
  Delivers (fun s => g < s) r I ∧ FewOthers depth r.toDrawn (g.toNat + 1) ∧
    ∀ s ≤ g.toNat, r.others s ≤ 1

/-- **An outage from slot `b₀` to slot `b₁`**, in which the network does not work. In every long
stretch that starts before `T` and goes on until then or longer, the lone honest blocks outside of
the outage are more than twice the others' rights, also counting those in the outage. So `T` is
early enough: the lone blocks between `T` and `b₀` make up for what the others can do in the outage.
The longer the outage, the earlier `T` has to be.

What an honest node had before `b₀` still reaches everybody, also those who wake up in the outage.
Only what is new in the outage need not arrive before it is over. -/
def Outage {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V Tx) (T b₀ b₁ : Int) : Prop :=
  0 ≤ T ∧ T < b₀ ∧ b₀ ≤ b₁ ∧ Delivers (fun s => s < b₀ ∨ b₁ < s) r I ∧
    ∀ a b : Nat, a < T → T ≤ b + 1 → Long depth r.toDrawn a b → 2 * rights r.toDrawn a b <
      lone r.toDrawn a (min b (b₀.toNat - 1)) + lone r.toDrawn (b₁.toNat + 1) b

/-- **The system.** A ledger is the set of the blocks that are at least `depth` below the tip. A
transaction is owed once users gave it to one node that was honest and awake. -/
def system (V B Tx : Type) [PartialOrder B] [OrderBot B] (txs : B → Set Tx) (depth : Nat) :
    System V (Set B) Tx where
  Run := Run V B × Intake V Tx
  Rules r := Follows r.1 ∧ Includes txs r.1 r.2
  broken _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ b ∈ l, x ∈ txs b, fun _ => True⟩
      occurs := fun _ => True
      time := fun s => s
      lasts := fun _ => True
      last := Int.toNat
      delay := 1
      honest := fun v t => v ∈ r.1.awake t.toNat
      ready := fun v t => v ∈ r.1.awake t.toNat
      offered := fun x t =>
        ∃ (s : Nat) (v : V), (s : Int) ≤ t ∧ v ∈ r.1.awake s ∧ x ∈ r.2.asked v s }
  read := fun
    | .available => some fun r v s =>
        {b | b ≤ r.1.tip v s ∧ r.1.height b + depth ≤ r.1.height (r.1.tip v s)}
    | _ => none
  Draw := Drawn V
  draw r := r.1.toDrawn
  reached _ t := t

/-- In every `i + 1` slots in a row, from slot `a` until slot `b` or for ever, the lone honest
blocks exceed twice the others' rights by more than `2 * depth`. -/
def Lucky (depth : Nat) : Luck (Drawn V) Nat :=
  ⟨fun d i a b => ∀ s : Nat, a ≤ s → (∀ e ∈ b, (s + i : Int) ≤ e) →
    2 * rights d s (s + i) + 2 * depth < lone d s (s + i),
    fun h ha s hs _ => h s (ha.trans hs) nofun⟩

/-- The latency is `i + 1` slots. `GoesOn` and `LiveAgain` add one message delay, in which the
transaction reaches the makers, so a transaction is in within `i + 2` slots.

After a disturbance the honest blocks first have to outrun the blocks that the others hold back, at
most one for each slot until `g`. So **the time to recover grows with `g`**: it is `i + 1` slots for
each slot until `g`, and one more. This is not tight. -/
def pace : Pace Nat := ⟨fun i => i + 1, fun i g => (g.toNat + 1) * (i + 1) + 1, 0⟩

/-- **The claim**, for `depth ≥ 1`. The available ledger goes on with whoever is awake, it recovers
from any disturbance, and what was read long enough before an outage lasts through it. Nothing is
said about finality.

The situations occur at every pace above `2 * depth` and from every time, if there are at least two
nodes and the blocks form a tree, each with finitely many below it, with an infinite chain from
genesis that has a transaction in it. The runs may be ones without others, in which every message
arrives. At the paces `2 * depth + 1` and `2 * depth + 2` the others can have no right from the
start of the luck on. No sleepy run is lucky at any other pace: nobody can make a block in slot 0,
so the `i + 1` slots from there have at most `i` lone blocks.

Read it for blocks with many children each. If all blocks are on one chain, no two conflict, and
safety says nothing. -/
def Claim (V B Tx : Type) [PartialOrder B] [OrderBot B] (txs : B → Set Tx) (depth : Nat) : Prop :=
  let S := system V B Tx txs depth
  1 ≤ depth → S.Serves .available ∧
    S.Promises .available (GoesOn (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (SafeAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (LiveAgain (fun r => Healthy depth r.1 r.2) (Lucky depth) pace) ∧
    S.Promises .available (Lasts .available (fun r => Outage depth r.1 r.2) 0) ∧
    (∀ i, 2 * depth < i → GoesOn.Occurs S (fun r => Sleepy depth r.1 r.2) (Lucky depth) pace i) ∧
    (∀ i g, 2 * depth < i → 0 ≤ g →
      LiveAgain.Occurs S (fun r => Healthy depth r.1 r.2) (Lucky depth) pace i g) ∧
    Lasts.Occurs S (fun r => Outage depth r.1 r.2) 0

end Consensus.Layers.LongestChain
end
