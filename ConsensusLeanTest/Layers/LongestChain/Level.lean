module
public import ConsensusLeanTest.Layers.Generic.Correct
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Cover

@[expose] public section

/-! # A longest-chain protocol: an available ledger only

One of the three protocols of the generic layer (`Layers/Members`). In a slot nobody, one or several
validators may make a block. An honest one builds on the longest chain it knows. A block is
confirmed when `depth` blocks are on top of it. There are no votes, no committees and no quorums.
Safety rests on who was drawn, and on every awake node having all that awake honest nodes had before
(`Sleepy`).

Transactions come from outside (`Intake`): what users gave each node, and what each node has. That
an honest maker includes what it has is a rule (`Includes`). That a transaction reaches the makers
is part of the named condition (`Sleepy`). Nothing is said about repeated transactions. -/

namespace Consensus.Layers.LongestChain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The draw of a run**: the honest and awake validators with the right to each slot, and the
slots to which the others, who are faulty, have a right. How many rights they have to one slot makes
no difference: one right can give several blocks, and a chain has at most one block of each slot. -/
structure Drawn (V : Type) where
  makers : Nat → Set V
  others : Set Nat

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
    (∃ u, (u, b) ∈ r.made (r.slot b)) ∨ r.slot b ∈ r.others

/-- **What the chain is asked to order.** None of it says what the protocol did. -/
structure Intake (V B Tx : Type) where
  /-- The transactions that a block adds. -/
  txs : B → Set Tx
  /-- The transactions that users gave a node by the start of the slot. They count if the node was
  awake then (`offered`, `Sleepy`). -/
  asked : V → Nat → Set Tx
  /-- The transactions that a node has had by the start of the slot, from users or from other nodes.
  Those that are in a block already still count, so a node may drop them from its pool. -/
  has : V → Nat → Set Tx

/-- **The rule of inclusion.** An awake node has what users gave it, and nothing that they gave to
no awake node by then. A transaction that a faulty node made up counts as one from a user. An honest
block, or a block below it, holds every transaction that its maker has had by the start of the slot.
So blocks have no limit on their size. And an honest block adds no other. Genesis has none. -/
structure Includes {Tx : Type} (r : Run V B) (I : Intake V B Tx) : Prop where
  given : ∀ s, ∀ v ∈ r.awake s, I.asked v s ⊆ I.has v s ∧
    ∀ x ∈ I.has v s, ∃ s' ≤ s, ∃ u ∈ r.awake s', x ∈ I.asked u s'
  all : ∀ s v b, (v, b) ∈ r.made s → ∀ x ∈ I.has v s, ∃ a ≤ b, x ∈ I.txs a
  only : I.txs ⊥ = ∅ ∧ ∀ s v b, (v, b) ∈ r.made s → I.txs b ⊆ I.has v s

/-- The slots from `a` to `b` with one right only, of an honest and awake validator. -/
noncomputable def lone (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).ncard = 1 ∧ s ∉ d.others}.ncard

/-- The slots from `a` to `b` to which the others have a right. -/
noncomputable def theirs (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ s ∈ d.others}.ncard

/-- **What everybody hears until slot `e`.** The network works in the `calm` slots. The blocks that
an honest and awake node knows or makes in a slot, and the transactions that users gave it, every
node that is awake in a later slot has then, if the network works in one of the two slots. The next
slot alone is not enough: if all nodes slept through one slot, those that wake up could otherwise
know only genesis.

This assumes more than a network that delivers in time. A node that wakes up has at once every block
that any awake honest node ever had and every transaction that users gave one, even if all of those
nodes are asleep by then. So blocks and transactions are stored somewhere, and catching up takes no
time. -/
def Delivers {Tx : Type} (calm : Nat → Prop) (r : Run V B) (I : Intake V B Tx)
    (e : Nat) : Prop :=
  ∀ s t, s < t → t ≤ e → calm s ∨ calm t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ (∀ b, (v, b) ∈ r.made s → b ∈ r.known u t) ∧
      I.asked v s ⊆ I.has u t

/-- **At least `depth` slots in use** between `a` and `b`: those with an honest maker or a right of
the others. A chain has at most one block of each, so in fewer slots it does not grow by
`depth`. -/
def Long (depth : Nat) (d : Drawn V) (a b : Nat) : Prop :=
  depth ≤ {s | a ≤ s ∧ s ≤ b ∧ ((d.makers s).Nonempty ∨ s ∈ d.others)}.ncard

/-- **Few others from slot `k` until slot `e`.** In every long stretch the slots with a lone honest
block are more than twice the slots of the others. Twice, because one slot can serve two chains:
with a lone honest block in two of every three slots, and the others in the third, two chains can
grow side by side for ever.

So the others may have less than a third of the slots, and not less than half as in the literature.
If `depth` is 3 or less they have none at all, in a run with at least `depth` slots in use. If slots
are drawn at random, a long run almost surely breaks the condition somewhere. What is read before
that is covered: no guarantee looks at what comes later. The claim gives no probability. -/
def FewOthers (depth : Nat) (d : Drawn V) (k e : Nat) : Prop :=
  ∀ a b, k ≤ a → b ≤ e → Long depth d a b → 2 * theirs d a b < lone d a b

/-- **The named condition**, until slot `t`: the network always works, and the others are always
few. -/
def Sleepy {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V B Tx) (t : Int) : Prop :=
  Delivers (fun _ => True) r I t.toNat ∧ FewOthers depth r.toDrawn 0 t.toNat

/-- **Healthy after slot `g`, until slot `t`**: the network works and the others are few. Until `g`
nothing need arrive, and the others may have a right to every slot. Nobody has to be awake all the
time. -/
def Healthy {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V B Tx) (g t : Int) : Prop :=
  Delivers (fun s => g < s) r I t.toNat ∧ FewOthers depth r.toDrawn (g.toNat + 1) t.toNat

/-- **An outage from slot `b₀` to slot `b₁`**, in which the network does not work, in a run looked
at until slot `t`. In every long stretch that starts before `T` and goes on until then or longer,
the lone honest blocks outside of the outage are more than twice the slots of the others, also
counting theirs in the outage. So `T` is early enough: the lone blocks between `T` and `b₀` make up
for what the others can do in the outage. The more slots they have in it, the earlier `T` has to be.
How long the outage is does not count by itself.

Only what was read by `T` is protected. Nothing is said about what is confirmed later, also not
during the outage.

What an honest node had before `b₀` still reaches everybody, also those who wake up in the outage.
Only what is new in the outage need not arrive before it is over. -/
def Outage {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V B Tx) (T b₀ b₁ t : Int) :
    Prop :=
  0 ≤ T ∧ T < b₀ ∧ b₀ ≤ b₁ ∧ Delivers (fun s => s < b₀ ∨ b₁ < s) r I t.toNat ∧
    ∀ a b : Nat, a < T → T ≤ b + 1 → b ≤ t →
      Long depth r.toDrawn a b → 2 * theirs r.toDrawn a b <
        lone r.toDrawn a (min b (b₀.toNat - 1)) + lone r.toDrawn (b₁.toNat + 1) b

/-- **The system.** A ledger is the set of the blocks that are at least `depth` below the tip. A
transaction is owed once users gave it to one node that was honest and awake. -/
def system (V B Tx : Type) [PartialOrder B] [OrderBot B] (depth : Nat) :
    System V (Set B) Tx where
  Run := Run V B × Intake V B Tx
  Rules r := Follows r.1 ∧ Includes r.1 r.2
  broken _ _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ b ∈ l, x ∈ r.2.txs b,
        fun l => ∀ a ∈ l, ∀ b ∈ l, a ≤ b ∨ b ≤ a⟩
      occurs := fun _ => True
      time := fun s => s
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

/-- In every `i + 1` slots in a row from slot `a` until slot `b` the lone honest blocks exceed twice
the slots of the others by more than `2 * depth`. -/
def Lucky (depth : Nat) : Luck (Drawn V) Nat :=
  ⟨fun d i a b => ∀ s : Nat, a ≤ s → (s + i : Int) ≤ b →
    2 * theirs d s (s + i) + 2 * depth < lone d s (s + i),
    fun h ha hb s h1 h2 => h s (ha.trans h1) (h2.trans hb)⟩

/-- The slots to which the others have a right. -/
def Missed (d : Drawn V) (duty : Int) : Prop := ∃ s : Nat, duty = s ∧ s ∈ d.others

/-- A transaction that the others put into a block that the node reads: no honest node made this
block by then. -/
def Planted {Tx : Type} (depth : Nat) (r : Run V B) (I : Intake V B Tx) (v : V) (s : Nat) (x : Tx) :
    Prop :=
  ∃ b ≤ r.tip v s, r.height b + depth ≤ r.height (r.tip v s) ∧ x ∈ I.txs b ∧
    ∀ t ≤ s, ∀ u, (u, b) ∉ r.made t

/-- The latency is `i + 1` slots. `GoesOn` and `LiveAgain` add one message delay, in which the
transaction reaches the makers, so a transaction is in within `i + 2` slots.

After a disturbance the honest blocks first have to outrun the chains that the others hold back.
Each of these has at most one block for each slot until `g`. So **the time to recover grows with
`g`**: it is `i + 1` slots for each slot until `g`, and one more. This is not tight. -/
def pace : Pace Nat := ⟨fun i => i + 1, fun i g => (g + 1) * (i + 1) + 1, 0⟩

/-- Below a block there are finitely many blocks, and they are on one chain. -/
structure Tree (B : Type) [PartialOrder B] : Prop where
  chain : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  finite : ∀ b : B, {a | a < b}.Finite

/-- An infinite chain of blocks from genesis on. -/
def Endless (f : Nat → B) : Prop := f 0 = ⊥ ∧ ∀ n, f n ⋖ f (n + 1)

/-- **The claim**, for `depth ≥ 1`. The available ledger goes on with whoever is awake, it recovers
from any disturbance, and what was read long enough before an outage lasts through it. What a node
reads users gave to a node before, or the others put it in. The situations may end earlier, and a
healthy run may start later. Nothing is said about finality.

The situations occur for at least two nodes, a transaction, and blocks that form a tree, each with
finitely many below it (`Tree`), with an infinite chain from genesis (`Endless`). They occur at
every pace above `2 * depth`, and from every time, after a disturbance until then. No sleepy run is
lucky at any other pace: nobody can make a block in slot 0, so the `i + 1` slots from there have at
most `i` lone blocks.

At the paces `2 * depth + 1` and `2 * depth + 2` the others can have no slot in a lucky stretch, and
for a `depth` of 3 or less they can have none at all. In all other cases the situations also occur
in runs in which the others have a slot.

Read it for blocks with many children each. If all blocks are on one chain, no two conflict, and
safety says nothing about conflicts. -/
def Claim (V B Tx : Type) [PartialOrder B] [OrderBot B] (depth : Nat) : Prop :=
  let S := system V B Tx depth
  let sleepy := fun r => Sleepy depth r.1 r.2
  let healthy := fun r => Healthy depth r.1 r.2
  let outage := fun r => Outage depth r.1 r.2
  1 ≤ depth → S.Serves .available ∧ (∀ r, S.Rules r → (S.shown r).Sound) ∧
    S.EndsEarlier sleepy ∧ S.StartsLater healthy ∧ (∀ g, S.EndsEarlier (healthy · g ·)) ∧
    (∀ T b₀ b₁, S.EndsEarlier (outage · T b₀ b₁ ·)) ∧
    S.Always .available (GoesOn sleepy (Lucky depth) pace) ∧
    S.Always .available (SafeAgain healthy (Lucky depth) pace) ∧
    S.Always .available (LiveAgain healthy (Lucky depth) pace) ∧
    S.Always .available (Lasts .available outage 0) ∧
    S.Always .available (fun r f => (S.shown r).NoneInvented (Planted depth r.1 r.2) f) ∧
    (∀ i, 2 * depth < i → GoesOn.Occurs S sleepy (Lucky depth) pace .available i) ∧
    (∀ i g, 2 * depth < i → 0 ≤ g →
      LiveAgain.Occurs S healthy (Lucky depth) pace .available i g) ∧
    (∀ i, 4 ≤ depth → 2 * depth + 3 ≤ i →
      GoesOn.OccursPast S sleepy (Lucky depth) pace Missed .available i) ∧
    (∀ i g, 4 ≤ depth → 2 * depth + 3 ≤ i → 0 ≤ g →
      LiveAgain.OccursPast S healthy (Lucky depth) pace Missed .available i g) ∧
    Lasts.Occurs S outage 0 .available

end Consensus.Layers.LongestChain
end
