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
no votes, no committees and no quorums. Safety rests on a condition on who was drawn.

Left out: what a block may hold. The run gives each node the transactions that it wants in, and
every honest block has them; so nothing is said about repeated or invented transactions. -/

namespace Consensus.Layers.LongestChain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The draw of a run**: the honest and awake validators with the right to each slot, and the
number of rights of the others. One right can give several blocks. -/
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
  /-- Heights count the blocks below, and slots increase along a chain. -/
  height : ∀ b, r.height b = {a | a < b}.ncard ∧ {a | a < b}.Finite
  slots : ∀ a b, a < b → r.slot a < r.slot b
  /-- Nobody knows a block before its slot. -/
  past : ∀ s v, ∀ b ∈ r.known v s, b = ⊥ ∨ r.slot b < s
  /-- **The longest chain.** -/
  longest : ∀ s, ∀ v ∈ r.awake s, r.tip v s ∈ r.known v s ∧
    ∀ b ∈ r.known v s, r.height b ≤ r.height (r.tip v s)
  keeps : ∀ s, ∀ v ∈ r.awake (s + 1), v ∈ r.awake s → r.known v s ⊆ r.known v (s + 1)
  /-- A node changes only to a longer chain. -/
  stays : ∀ s, ∀ v ∈ r.awake s, v ∈ r.awake (s + 1) → r.height (r.tip v (s + 1)) =
    r.height (r.tip v s) → r.tip v (s + 1) = r.tip v s
  /-- **Making a block**: who has the right makes one block, on the tip. -/
  makes : ∀ s, ∀ v ∈ r.makers s, v ∈ r.awake s ∧ ∃ b, ∀ b', (v, b') ∈ r.made s ↔ b' = b
  builds : ∀ s v b, (v, b) ∈ r.made s → v ∈ r.makers s ∧ r.slot b = s ∧ r.tip v s ⋖ b
  /-- Every other block of a slot uses one of the others' rights to it. The same right may be used
  on two chains. -/
  rights : ∀ s b, r.slot b = s → 1 ≤ s → (∃ v, (v, b) ∈ r.made s) ∨ 0 < r.others s

/-- The slots from `a` to `b` with one right only, of an honest and awake validator. -/
noncomputable def lone (d : Drawn V) (a b : Nat) : Nat :=
  {s | a ≤ s ∧ s ≤ b ∧ (d.makers s).ncard = 1 ∧ d.others s = 0}.ncard

/-- The rights of the others in the slots from `a` to `b`. -/
def rights (d : Drawn V) (a b : Nat) : Nat := ∑ s ∈ Finset.Icc a b, d.others s

/-- **The named condition for safety.** What an honest and awake node knows or makes in a slot,
every node that is awake in a later slot knows then. The next slot alone is not enough: a node that
sleeps through one slot could otherwise wake up knowing only genesis.
And whenever at least `depth` blocks can be made in a stretch of slots, the slots with a lone honest
block are more than twice the others' rights. Twice, because one right can serve two chains: with a
lone honest block in two of every three slots, and the others in the third, two chains can grow
side by side for ever. -/
def Sleepy (depth : Nat) (r : Run V B) : Prop :=
  (∀ s t, s < t → ∀ v ∈ r.awake s, ∀ u ∈ r.awake t,
    r.known v s ⊆ r.known u t ∧ ∀ b, (v, b) ∈ r.made s → b ∈ r.known u t) ∧
  ∀ a b, depth ≤ {s | a ≤ s ∧ s ≤ b ∧ (r.makers s).Nonempty}.ncard + rights r.toDrawn a b →
    2 * rights r.toDrawn a b < lone r.toDrawn a b

/-- **The system.** A ledger is the set of the blocks that are `depth` below the tip. What has to
get in is any block that honest nodes keep building on: here, transactions `Tx` that every honest
block after their arrival contains. -/
def system (V B Tx : Type) [PartialOrder B] [OrderBot B] (txs : B → Set Tx) (depth : Nat) :
    System V (Set B) Tx where
  Run := { p : Run V B × (V → Nat → Set Tx) //
    ∀ s v b, (v, b) ∈ p.1.made s → ∀ x ∈ p.2 v s, ∃ a ≤ b, x ∈ txs a }
  Rules r := Follows r.1.1
  broken _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ b ∈ l, x ∈ txs b, fun _ => True⟩
      occurs := fun _ => True
      time := fun s => s
      lasts := fun _ => True
      last := Int.toNat
      delay := 1
      honest := fun v t => v ∈ r.1.1.awake t.toNat
      ready := fun v t => v ∈ r.1.1.awake t.toNat
      offered := fun x t => 0 ≤ t ∧ ∀ s, t.toNat ≤ s → ∀ v ∈ r.1.1.awake s, x ∈ r.1.2 v s }
  read := fun
    | .available => some fun r v s =>
        {b | b ≤ r.1.1.tip v s ∧ r.1.1.height b + depth ≤ r.1.1.height (r.1.1.tip v s)}
    | _ => none
  Draw := Drawn V
  draw r := r.1.1.toDrawn

/-- In any `i + 1` slots in a row the lone honest blocks are `2 · depth` more than twice the others'
rights. -/
def Lucky {Tx : Type} {txs : B → Set Tx} (depth : Nat) : Luck (system V B Tx txs depth) Nat :=
  fun d i _ _ => ∀ a, 2 * rights d a (a + i) + 2 * depth < lone d a (a + i)

/-- A transaction is in within `i + 1` slots. -/
def pace : Pace Nat := ⟨fun i => i + 1, fun _ => 0, 0⟩

/-- **The claim**, for `depth ≥ 1`. Nothing is said about recovery, an outage or finality. The
situation occurs at every pace above `2 * depth`. No run is lucky at any other pace: nobody can make
a block in slot 0, so the `i + 1` slots from there have at most `i` lone blocks. -/
def Claim (V B Tx : Type) [PartialOrder B] [OrderBot B] (txs : B → Set Tx) (depth : Nat) : Prop :=
  1 ≤ depth → (system V B Tx txs depth).Promises .available
      (GoesOn (fun r => Sleepy depth r.1.1) (Lucky depth) pace) ∧
    ∀ i, 2 * depth < i →
      GoesOn.Occurs (system V B Tx txs depth) (fun r => Sleepy depth r.1.1) (Lucky depth) pace i

end Consensus.Layers.LongestChain
end
