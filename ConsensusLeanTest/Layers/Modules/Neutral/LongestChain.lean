module
public import ConsensusLeanTest.Layers.Modules.Generic.Claims
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-! # A longest-chain protocol

An available output only. Who may propose in a slot is drawn at random: nobody, one node or several.
A node extends the longest chain that it knows, and confirms what is `k` blocks deep in it. Safety
needs luck in the draw, which is a named condition on the run. -/

namespace Consensus.Layers.Modules.LongestChain

variable {V B X : Type} [PartialOrder B] [OrderBot B]

structure Run (V B : Type) where
  /-- The honest nodes awake in the slot. -/
  awake : Nat → Set V
  /-- The awake honest nodes that may propose in the slot, and whether a faulty one may. -/
  makers : Nat → Set V
  evil : Set Nat
  /-- The end of the longest chain that a node knows at the start of a slot. -/
  tip : Nat → V → B
  /-- The block that a maker proposes. -/
  made : Nat → V → B
  /-- The number of blocks below a block, and its slot. -/
  height : B → Nat
  slot : B → Nat

namespace Run

variable (r : Run V B) (k : Nat)

/-- **The rules**, with a network that delivers before the next slot. A block contains the
transactions `txs`, and in slot `s` all awake nodes know the transactions `known s`. -/
structure Follows (txs : B → Set X) (known : Nat → Set X) : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → OneChain a b
  higher : ∀ a b, a < b → r.height a < r.height b ∧ r.slot a < r.slot b ∧ txs a ⊆ txs b
  makers : ∀ s, r.makers s ⊆ r.awake s
  /-- A maker adds one block with all transactions that it knows. -/
  makes : ∀ s, ∀ v ∈ r.makers s, r.tip s v < r.made s v ∧ r.slot (r.made s v) = s ∧
    r.height (r.made s v) = r.height (r.tip s v) + 1 ∧ known s ⊆ txs (r.made s v)
  /-- Every block that a node knows was made by a maker, or in a slot of a faulty node. -/
  genuine : ∀ s, ∀ v ∈ r.awake s, ∀ b ≤ r.tip s v, b ≠ ⊥ →
    r.slot b < s ∧ ((∃ u ∈ r.makers (r.slot b), r.made (r.slot b) u = b) ∨ r.slot b ∈ r.evil)
  /-- Tips are as high as all honest blocks and tips of earlier slots. -/
  longest : ∀ s, ∀ v ∈ r.awake s, ∀ s' < s, (∀ u ∈ r.awake s', r.height (r.tip s' u) ≤
    r.height (r.tip s v)) ∧ ∀ u ∈ r.makers s', r.height (r.made s' u) ≤ r.height (r.tip s v)
  remembers : ∀ s s', s ≤ s' → known s ⊆ known s'

/-- Slots with one honest maker and no faulty one. -/
def lone : Set Nat := {s | s ∉ r.evil ∧ ∃ v, r.makers s = {v}}

/-- **Luck**: in every stretch of slots in which `k` slots have a faulty maker or are lone, the lone
ones are more than twice as many. A faulty maker can add a block to each of two chains in one slot,
so more lone slots than faulty ones would not be enough. It speaks of the draw only. -/
def Lucky : Prop := ∀ a b, k ≤ ((r.evil ∪ r.lone) ∩ Set.Ico a b).ncard →
  2 * (r.evil ∩ Set.Ico a b).ncard < (r.lone ∩ Set.Ico a b).ncard

/-- **The output**: what is `k` blocks deep. -/
def Confirms (v : V) (s : Nat) (x : B) : Prop :=
  x = ⊥ ∨ x ≤ r.tip s v ∧ r.height x + k ≤ r.height (r.tip s v)

end Run

/-- What users see: an available output only. -/
def system (txs : B → Set X) (known : Nat → Set X) (k : Nat) : System V Nat B X where
  Run := {r : Run V B // r.Follows txs known}
  out
    | .available => some fun r => r.1.Confirms k
    | _ => none
  has b x := x ∈ txs b

/-- **The terms**: with luck, reads by awake honest nodes agree and stay, and a transaction is
confirmed after `2 * k + 2` lone slots. -/
def terms (txs : B → Set X) (known : Nat → Set X) (k : Nat) :
    Terms (system (V := V) txs known k) where
  honest r v s := v ∈ r.1.awake s
  agree _ r v s w s' := r.1.Lucky k ∧ v ∈ r.1.awake s ∧ w ∈ r.1.awake s'
  keep _ r v s w s' := r.1.Lucky k ∧ v ∈ r.1.awake s ∧ w ∈ r.1.awake s' ∧ s < s'
  survive _ _ _ _ _ := False
  due _ r x v t := r.1.Lucky k ∧ v ∈ r.1.awake t ∧
    ∃ s, x ∈ known s ∧ 2 * k + 2 ≤ (r.1.lone ∩ Set.Ico s t).ncard

/-- The claims. -/
def Claims : Prop := ∀ (V B X : Type) [Finite V] [PartialOrder B] [OrderBot B] (txs : B → Set X)
  (known : Nat → Set X) (k : Nat), 1 ≤ k → Meets (system (V := V) txs known k) (terms txs known k)

end Consensus.Layers.Modules.LongestChain
end
