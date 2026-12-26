module
public import ConsensusLeanTest.Layers.Steps.Generic.Correct

@[expose] public section

/-! # One step from a simple level to a more detailed one

A `Step` reads a run of the simple system `A` off every run of the detailed system `D`. It says what
has to be shown so that guarantees of `A` hold for `D`. The two may count time differently, list
different items, and compare ledgers of different types.

What carries over, and what it costs, is in `StepProof`:
* safety and what is kept need `Reads`: each detailed read is a simple read;
* **liveness needs one thing more**, `Deadlines`: whatever is offered in detail is offered in the
  simple run, early enough that its deadline there is not later. -/

namespace Consensus.Layers.Steps

variable {V L L' Item Item' : Type}

/-- **Each detailed read is a simple read.** `at'` finds the simple moment of a detailed one, and
`ledger` the detailed ledger of a simple one. `from'` and `t₀` are the times from which the detailed
and the simple guarantee hold. -/
structure Reads (d : Shown V L' Item') (a : Shown V L Item) (at' : Nat → Nat) (ledger : L → L')
    (f' : V → Nat → L') (f : V → Nat → L) (from' t₀ : Int) : Prop where
  read : ∀ v i, d.occurs i → from' ≤ d.time i → d.ready v (d.time i) → f' v i = ledger (f v (at' i))
  below : ∀ x y, a.ledgers.below x y → d.ledgers.below (ledger x) (ledger y)
  mono : ∀ i j, i ≤ j → at' i ≤ at' j
  occurs : ∀ i, d.occurs i → from' ≤ d.time i → a.occurs (at' i) ∧ t₀ ≤ a.time (at' i)
  ready : ∀ v i, d.occurs i → from' ≤ d.time i → d.ready v (d.time i) → a.ready v (a.time (at' i))

/-- **Deadlines still fit.** `on x y`: a simple ledger that lists `y` gives a detailed one that lists
`x`. For example, `y` is a block and `x` a transaction in it. -/
structure Deadlines (d : Shown V L' Item') (a : Shown V L Item) (ledger : L → L')
    (f' : V → Nat → L') (f : V → Nat → L) (from' D' t₀ D : Int) : Prop where
  offered : ∀ x t t', d.offered x t → max t from' + D' ≤ t' → d.lasts t' → ∀ v, d.ready v t' →
    ∃ y u u', a.offered y u ∧ max u t₀ + D ≤ u' ∧ a.lasts u' ∧ a.ready v u' ∧
      f' v (d.last t') = ledger (f v (a.last u')) ∧
      ∀ l, a.ledgers.lists l y → d.ledgers.lists (ledger l) x

/-- **A step between systems**, for one ledger: runs, and what they show. -/
structure Step (D : System V L' Item') (A : System V L Item) where
  /-- The simple run in a detailed one. -/
  run : D.Run → A.Run
  rules : ∀ r, D.Rules r → D.broken r ∨ A.Rules (run r) ∧ ¬ A.broken (run r)

end Consensus.Layers.Steps
end
