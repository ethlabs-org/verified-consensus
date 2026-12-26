module
public import ConsensusLeanTest.Layers.Generic.Correct

@[expose] public section

/-! # One step from a simple level to a more detailed one

A `Step` reads a run of the simple system `A` off every run of the detailed system `D`. The two may
count time differently, list different items, and compare ledgers of different types. Each structure
below says what has to be shown so that one kind of guarantee carries over, and `StepProof` proves
that it is enough:

| Guarantee | Needs | Theorem |
| --- | --- | --- |
| safe, never rolled back, nested | `Reads`: each detailed read is a simple read | `Reads.safe`, … |
| accountable | `Reads`, and the evidence the way back | `Reads.accountable` |
| live | `Deadlines`: what is offered in detail is offered in time | `Deadlines.live` |
| lasts through an outage | `Spans`: the moments before and after it | `Spans.kept` |

Besides, the situation of the detailed run must be one of the simple run (`Step.carries`). -/

namespace Consensus.Layers

variable {V L L' Item Item' : Type}

/-- **Each detailed read is a simple read**, for the readers `R'` and `R`. `at'` finds the simple
moment of a detailed one, and `ledger` the detailed ledger of a simple one. The detailed guarantee
holds from `from'` until `t'`, and the simple one from `t₀` until `t`. -/
structure Reads (d : Shown V L' Item') (a : Shown V L Item) (R' R : V → Int → Prop)
    (at' : Nat → Nat) (ledger : L → L') (f' : V → Nat → L') (f : V → Nat → L)
    (from' t' t₀ t : Int) : Prop where
  read : ∀ v i, d.Within from' t' i → R' v (d.time i) → f' v i = ledger (f v (at' i))
  below : ∀ x y, a.ledgers.below x y → d.ledgers.below (ledger x) (ledger y)
  proper : ∀ x, a.ledgers.proper x → d.ledgers.proper (ledger x)
  mono : ∀ i j, i ≤ j → at' i ≤ at' j
  within : ∀ i, d.Within from' t' i → a.Within t₀ t (at' i)
  reader : ∀ v i, d.Within from' t' i → R' v (d.time i) → R v (a.time (at' i))

/-- **Deadlines still fit.** For example, `y` is a block and `x` a transaction in it. If things go
`well'` in the detailed run until the item is due, they go `well` in the simple one until the
deadline there. -/
structure Deadlines (d : Shown V L' Item') (a : Shown V L Item) (ledger : L → L')
    (f' : V → Nat → L') (f : V → Nat → L) (from' t' D' t₀ t D : Int) (well' well : Int → Prop) :
    Prop where
  offered : ∀ x b c', d.offered x b → max b from' + D' ≤ c' → c' ≤ t' → well' c' →
    ∀ v, d.ready v c' →
    ∃ y u c, a.offered y u ∧ max u t₀ + D ≤ c ∧ c ≤ t ∧ well c ∧ a.ready v c ∧
      f' v (d.last c') = ledger (f v (a.last c)) ∧
      ∀ l, a.ledgers.lists l y → d.ledgers.lists (ledger l) x

/-- **The times around an outage still fit.** What is read in detail at `T'` is read in the simple
run at `T`, and each read between `from'` and `t'` is a simple read between `t₀` and `t`. `f` is the
ledger read before the outage and `g` the one read after it. The detailed ledger may have less
before, and more after. -/
structure Spans (d : Shown V L' Item') (a : Shown V L Item) (ledger : L → L')
    (f' g' : V → Nat → L') (f g : V → Nat → L) (T' from' t' T t₀ t : Int) : Prop where
  trans : ∀ x y z, d.ledgers.below x y → d.ledgers.below y z → d.ledgers.below x z
  below : ∀ x y, a.ledgers.below x y → d.ledgers.below (ledger x) (ledger y)
  source : ∀ v, d.ready v T' → a.ready v T ∧ d.ledgers.below (f' v (d.last T'))
    (ledger (f v (a.last T)))
  target : ∀ c', from' ≤ c' → c' ≤ t' → ∀ u, d.ready u c' → ∃ c, t₀ ≤ c ∧ c ≤ t ∧
    a.ready u c ∧ d.ledgers.below (ledger (g u (a.last c))) (g' u (d.last c'))

/-- **A step between systems.** -/
structure Step (D : System V L' Item') (A : System V L Item) where
  /-- The simple run in a detailed one, as far as this one goes until a time. After a signature was
  forged the detailed run may look like no simple one. -/
  run : D.Run → Int → A.Run
  /-- The simple run follows its rules, if cryptography holds in the detailed one until then. -/
  rules : ∀ r t, D.Rules r → ¬ D.broken r t → A.Rules (run r t)

/-- The simple runs follow their rules on every run, also if signatures are forged. What a protocol
guarantees on every run carries over only then. -/
def Step.OnEveryRun {D : System V L' Item'} {A : System V L Item} (T : Step D A) : Prop :=
  ∀ r t, D.Rules r → A.Rules (T.run r t)

end Consensus.Layers
end
