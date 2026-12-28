module
public import ConsensusLean.Init

@[expose] public section

/-! # What users see, and what they want

**Not certified**: what we certify is in `Challenge.lean` (`layers/DESIGN.md`).

Users read ledgers. This file says what a run looks like to them and lists the guarantees that a
ledger can have. It knows nothing of messages, clocks, keys, leaders or votes. -/

namespace Consensus.Layers

/-- The three ledgers that a protocol may serve. *Final* never rolls back, *stable* lasts through
an outage, and *available* goes on with whoever is awake. -/
inductive Service | final | stable | available
  deriving DecidableEq

/-- How ledgers of type `L` are compared, and what they list. For lists of transactions, `below` is
"is a prefix of". -/
structure Ledgers (L Item : Type) where
  below : L → L → Prop
  lists : L → Item → Prop
  /-- The ledger is one ledger: a list without repeats, or blocks that lie on one chain. -/
  proper : L → Prop

/-- One of two ledgers continues the other. -/
def Ledgers.Agree {L Item : Type} (K : Ledgers L Item) (a b : L) : Prop := K.below a b ∨ K.below b a

/-- **What users see of a run**, besides the ledgers. It is a sequence of moments, each at a
time. -/
structure Shown (V L Item : Type) where
  ledgers : Ledgers L Item
  /-- The run has this moment. -/
  occurs : Nat → Prop
  time : Nat → Int
  /-- The last moment up to a time. -/
  last : Int → Nat
  /-- One message delay. -/
  delay : Int
  honest : V → Int → Prop
  /-- Honest, and awake for long enough to have caught up. -/
  ready : V → Int → Prop
  /-- An honest and awake node was asked by this time to get the item in. -/
  offered : Item → Int → Prop

namespace Shown

variable {V L Item : Type} (w : Shown V L Item)

/-- **What users see fits together**: whoever is ready at a time is honest then, and `last` is the
last moment up to this time. Each protocol claims it, so a reader need not check it. -/
structure Sound : Prop where
  honest : ∀ v t, w.ready v t → w.honest v t
  last : ∀ v t, 0 ≤ t → w.ready v t →
    w.occurs (w.last t) ∧ w.time (w.last t) ≤ t ∧ ∀ i, w.occurs i → w.time i ≤ t → i ≤ w.last t

/-- The moment `i` lies between the times `a` and `b`. -/
def Within (a b : Int) (i : Nat) : Prop := w.occurs i ∧ a ≤ w.time i ∧ w.time i ≤ b

/-- No two reads by readers `R` between `t₀` and `t` conflict. -/
def AgreeAmong (R : V → Int → Prop) (f : V → Nat → L) (t₀ t : Int) : Prop :=
  ∀ u v i j, w.Within t₀ t i → w.Within t₀ t j → R u (w.time i) → R v (w.time j) →
    w.ledgers.Agree (f u i) (f v j)

/-- What a reader `R` reads between `t₀` and `t` only grows. -/
def GrowsAmong (R : V → Int → Prop) (f : V → Nat → L) (t₀ t : Int) : Prop :=
  ∀ v i j, w.Within t₀ t i → i ≤ j → w.Within t₀ t j → R v (w.time i) → R v (w.time j) →
    w.ledgers.below (f v i) (f v j)

/-- What a reader `R` reads between `t₀` and `t` is one ledger. -/
def ProperAmong (R : V → Int → Prop) (f : V → Nat → L) (t₀ t : Int) : Prop :=
  ∀ v i, w.Within t₀ t i → R v (w.time i) → w.ledgers.proper (f v i)

/-- **Safe from `t₀` until `t`**: ready readers agree, nothing that they read is taken back, and
each reads one ledger. -/
structure Safe (f : V → Nat → L) (t₀ t : Int) : Prop where
  agree : w.AgreeAmong w.ready f t₀ t
  grows : w.GrowsAmong w.ready f t₀ t
  proper : w.ProperAmong w.ready f t₀ t

/-- **Live from `t₀` until `t` with latency `D`, as long as things go `well`**: an item is in every
ready reader's ledger `D` after it was offered, or after `t₀` if that is later. Things have to go
well until the moment of the read, and no longer. -/
def Live (f : V → Nat → L) (t₀ t D : Int) (well : Int → Prop) : Prop :=
  ∀ x a t', w.offered x a → max a t₀ + D ≤ t' → t' ≤ t → well t' → ∀ v, w.ready v t' →
    w.ledgers.lists (f v (w.last t')) x

/-- **Nothing is invented**: an honest node reads no item but those that were offered before, and
those that a faulty node `planted`. -/
def NoneInvented (planted : V → Nat → Item → Prop) (f : V → Nat → L) : Prop :=
  ∀ v i, w.occurs i → w.honest v (w.time i) → ∀ x, w.ledgers.lists (f v i) x →
    w.offered x (w.time i) ∨ planted v i x

/-- **Kept**: whatever a ready node reads in `f` at time `T`, every ready node has in `g` between
`t₀` and `t`. -/
def Kept (f g : V → Nat → L) (T t₀ t : Int) : Prop :=
  ∀ v, w.ready v T → ∀ t', t₀ ≤ t' → t' ≤ t → ∀ u, w.ready u t' →
    w.ledgers.below (f v (w.last T)) (g u (w.last t'))

/-- An honest node never has more in `f` than in `g`. -/
def Nested (f g : V → Nat → L) : Prop :=
  ∀ v i, w.occurs i → w.honest v (w.time i) → w.ledgers.below (f v i) (g v i)

/-- **Accountable**: if two final reads conflict, then `Convict` holds of the two readers. It says
that what these two have seen convicts enough validators. -/
def Accountable (Convict : V → Nat → V → Nat → Prop) (f : V → Nat → L) : Prop :=
  ∀ u v i j, w.occurs i → w.occurs j → w.honest u (w.time i) → w.honest v (w.time j) →
    w.ledgers.Agree (f u i) (f v j) ∨ Convict u i v j

/-! ## What is at stake

A guarantee says something only on a run in which its premises are met. These are the premises: a
reader, an item that is owed, and enough time. -/

/-- **A new item is owed**: it was offered at `t`, and `D` later, at `t'`, a reader is ready. By `t`
some honest node had read the ledger, and no honest read had the item. -/
def Owed (f : V → Nat → L) (t D t' : Int) : Prop :=
  ∃ x v, w.offered x t ∧
    (∃ u i, w.occurs i ∧ w.time i ≤ t ∧ w.honest u (w.time i)) ∧
    (∀ u i, w.occurs i → w.time i ≤ t → w.honest u (w.time i) → ¬ w.ledgers.lists (f u i) x) ∧
    t + D ≤ t' ∧ w.ready v t'

/-- **Readers can be compared** between `t₀` and `t`: after `t₀` two of them are ready at one time,
and one of them again later. -/
def Compared (t₀ t : Int) : Prop :=
  ∃ u v a b, u ≠ v ∧ t₀ < a ∧ a < b ∧ b ≤ t ∧ w.ready u a ∧ w.ready v a ∧ w.ready u b

/-- **A read is protected**, for `Kept f g T t₀ t`: a reader is ready at `T` and reads an item that
some honest node did not read before, and a reader is ready between `t₀` and `t`. -/
def Protected (f : V → Nat → L) (T t₀ t : Int) : Prop :=
  (∃ v x, w.ready v T ∧ w.ledgers.lists (f v (w.last T)) x ∧
    ∃ u i, w.occurs i ∧ w.time i < T ∧ w.honest u (w.time i) ∧ ¬ w.ledgers.lists (f u i) x) ∧
  ∃ t' u, t₀ ≤ t' ∧ t' ≤ t ∧ w.ready u t'

end Shown

end Consensus.Layers
end
