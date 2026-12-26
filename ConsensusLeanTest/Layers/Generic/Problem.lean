module
public import ConsensusLean.Init

@[expose] public section

/-! # What users see, and what they want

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
  /-- No item is listed twice. -/
  distinct : L → Prop

/-- One of two ledgers continues the other. -/
def Ledgers.Agree {L Item : Type} (K : Ledgers L Item) (a b : L) : Prop := K.below a b ∨ K.below b a

/-- **What users see of a run**, besides the ledgers. It is a sequence of moments, each at a
time. -/
structure Shown (V L Item : Type) where
  ledgers : Ledgers L Item
  /-- The run has this moment. -/
  occurs : Nat → Prop
  time : Nat → Int
  /-- The run goes on until this time at least. -/
  lasts : Int → Prop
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

/-- No two reads by readers `R` from time `t₀` on conflict. -/
def AgreeAmong (R : V → Int → Prop) (f : V → Nat → L) (t₀ : Int) : Prop :=
  ∀ u v i j, w.occurs i → t₀ ≤ w.time i → w.occurs j → t₀ ≤ w.time j →
    R u (w.time i) → R v (w.time j) → w.ledgers.Agree (f u i) (f v j)

/-- What a reader `R` reads from `t₀` on only grows. -/
def GrowsAmong (R : V → Int → Prop) (f : V → Nat → L) (t₀ : Int) : Prop :=
  ∀ v i j, w.occurs i → t₀ ≤ w.time i → i ≤ j → w.occurs j → t₀ ≤ w.time j →
    R v (w.time i) → R v (w.time j) → w.ledgers.below (f v i) (f v j)

/-- **Safe from `t₀`**: ready readers agree, and nothing that they read is taken back. -/
def Safe (f : V → Nat → L) (t₀ : Int) : Prop :=
  w.AgreeAmong w.ready f t₀ ∧ w.GrowsAmong w.ready f t₀

/-- **Live from `t₀` with latency `D`**: an item is in every ready reader's ledger `D` after it was
offered, or after `t₀` if that is later. -/
def Live (f : V → Nat → L) (t₀ D : Int) : Prop :=
  ∀ x t t', w.offered x t → max t t₀ + D ≤ t' → w.lasts t' → ∀ v, w.ready v t' →
    w.ledgers.lists (f v (w.last t')) x

/-- **Kept**: whatever a ready node reads in `f` at time `T`, every ready node has in `g` from `t₀`
on. -/
def Kept (f g : V → Nat → L) (T t₀ : Int) : Prop :=
  ∀ v, w.ready v T → ∀ t, t₀ ≤ t → w.lasts t → ∀ u, w.ready u t →
    w.ledgers.below (f v (w.last T)) (g u (w.last t))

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

/-- **An item is owed**, for `Live f t₀ D`: it was offered, and a reader is ready when it is due. -/
def Owed (t₀ D : Int) : Prop :=
  ∃ x t t' v, w.offered x t ∧ max t t₀ + D ≤ t' ∧ w.lasts t' ∧ w.ready v t'

/-- **Readers can be compared**, for `Safe f t₀`: after `t₀` two of them are ready at one time, and
one of them again later. -/
def Compared (t₀ : Int) : Prop :=
  ∃ u v t t', u ≠ v ∧ t₀ < t ∧ t < t' ∧ w.lasts t' ∧ w.ready u t ∧ w.ready v t ∧ w.ready u t'

/-- **A read is protected**, for `Kept f g T t₀`: a reader is ready at `T`, and one from `t₀` on. -/
def Protected (T t₀ : Int) : Prop :=
  (∃ v, w.ready v T) ∧ ∃ t u, t₀ ≤ t ∧ w.lasts t ∧ w.ready u t

end Shown

end Consensus.Layers
end
