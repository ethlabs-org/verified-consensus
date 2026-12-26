module
public import ConsensusLeanTest.Layers.Chain.Contracts
public import ConsensusLeanTest.Layers.Chain.Reading
public import ConsensusLeanTest.Layers.Framed.Level

@[expose] public section

/-! # What the chain needs of its limits, and why finality gives it

All of this is for any locks and ballot, so that other levels can use it. -/

namespace Consensus.Layers.Framed

open Chain Finality Walk

/-- **The laws of limits.** They name no finality. "Nobody holds a lock against `C`" always means
locks of earlier slots, so the laws can be used slot by slot. -/
structure Lawful {V B : Type} [PartialOrder B] [OrderBot B] (Φ : V → Nat → Limits B)
    (P : Parts V B) (r : Run V B) : Prop where
  /-- The root is part of a lock that somebody held in an earlier slot. -/
  root : ∀ v s, (Φ v s).root = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ r.locks P u t, (Φ v s).root ≤ X
  /-- A block that `v` saw a vote for, or that was at or below its root, keeps fitting its limits as
  long as nobody holds a lock against it. -/
  stays : ∀ v i s C, i < s → ((∃ x X, (x, X) ∈ r.seen v i 5 ∧ C ≤ X) ∨ C ≤ (Φ v (i + 1)).root) →
    r.Uncontested P s C → (Φ v s).Fits C
  /-- **Above all locks nothing is off limits**: if a block extends every lock of earlier slots, the
  head of a node may stop there as soon as the node saw a vote for it. -/
  free : ∀ v s C, (∀ u, ∀ t ≤ s, ∀ X ∈ r.locks P u t, X ≤ C) →
    (∃ x X, (x, X) ∈ r.seen v s 5 ∧ C ≤ X) → C ∈ (Φ v (s + 1)).stop

/-- **Finality gives the laws.** -/
def FromFinality : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
  (honest : Set V), f.Rules (twoThirds V B) → Tied f justified K P r honest →
    3 * honestᶜ.ncard < 2 * Nat.card V → Lawful (fun v s => (K v s).limits f) P r

/-- **The root is in reach**: there is a way from it to a block where the head may stop, if fewer
than a third of the validators committed the offence. Else two finalized blocks could rule each
other out. -/
def RootInReach : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
  (honest : Set V), f.Rules (twoThirds V B) → Tied f justified K P r honest →
    3 * {v | f.Offends v}.ncard < Nat.card V → ∀ v s, (K v s).root ∈ ((K v s).limits f).cross

/-- **Counting inside limits has a reading**, if the limits are lawful. Its floor is the root, and a
block is clear if no earlier lock is against it. -/
def FramedReads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (Φ : V → Nat → Limits B) (locks : V → (Nat → Note V B) → Nat → Set B)
  (b : Ballot V B) (r : Run V B), let P : Parts V B := ⟨byWalkIn size rank Φ, locks, b⟩
    Counts size → Tree B → (∀ v s, (Φ v s).cross.Finite) → r.Follows P → Lawful Φ P r →
      ∃ q : r.Reading P, q.floor = (fun v s => (Φ v s).root) ∧ q.clear = r.Uncontested P

/-- **Heads agree in a good slot in which all earlier locks are followed.** The limits of the nodes
may differ. But some block with a majority extends all earlier locks, and from there on they do not
matter. -/
def FramedAgree : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (rank : B → Nat) (Φ : V → Nat → Limits B)
  (locks : V → (Nat → Note V B) → Nat → Set B) (b : Ballot V B) (r : Run V B),
    let P : Parts V B := ⟨byWalkIn size rank Φ, locks, b⟩
    Counts size → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → (∀ v s, (Φ v s).cross.Finite) →
      r.Follows P → Lawful Φ P r → ∀ q : r.Reading P, q.floor = (fun v s => (Φ v s).root) →
        q.clear = r.Uncontested P → ∀ s, r.Good size s → r.LocksFollowed P s → q.HeadsAgree s

/-- **There is a head, where it may stop**, for any locks that fit the limits and are on one
chain. -/
def FramedHeads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (L : Limits B) (locks : Set B) (s : Nat) (votes : Votes V B), rank.Injective →
    L.cross.Finite → L.root ∈ L.cross → locks.Finite → (∀ X ∈ locks, L.Fits X) →
      (∀ X ∈ locks, ∀ Y ∈ locks, OneChain X Y) →
        (∃ H, (byScore size rank L.cross L.stop s votes).IsEnd (insert L.root locks) H) ∧
          ∀ H, (byScore size rank L.cross L.stop s votes).IsEnd (insert L.root locks) H → H ∈ L.stop

end Consensus.Layers.Framed
end
