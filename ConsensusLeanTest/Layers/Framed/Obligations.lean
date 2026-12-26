module
public import ConsensusLeanTest.Layers.Chain.Laws
public import ConsensusLeanTest.Layers.Framed.Level

@[expose] public section

/-! # What the chain needs of its limits, and why finality gives it

All of this is for any locks and ballot, so that other levels can use it.

**Why a late block cannot push a voter off the confirmed chain.** The head may stop at a block whose
height is at most one below the greatest known height, and at that height only if it extends the
justified block. Say that a block which comes between the freeze and the vote raises the greatest
height.
* Its chain left the height before with two thirds of the votes for some block `T`. One of these
votes is honest.
* It was cast for a block below a lock. A voter voted for a block above that lock
(`Run.Fair.voted`).
* This voter had passed its block on before it voted. So the block is at every voter before the
freeze, and `T` with it (`Run.Good.earlier`).
* No lock is against the confirmed block, so `T` extends it. The head may stop at `T`, or at the
justified block of the same height, for which all of this holds too.

So the vote domain still has a place above the confirmed block where the head may stop. Nothing is
asked of those who voted for finality: they need not pass any block on. -/

namespace Consensus.Layers.Framed

open Chain Finality

/-- **The laws of limits.** They name no finality. "Nobody holds a lock against `C`" always means
locks of slots before `s`, and the laws then hold until the votes of slot `s` are there, 2 delays
after its start. So they can be used slot by slot. -/
structure Lawful {V B : Type} [PartialOrder B] [OrderBot B] (Φ : V → Nat → Limits B)
    (P : Parts V B) (r : Run V B) : Prop where
  /-- The root is part of a lock that somebody held in an earlier slot. -/
  root : ∀ v s, (Φ v (4 * s + 2)).root = ⊥ ∨
    ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, (Φ v (4 * s + 2)).root ≤ X
  /-- A block that `v` had, or that was at or below its root, keeps fitting its limits as long as
  nobody holds a lock against it. **It fits them also among the blocks of some `D` only**, if it is
  in `D` with all blocks below it, and so is every lock of earlier slots that the root allows. -/
  stays : ∀ v s, ∀ t' ≤ 4 * s + 2, ∀ t ≤ t', ∀ C, C ∈ r.has v t ∨ C ≤ (Φ v t).root →
    r.Uncontested P s C → ∀ D : Set B, (∀ b ∈ D, ∀ a ≤ b, a ∈ D) → C ∈ D →
      (∀ u, ∀ t < s, ∀ X ∈ P.holds r u t, (Φ v t').root ≤ X → X ∈ D) →
        ((Φ v t').inside D).Fits C
  /-- **Above all locks nothing is off limits**: if a block extends every lock of earlier slots, the
  head of a node may stop there as soon as the node has it. -/
  free : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ C ∈ r.has v t, (∀ u, ∀ i < s, ∀ X ∈ P.holds r u i, X ≤ C) →
    C ∈ (Φ v t).stop

/-- **What a vote domain must have**: the blocks from before the freeze, those up to a proposal, and
with each block all below. -/
structure Domain {V B : Type} [PartialOrder B] (r : Run V B) (dom : V → Nat → Set B) : Prop where
  frozen : ∀ v s, r.has v (4 * s + 3) ⊆ dom v s
  proposed : ∀ v s, ∀ Q ∈ r.received (s + 1) v, ∀ C ≤ Q.block, C ∈ dom v s
  below : ∀ v s, ∀ b ∈ dom v s, ∀ a ≤ b, a ∈ dom v s

/-- Today's domain has it, and so have all blocks. -/
def Domains : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B) (r : Run V B),
  r.Follows P → Knows r.has → Domain r r.domain ∧ Domain r fun _ _ => Set.univ

/-- **Finality gives the laws**, whatever is `enough`, if no votes are enough without an honest one.
No rule about when signers had a block is needed: whatever an honest validator signs lies below a
lock. -/
def FromEnough : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
  (honest : Set V) (enough : B → Set V → Prop), f.Rules enough →
    Tied f justified K (P.locked r) r honest enough →
      (∀ T S, enough T S → (S ∩ honest).Nonempty) → (∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t') →
        (∀ v, P.holds r v 0 ⊆ {⊥}) → Lawful (fun v t => (K v t).limits f) P r

/-- The same with two thirds by number. -/
def FromFinality : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (P : Parts V B) (r : Run V B)
  (honest : Set V), f.Rules (twoThirds V B) → Tied f justified K (P.locked r) r honest →
    3 * honestᶜ.ncard < 2 * Nat.card V → (∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t') →
      (∀ v, P.holds r v 0 ⊆ {⊥}) → Lawful (fun v t => (K v t).limits f) P r

/-- **The root is in reach**: there is a way from it to a block where the head may stop, if no chain
leaves a height with another block than the one that is finalized there. Else two finalized blocks
could rule each other out. -/
def RootStays : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (locked : V → Nat → B → Prop)
  (r : Run V B) (honest : Set V) (enough : B → Set V → Prop), f.Rules enough →
    Tied f justified K locked r honest enough →
      (∀ b b' h T T', f.final b = some (h, T) → Record.Passed enough (f.leaving b') (h, T') →
        T = T') → ∀ v t, (K v t).root ∈ ((K v t).limits f).cross

/-- The same with two thirds by number, if fewer than a third of the validators committed the
offence. -/
def RootInReach : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (f : Record V B)
  (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (locked : V → Nat → B → Prop)
  (r : Run V B) (honest : Set V), f.Rules (twoThirds V B) → Tied f justified K locked r honest →
    3 * {v | f.Offends v}.ncard < Nat.card V → ∀ v t, (K v t).root ∈ ((K v t).limits f).cross

/-- **Counting inside limits has a reading**, if the limits are lawful. A block is clear if no
earlier lock is against it. -/
def FramedReads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (Λ : Locks V B)
  (b : Ballot V B) (r : Run V B), let P := (byWalkIn size rank Φ dom).with Λ b
    Counts size → Domain r dom → Knows r.has → (∀ v t, (Φ v t).cross.Finite) → r.Follows P →
      Lawful Φ P r →
      ∃ q : r.Reading P, q.clear = r.Uncontested P

/-- **Heads agree in a good slot in which all earlier locks are followed.** The limits of the nodes
may differ. But some block with a majority extends all earlier locks, and from there on they do not
matter. -/
def FramedAgree : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (rank : B → Nat) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B)
  (Λ : Locks V B) (b : Ballot V B) (r : Run V B), let P := (byWalkIn size rank Φ dom).with Λ b
    Counts size → Domain r dom → Knows r.has →
      (∀ v t, (Φ v t).cross.Finite) → r.Follows P → Lawful Φ P r → ∀ q : r.Reading P,
        q.clear = r.Uncontested P →
          ∀ s, r.Good P.toCount s → r.LocksFollowed P s → q.HeadsAgree s

/-- **There is a head, and it is a block where it may stop**, for locks that fit the limits, if the
root is in reach. Among the blocks of `D` only, it can also be a lock. -/
def FramedHeads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (L : Limits B) (D : Set B) (locks : Set B) (s : Nat) (S : Look V B),
    rank.Injective → L.cross.Finite → L.root ∈ L.cross → (∀ W ∈ L.stop, L.root ≤ W) →
      (∀ X ∈ locks, L.Fits X) → let L' := L.inside D
        let IsHead := (byScore size rank L'.cross L'.stop s S).IsEnd (insert L.root locks)
        (locks.Finite → (∀ X ∈ locks, ∀ Y ∈ locks, OneChain X Y) → ∃ H, IsHead H) ∧
          ∀ H, IsHead H → H ∈ L.stop ∨ D ≠ Set.univ ∧ H ∈ locks

/-- **Locks inside limits.** They move down only, and fit the limits when they bind a vote. If the
limits are lawful, a lock that all voters follow stays where it is. -/
structure Moves {V B : Type} [PartialOrder B] [OrderBot B] (c : Count V B) (Λ : Locks V B)
    (Φ : V → Nat → Limits B) (b : Ballot V B) (r : Run V B) : Prop where
  lowers : Λ.Lowers → (Λ.within Φ).Lowers
  fit : ∀ v s S, ∀ X ∈ (c.with (Λ.within Φ) b).binds r v s S, (Φ v S.time).Fits X
  keeps : let P := c.with (Λ.within Φ) b
    r.Follows P → Knows r.has → Lawful Φ P r → Λ.Keeps r P → (Λ.within Φ).Keeps r P

def LimitsMove : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (rank : B → Nat) (Λ : Locks V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B)
  (b : Ballot V B) (r : Run V B), Counts size → Moves (byWalkIn size rank Φ dom) Λ Φ b r

end Consensus.Layers.Framed
end
