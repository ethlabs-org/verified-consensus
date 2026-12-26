module
public import ConsensusLeanTest.Layers.Chain.Combine
public import ConsensusLeanTest.Layers.Chain.Laws

@[expose] public section

/-! # Still to be proved, once for all levels with this chain -/

namespace Consensus.Layers.Chain

/-- Sizes that add up give the facts about counting. -/
def CountingWorks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), Counts P.size → r.Follows P → r.Counted P

/-- **Counting by majority has a reading** in which nothing sets results and heads apart, and heads
agree. -/
def MajorityReads : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), P.toCount = byMajority P.size → r.Counted P → r.Follows P →
    ∃ q : r.Reading P, q.Plain ∧ ∀ s, q.HeadsAgree s

/-- There is always a head. -/
def HeadsExist : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B), P.toCount = byMajority P.size → Counts P.size → r.Counted P → r.Together P →
    r.Resting P → (∀ X : B, ({Y | Y ≤ X} : Set B).Finite) → ∀ v s, (r.outcome P).hasHead v s

/-- **From a good start** the chain is safe, and live if heads agree once all locks are followed. -/
def StartWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat) (q : r.Reading P), r.Counted P → r.Resting P → Balloting P.ballot →
    r.Follows P → (r.outcome P).Safe life 0 ∧
      r.LiveIf P (fun s => r.LocksFollowed P s → q.HeadsAgree s) life 0

/-- **After a disturbance** it is safe and live again, once old locks have expired. -/
def RecoveryWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (life : Nat) (q : r.Reading P), q.Plain → r.Counted P → r.Resting P →
    r.Rooted P life → Balloting P.ballot → r.Follows P →
      ∀ g, (r.outcome P).Safe life g ∧ r.LiveIf P q.HeadsAgree life g

/-- **Through an outage** the output survives. -/
def OutageWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k life : Nat), life ≤ k → r.Reading P → r.Counted P → r.Steady P k →
    r.Covered P k life → Balloting P.ballot → r.Follows P → (r.outcome P).Survives k life

/-- **No lock is ever against the output.** Through an outage, and after it as long as the slots are
good, every lock that a node holds is on one chain with what was confirmed before the outage. This
is what finality needs of the chain. -/
def LocksStay : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k life : Nat), life ≤ k → r.Reading P → r.Counted P → r.Steady P k →
    r.Covered P k life → Balloting P.ballot → r.Follows P →
      ∀ m e v s C, (r.outcome P).Outage k life m e → s + k + 1 ≤ m → r.Confirms P v s C →
        ∀ s', (r.outcome P).GoodFrom e s' → ∀ u, ∀ t ≤ s' + 1, ∀ X ∈ r.mayBind P u t, OneChain C X

/-! ## From the laws of rules to those of all locks -/

/-- **Holding works**: a node that holds locks as in `Locks.held`, by rules that have their laws,
has the laws of all locks. -/
structure Holds {V B : Type} [PartialOrder B] [OrderBot B] (c : Count V B) (Λ : Locks V B)
    (b : Ballot V B) (r : Run V B) (k : Nat) : Prop where
  together : r.Together (c.with Λ b)
  resting : r.Resting (c.with Λ b)
  rooted : Λ.writes.Rooted k → r.Rooted (c.with Λ b) k
  steady : ∀ k', Λ.writes.Fair r (c.with Λ b) k' → r.Steady (c.with Λ b) k'
  covered : ∀ k' l, Λ.writes.Covers k' l → Λ.Keeps r (c.with Λ b) → r.Covered (c.with Λ b) k' l

def HoldingWorks : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (c : Count V B)
  (Λ : Locks V B) (b : Ballot V B) (r : Run V B) (k : Nat), Tree B → Λ.writes.Sound k →
    Λ.Lowers → Holds c Λ b r k

/-- Two rules together are sound if each is. `Rooted`, `Fair` and `Covers` need no proof. -/
def BothSound : Prop := ∀ (V B : Type) [PartialOrder B] (ρ ρ' : LockRule V B) (k : Nat),
  ρ.Sound k → ρ'.Sound k → (ρ.and ρ').Sound k

end Consensus.Layers.Chain
end
