module
public import ConsensusLeanTest.Layers.Modules.Chain.Laws
public import ConsensusLeanTest.Layers.Modules.Chain.Terms

@[expose] public section

/-! # What has to be proved once for all chains

Each obligation says which laws its claim needs, and covers every design that has them. -/

namespace Consensus.Layers.Modules

section Claims

variable {V B : Type} [PartialOrder B] [OrderBot B] (r : Run V B)

/-- What holds in calm periods. -/
structure Run.SafeIn (p : Calm V B) : Prop where
  /-- All votes of a slot extend every lock that a node will hold in the next slot. -/
  locks : ∀ g s, p r g s → ∀ v X, r.Locked v (s + 1) X → r.AllVoteFor s X
  /-- Later votes extend what a node confirms, and all awake nodes confirm it. -/
  stays : ∀ g s, p r g s → ∀ v C, r.Confirms v s C → ∀ s' > s,
    r.AllVoteFor s' C ∧ ∀ w ∈ r.awake s', r.Confirms w s' C
  agree : ∀ g s s', p r g s → p r g s' → ∀ v w C C', r.Confirms v s C → r.Confirms w s' C' →
    OneChain C C'

/-- What holds through an outage, about a block that a node confirmed long enough before it. -/
structure Run.SurvivesIn (D : Design V B) (k l : Nat) : Prop where
  votes : ∀ m e, r.Outage D k l m e → ∀ s v C, s + k + 1 ≤ m → r.Confirms v s C →
    ∀ s' > s, r.AllVoteFor s' C
  after : ∀ m e, r.Outage D k l m e → ∀ s v C, s + k + 1 ≤ m → r.Confirms v s C →
    ∀ s' ≥ e, ∀ w ∈ r.awake s', r.Confirms w s' C
  during : ∀ m e, r.Outage D k l m e → ∀ s v C, s + k + 1 ≤ m → r.Confirms v s C →
    ∀ w, (∀ i, m ≤ i + k → i ≤ m → w ∈ r.awake i) → ∀ s', m < s' → s' < e →
      ∀ C', r.Confirms w s' C' → OneChain C C'

end Claims

namespace Chain

/-- **A node always has a simple head**, on trees where a block has finitely many ancestors. So the
voting rule can be followed. -/
def HeadExists : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (ρ : LockRule V B) (l : Nat), (∀ s, Measure (size s)) →
  ρ.Backed l → ρ.Shrinks → ρ.Fits l → (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) →
  (∀ X : B, {Y | Y ≤ X}.Finite) →
  ∀ r : Run V B, (∀ v j, r.locks v j = ρ r v j) → ∀ v s votes, ∃ H, r.Head size v s votes H

/-- **Safety from the start**, for all locks that are backed. Then nothing sets results and heads
apart from the simple ones. -/
def SafeFromStart : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (D : Design V B) (l : Nat), (∀ s, Measure (D.size s)) → D.locks.Backed l →
  ∀ r : Run V B, r.Follows D → ∀ ρ : r.Reading D, r.SafeIn (fromStart D) ∧ ρ.Quiet (fromStart D)

/-- **Safety after an outage**, for locks that rest on `k` results in a row and last at most `k`
slots, if nothing sets results and heads apart from the simple ones. -/
def SafeAgain : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (D : Design V B)
  (k l : Nat), 1 ≤ l → l ≤ k → (∀ s, Measure (D.size s)) → D.locks.Backed l →
  D.locks.Rooted k → ∀ r : Run V B, r.Follows D → ∀ ρ : r.Reading D, ρ.Plain →
    r.SafeIn (healed D (k + l - 2))

/-- **Survival of outages**, for locks that cover them and are steady. -/
def SurvivesOutage : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (D : Design V B) (during : Run V B → Prop) (k l : Nat), 1 ≤ l → l ≤ k →
  (∀ s, Measure (D.size s)) → D.locks.Sound D during k → D.locks.Covers D during k l →
  ∀ r : Run V B, r.Follows D → during r → r.Reading D → r.SurvivesIn D k l

end Chain

end Consensus.Layers.Modules
end
