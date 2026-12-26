module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Framed.Level

@[expose] public section

/-! # Still to be proved when finality limits the chain

`FinalIsLock` is what the chain gets from the rules of finality. The others are the contracts of the
chain, for any way of counting. -/

namespace Consensus.Layers.Steps.Framed

open Chain Finality

/-- The finalized block of a node was locked by a node, in this slot or before. -/
def LockedBefore {V B : Type} [PartialOrder B] [OrderBot B] (k : Nat) (r : Run V B)
    (b : Ballot V B) (Φ : V → Nat → Frame B) : Prop :=
  ∀ v s, (Φ v s).final = ⊥ ∨ ∃ u, ∃ t ≤ s, (Φ v s).final ∈ ownLocks k Φ u (r.notes b u) t

/-- **From the rules of finality**: every finalized block was locked before. -/
def FinalIsLock : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (k : Nat)
  (r : Run V B) (f : Record V B) (has : V → Nat → Set B) (Φ : V → Nat → Frame B) (honest : Set V),
    Follows k r f has Φ honest → 3 * honestᶜ.ncard < 2 * Nat.card V →
      LockedBefore k r oneProposal Φ

/-- There is always a head. -/
def FramedHeads : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (k : Nat) (Φ : V → Nat → Frame B) (b : Ballot V B) (r : Run V B),
    Counts size → Tree B → (∀ v s, (Φ v s).final ∈ (Φ v s).allowed) →
      (∀ v s, ∀ C ∈ (Φ v s).allowed, (Φ v s).final ≤ C) → r.HasHeads (framed size k Φ b)

/-- Results and heads inside a frame meet their contract. This is where `KeepsUp` is used. -/
def FramedChooses : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (k : Nat) (Φ : V → Nat → Frame B) (b : Ballot V B) (r : Run V B),
    Counts size → KeepsUp (framed size k Φ b) r Φ → r.Chooses (framed size k Φ b)

/-- Heads agree if the same blocks are allowed. -/
def FramedAgree : Prop := ∀ (V B : Type) [PartialOrder B] [OrderBot B] (size : Nat → Set V → Nat)
  (k : Nat) (Φ : V → Nat → Frame B) (b : Ballot V B) (r : Run V B) (s : Nat),
    r.Counted (framed size k Φ b) → r.Follows (framed size k Φ b) → r.Good size s →
      SameAllowed r Φ s → r.HeadsAgree (framed size k Φ b) s

/-- The locks meet the contracts, the finalized block included. -/
def FramedLocks : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (size : Nat → Set V → Nat) (k : Nat) (Φ : V → Nat → Frame B) (b : Ballot V B) (r : Run V B),
    r.Follows (framed size k Φ b) → LockedBefore k r b Φ → r.Resting (framed size k Φ b) ∧
      (r.Counted (framed size k Φ b) → r.Chooses (framed size k Φ b) →
        r.Backed (framed size k Φ b) (framedLocks k Φ) k k) ∧
      (KeepsUp (framed size k Φ b) r Φ → r.Armed (framed size k Φ b) k k)

/-- **Without `KeepsUp` the chain is not safe**, although all slots are good and there is only one
validator, which is honest. -/
def NeedsKeepsUp : Prop := ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B)
  (r : Run V B) (f : Record V B) (has : V → Nat → Set B) (Φ : V → Nat → Frame B)
  (honest : Set V), Follows 2 r f has Φ honest ∧ 3 * honestᶜ.ncard < 2 * Nat.card V ∧
    ¬ (r.outcome (goldilocks 2 Φ)).Safe 2 0

end Consensus.Layers.Steps.Framed
end
