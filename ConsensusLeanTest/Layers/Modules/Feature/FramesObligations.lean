module
public import ConsensusLeanTest.Layers.Modules.Feature.Frames
public import ConsensusLeanTest.Layers.Modules.Chain.Laws

@[expose] public section

/-! # What the chain needs of its limits, and why finality gives it -/

namespace Consensus.Layers.Modules.Frames

/-- **The laws of the limits.** They name no finality, so other limits may have them too. -/
structure Fit {V B : Type} [PartialOrder B] [OrderBot B] (F : Frames V B) (r : Run V B) :
    Prop where
  /-- Somebody was locked on a finalized block in an earlier slot. -/
  rooted : ∀ v s, F.root v s = ⊥ ∨ ∃ u t, t < s ∧ r.Locked u t (F.root v s)
  /-- A block that `v` saw a vote for, or that was finalized for `v`, stays allowed or finalized as
  long as nobody holds a lock against it. -/
  stays : ∀ v i s C, i < s → ((∃ x Y, (x, Y) ∈ r.seen v i 5 ∧ C ≤ Y) ∨ C ≤ F.root v (i + 1)) →
    (∀ u t X, t < s → r.Locked u t X → OneChain C X) → C ∈ F.allowed v s ∨ C ≤ F.root v s

/-- **Finality gives the laws.** -/
def FromFinality : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (f : Finality V B) (K : Known V B) (r : Run V B) (honest : Set V), f.Rules →
  K.Rules f r honest → (K.frames f).Fit r

/-- **A node has a head**, if fewer than a third committed the offence: else two finalized blocks
could rule out each other. -/
def HeadExists : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B]
  (f : Finality V B) (K : Known V B) (size : Nat → Set V → Nat) (ρ : LockRule V B) (l : Nat)
  (r : Run V B) (honest : Set V), (∀ s, Measure (size s)) → ρ.Backed l → ρ.Shrinks → ρ.Fits l →
  f.Rules → K.Rules f r honest → r.Follows (.framed (K.frames f) size ρ) →
  (∀ X : B, {Y | Y ≤ X}.Finite) → 3 * {v | f.Offends v}.ncard < Nat.card V →
  ∀ v s votes, ∃ H, r.FramedHead (K.frames f) size v s votes H

end Consensus.Layers.Modules.Frames
end
