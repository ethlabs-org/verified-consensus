module
public import ConsensusLeanTest.Layers.Modules.Chain.Run

@[expose] public section

/-! # What the proofs about chains use of results and heads

A design may have other rules for results and heads than the simple ones. The proofs use only what
is here. A new rule is ready when it has a reading. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **A reading** of the results and heads of a run. Two things may set them apart from the simple
ones, and both come from locks of earlier slots, of any node. A result may be a block without a
majority, below `floor`. And a block with a majority counts only if it is `clear`. -/
structure Run.Reading (r : Run V B) (D : Design V B) where
  floor : V → Nat → B
  clear : Nat → B → Prop
  fromLock : ∀ v s, floor v s = ⊥ ∨ ∃ u t, t < s ∧ r.Locked u t (floor v s)
  isClear : ∀ s C, (∀ u t X, t < s → r.Locked u t X → OneChain C X) → clear s C
  sound : ∀ v s R C, r.result v s = some R → C ≤ R →
    Majority (D.size s) (r.seen v s 2) (r.seen v s 6) C ∨ C ≤ floor v (s + 1)
  complete : ∀ s, ∀ v ∈ r.awake s, ∀ C, Majority (D.size s) (r.seen v s 2) (r.seen v s 6) C →
    clear (s + 1) C → ∃ R, r.result v s = some R ∧ C ≤ R
  locks : ∀ v s votes H, D.head r v s votes H → ∀ X, r.Locked v (s + 1) X → X ≤ H
  reaches : ∀ s, ∀ v ∈ r.awake s, ∀ votes ⊆ r.seen v s 5, ∀ H, D.head r v s votes H →
    ∀ C, Majority (D.size s) votes votes C → (∀ X, r.Locked v (s + 1) X → OneChain C X) →
      clear (s + 1) C → C ≤ H
  /-- Two nodes with the same votes find the same head, if a majority is behind all that sets them
  apart. -/
  agrees : ∀ s, ∀ v ∈ r.awake s, ∀ w ∈ r.awake s, ∀ votes, votes ⊆ r.seen v s 5 →
    votes ⊆ r.seen w s 5 → ∀ H H', D.head r v s votes H → D.head r w s votes H' →
      (∀ u, u = v ∨ u = w → Majority (D.size s) votes votes (floor u (s + 1)) ∧
        ∀ X, r.Locked u (s + 1) X → Majority (D.size s) votes votes X) →
      (∀ C, Majority (D.size s) votes votes C → clear (s + 1) C) → H = H'

/-- In a calm period nothing sets results and heads apart: all vote for the floors, and what is on
one chain with all that everybody votes for is clear. -/
structure Run.Reading.Quiet {r : Run V B} {D : Design V B} (ρ : r.Reading D)
    (p : Run V B → Nat → Nat → Prop) : Prop where
  floors : ∀ g s, p r g s → ∀ v, r.AllVoteFor s (ρ.floor v (s + 1))
  clear : ∀ g s, p r g s → ∀ C, (∀ X, r.AllVoteFor s X → OneChain C X) → ρ.clear (s + 1) C

/-- Nothing ever sets results and heads apart. -/
structure Run.Reading.Plain {r : Run V B} {D : Design V B} (ρ : r.Reading D) : Prop where
  floor : ∀ v s, ρ.floor v s = ⊥
  clear : ∀ s C, ρ.clear s C

end Consensus.Layers.Modules
end
