module
public import ConsensusLeanTest.Layers.Steps.Finality.Gadget
public import ConsensusLeanTest.Layers.Steps.Paper.Level

@[expose] public section

/-! # The paper level with finality

All validators vote, not only a committee, and two thirds of them are enough. The available chain is
that of `Paper.Level`, and nothing in it changes. -/

namespace Consensus.Layers.Steps.Finality

open Chain

variable (V B : Type) [PartialOrder B] [OrderBot B]

/-- Two thirds of all validators. -/
def twoThirds (_ : B) (S : Set V) : Prop := 2 * Nat.card V ≤ 3 * S.ncard

/-- **Accountable safety**, on any network and with any number of faults: if two finalized blocks
are not on one chain, a third of the validators has committed the offence. -/
def Accountable : Prop := ∀ f : Record V B, f.Rules (twoThirds V B) → f.Conflict →
  Nat.card V ≤ 3 * {v | f.Offends v}.ncard

/-- **Finality never leaves the confirmed chain**, also through an outage, if more than a third of
the validators are honest. -/
def Agrees (k : Nat) : Prop := ∀ (r : Run V B) (f : Record V B) (honest : Set V),
  r.Follows (Paper.goldilocks V B k) → f.Rules (twoThirds V B) →
    f.FromLocks (r.locks (Paper.goldilocks V B k)) honest → 3 * honestᶜ.ncard < 2 * Nat.card V →
      ∀ m e v s C, (r.outcome (Paper.goldilocks V B k)).Outage k k m e → s + k + 1 ≤ m →
        r.Confirms (Paper.goldilocks V B k) v s C → f.StaysWith C

end Consensus.Layers.Steps.Finality
end
