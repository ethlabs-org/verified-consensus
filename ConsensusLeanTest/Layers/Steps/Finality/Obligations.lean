module
public import ConsensusLeanTest.Layers.Steps.Chain.Contracts
public import ConsensusLeanTest.Layers.Steps.Finality.Level

@[expose] public section

/-! # Still to be proved for finality -/

namespace Consensus.Layers.Steps.Finality

open Chain

/-- **A conflict shows two sets of voters whose common members offend**, whatever is enough. The two
sets were enough for blocks with which one height was left. -/
def ConflictShows : Prop := ∀ (V B : Type) [PartialOrder B] (f : Record V B)
  (enough : B → Set V → Prop), f.Rules enough → f.Conflict →
    ∃ b b' h T T' S S', Record.Passed enough (f.leaving b) (h, T) ∧
      Record.Passed enough (f.leaving b') (h, T') ∧ enough T S ∧ enough T' S' ∧
        S ∩ S' ⊆ {v | f.Offends v}

/-- Two sets of two thirds have a third in common. -/
def TwoThirdsMeet : Prop := ∀ (V : Type) [Finite V] (S S' : Set V), 2 * Nat.card V ≤ 3 * S.ncard →
  2 * Nat.card V ≤ 3 * S'.ncard → Nat.card V ≤ 3 * (S ∩ S').ncard

/-- **Every lock ever written is on the confirmed chain**, also through an outage. This is the only
fact about the available chain that finality needs, and it holds for all levels of the chain. -/
def LocksStay : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (P : Parts V B)
  (r : Run V B) (k hold life : Nat), hold ≤ k → r.Counted P → Locking P.locks hold →
    r.Backed P P.locks k hold life →
    Balloting P.ballot → (r.outcome P).Survives k life → r.Follows P →
      ∀ m e v s C, (r.outcome P).Outage k life m e → s + k + 1 ≤ m → r.Confirms P v s C →
        ∀ u t, ∀ X ∈ r.locks P u t, OneChain C X

end Consensus.Layers.Steps.Finality
end
