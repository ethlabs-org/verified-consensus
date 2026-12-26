module
public import ConsensusLeanTest.Layers.Modules.Feature.SlowLocks
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals
public import ConsensusLeanTest.Layers.Modules.Feature.Walk

@[expose] public noncomputable section

/-! # Goldilocks on paper, with the head by a walk -/

namespace Consensus.Layers.Modules.Walking

variable {V B : Type} [PartialOrder B] [OrderBot B] (rank : B → Nat) (k : Nat)

/-- The design. -/
def design : Design V B := .walking rank (fun _ => Set.ncard) (slow k)

/-- As in `Level/Paper`. -/
def calm : Calm V B := recovering (design rank k) (2 * k - 2)

/-- **The claims** are those of `Level/Paper`, on trees where a block has finitely many ancestors. A
walk has an end if at most half of the validators heard from voted twice. -/
def Claims : Prop := ∀ (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (rank : B → Nat)
  (k : Nat), 2 ≤ k → rank.Injective → (∀ X : B, {Y | Y ≤ X}.Finite) →
    let D : Design V B := design rank k
    Meets (chainSystem (Led.chain (D := D)))
        (((calmTerms _ (calm rank k)).and (dueTerms _ (Led.Due (calm rank k)))).and
          (outageTerms D _ k k)) ∧
      ∀ r : Led D, r.chain.VotesFollow D (calm rank k) k k ∧
        ∀ v s votes, 2 * (doubles votes).ncard ≤ (heard votes).ncard →
          ∃ H, D.head r.chain v s votes H

end Consensus.Layers.Modules.Walking
end
