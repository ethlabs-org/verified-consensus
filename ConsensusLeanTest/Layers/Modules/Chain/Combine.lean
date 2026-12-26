module
public import ConsensusLeanTest.Layers.Modules.Chain.Terms

@[expose] public section

/-! # Combining features

Two lock rules together, terms that hold only under a condition, and the usual offer of a level. -/

namespace Consensus.Layers.Modules

variable {V B : Type} [PartialOrder B]

/-- A node has the locks of both rules. -/
def LockRule.and (ρ ρ' : LockRule V B) : LockRule V B := fun r v j s => ρ r v j s ∪ ρ' r v j s

/-- The terms, but only for runs that meet a condition. -/
def Terms.given {V T P X : Type} {S : System V T P X} (A : Terms S) (cond : S.Run → Prop) :
    Terms S where
  honest r v t := cond r ∧ A.honest r v t
  agree c r v t w u := cond r ∧ A.agree c r v t w u
  keep c r v t w u := cond r ∧ A.keep c r v t w u
  survive r v t w u := cond r ∧ A.survive r v t w u
  due c r i v t := cond r ∧ A.due c r i v t

variable [OrderBot B] {R : Type}

/-- **What a level with design `D` offers**: safety in calm periods `p`, progress for what is `due`,
and survival of outages of less than `l` slots in runs that meet the condition `during`. A node
always has a head to vote for, if every block has finitely many ancestors. -/
structure Offers (D : Design V B) (chain : R → Run V B) (p : Calm V B)
    (due : R → B → V → Nat → Prop) (during : Run V B → Prop) (k l : Nat) : Prop where
  claims : Meets _ (((calmTerms chain p).and (dueTerms chain due)).and
    ((outageTerms D chain k l).given fun r => during (chain r)))
  /-- All later votes extend a confirmed block. -/
  votes : ∀ r v s C, (chain r).Confirms v s C →
    ((∃ g, p (chain r) g s) ∨ during (chain r) ∧
      ∃ m e, (chain r).Outage D k l m e ∧ s + k + 1 ≤ m) → ∀ s' > s, (chain r).AllVoteFor s' C
  heads : (∀ X : B, {Y | Y ≤ X}.Finite) → ∀ r v s votes, ∃ H, (chain r).Head D v s votes H

end Consensus.Layers.Modules
end
