module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises

/-! # Statement-layer message service and its retained-evidence closure -/

@[expose] public section

namespace Consensus.Goldilocks.AC.FamilyFacts

variable {sp : ACParams} {FGP : Type}

/-- Timestamped pool evidence, including two distinct votes by the same signer. -/
def PoolEvidenceBefore (st : ACState sp.n) (v : Vote sp.n) (T : Time) : Prop :=
  AC.HeldBefore st v T ∨ ∃ a b : Vote sp.n, a ≠ b ∧
    a.val = v.val ∧ b.val = v.val ∧ a.slot = v.slot ∧ b.slot = v.slot ∧
    AC.HeldBefore st a T ∧ AC.HeldBefore st b T

end Consensus.Goldilocks.AC.FamilyFacts

end
