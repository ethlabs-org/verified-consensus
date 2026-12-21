module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement

public section

/-! # Dynasty tables: the rule in the parameters -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable (gp : FGParams)

/-- Block by block. -/
theorem run_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    run gp (c ++ [B]) = (run gp c).bind fun s =>
      (({ gp with quorum := s.2.rule } : FGParams).stateTransition s.1 B).map
        fun σ' => (σ', s.2.rotate s.1 σ') := by
  unfold run
  rw [List.foldl_append]
  rfl

/-- The tables do not depend on the rule already in the parameters. -/
theorem run_rule (Q : QuorumRule gp.n) (c : List (FGBlock gp.n)) :
    run { gp with quorum := Q } c = run gp c := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    have h := run_append { gp with quorum := Q } c B
    rw [ih] at h
    exact h.trans (run_append gp c B).symm

/-- **Parameters that count with their own dynasty rule exist.** -/
theorem quorum_rule (Q : QuorumRule gp.n) : quorum { gp with quorum := Q } = quorum gp := by
  have h : (quorum { gp with quorum := Q }).pass = (quorum gp).pass := by
    funext c A
    unfold quorum
    dsimp only
    have hr := run_rule gp Q c
    rw [hr]
    cases run gp c <;> rfl
  cases h1 : quorum { gp with quorum := Q }
  cases h2 : quorum gp
  simp only [h1, h2] at h
  subst h
  rfl

end Consensus.Goldilocks.DynastyRule
end
