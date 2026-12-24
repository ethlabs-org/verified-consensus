module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety

public section

/-! # Goldilocks FG: quorum intersection (G1.1)

Two sets of at least `q = ⌈2n/3⌉` validators meet in at least `2q − n ≥ n/3` of them. -/

namespace Consensus.Goldilocks.FG

/-- **G1.1.** -/
theorem quorum_intersection (gp : FGParams) : QuorumIntersection gp := by
  intro S₁ S₂ h₁ h₂
  have hq : gp.q = (2 * gp.n + 2) / 3 := rfl
  have hu : (S₁ ∪ S₂).card ≤ gp.n := card_finset_fin_le _
  have hi := Finset.card_union_add_card_inter S₁ S₂
  exact ⟨by omega, by omega⟩

end Consensus.Goldilocks.FG

end
