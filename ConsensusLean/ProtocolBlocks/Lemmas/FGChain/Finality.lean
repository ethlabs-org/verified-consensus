module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section

/-! # Goldilocks FG: finality before the gate (G0.8)

At a height whose previous height is justified and whose predecessor is the highest pending pair, a
finality quorum for it makes `bestFinal` pick it, so the finality step of the same block finalizes
it, and a target quorum then justifies. -/

namespace Consensus.Goldilocks.FG

/-- **G0.8.** -/
theorem finality_before_gate (gp : FGParams) : FinalityBeforeGate gp := by
  intro Q _ σ _ hm hpw hle hq
  cases hb : QuorumStep.bestFinal Q σ with
  | none => exact absurd hq (QuorumStep.bestFinal_eq_none Q hb _ hm)
  | some r =>
    obtain ⟨hr, -, hmax⟩ := QuorumStep.bestFinal_eq_some Q hb
    have := eq_of_pairwise_fst_lt hpw hr hm (le_antisymm (hle r hr) (hmax _ hm hq))
    subst this
    simp only [QuorumStep.finalizePrune, hb, QuorumStep.justifies]
    simp

end Consensus.Goldilocks.FG

end
