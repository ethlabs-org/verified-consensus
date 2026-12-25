module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs

@[expose] public section

/-! # The finality rule written out for a fixed validator set

An experiment, not used by any other module. `paperTransition` is `stateTransition` with a plain
count in place of the quorum setting, as a paper would write it. `paper_eq` proves that the two are
equal at the stock rule, so a reader of a fixed validator set need not see the setting. -/

namespace Consensus.Goldilocks.Test.PaperRule
open FG

/-- `state_transition` with the count `⌈2n/3⌉`. -/
def paperTransition (gp : FGParams) (σ : ChainState gp.n) (B : FGBlock gp.n) :
    Option (ChainState gp.n) :=
  if σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a then
    some (QuorumStep.heightEvents (fun A => (2 * gp.n + 2) / 3 ≤ A.card) gp.δt
      { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
        L := B.root, chain := σ.chain ++ [B] })
  else none

/-- **At the stock rule, the general transition is the written-out one.** -/
theorem paper_eq (gp : FGParams) [gp.StockRule] (σ : ChainState gp.n) (B : FGBlock gp.n) :
    gp.stateTransition σ B = paperTransition gp σ B := by
  unfold FGParams.stateTransition paperTransition
  split
  · exact congrArg some (QuorumStep.heightEvents_test_congr
      (funext fun A => propext gp.on_iff) _ _)
  · rfl

end Consensus.Goldilocks.Test.PaperRule
end
