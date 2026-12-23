module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Dynasty.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Runs

public section

/-! # ePBS counts with dynasties -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.DynastyRule

/-- The ePBS node counts with dynasties in the ePBS headline. -/
theorem epbs_counts (ep : EpbsParams) (pub : Public) (hn : 1 ≤ pub.n) :
    let N := epbsHost (withDynasties ep) pub hn
    N.P.n = pub.n ∧ N.P.fg.quorum = dynasty.quorum N.P.fg :=
  ⟨rfl, (dynasty.quorum_rule _ _).symm⟩

end Consensus.EpbsGoldilocks
end
