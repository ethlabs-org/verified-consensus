module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
@[expose] public section
namespace Consensus.EpbsGoldilocks
open Model Goldilocks.DynastyRule
/-- The ePBS family's state holds the same node in its field `node`, with the clock `time`. -/
noncomputable def epbsHost (ep : EpbsParams) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (epbsFamily ep) pub where
  P := (clock ep pub hn).toParams
  A := epbsAC (clock ep pub hn)
  node (st : Family.Local ep pub) := st.node
  now (st : Family.Local ep pub) := st.time
end Consensus.EpbsGoldilocks
end
