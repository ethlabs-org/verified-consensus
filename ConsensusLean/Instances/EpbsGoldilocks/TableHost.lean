module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.TableRule.Node

@[expose] public section

/-! # The Goldilocks node of the ePBS family

It names no way of changing the validator set, so every mechanism can use it. -/

namespace Consensus.EpbsGoldilocks
open Model Goldilocks.TableRule

/-- The state of `epbsFamily ep` holds the node in its field `node`, with the clock `time`. -/
noncomputable def epbsHost (ep : EpbsParams) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (epbsFamily ep) pub where
  P := (clock ep pub hn).toParams
  A := epbsAC (clock ep pub hn)
  node (st : Family.Local ep pub) := st.node
  now (st : Family.Local ep pub) := st.time

end Consensus.EpbsGoldilocks
end
