module
public import ConsensusLean.Instances.Goldilocks.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.Family

@[expose] public section

/-! # The node of the Goldilocks family -/

namespace Consensus.Goldilocks.TableRule
open Model AsChainShape

/-- The state of `goldilocksFamily S` holds the node in its field `node`, with the clock `now`. -/
noncomputable def goldilocksHost (S : Setup) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (goldilocksFamily S) pub where
  P := (S.params pub hn).toParams
  A := goldilocksNode (S.params pub hn)
  node st := (st.1 hn).node
  now st := (st.1 hn).now

end Consensus.Goldilocks.TableRule
end
