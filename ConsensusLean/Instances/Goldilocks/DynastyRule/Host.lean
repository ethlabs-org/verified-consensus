module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Statement
public import ConsensusLean.Instances.Goldilocks.AsChainShape

@[expose] public section

/-! # The node of the Goldilocks family -/

namespace Consensus.Goldilocks.DynastyRule
open Model Shape Goldilocks.AsChainShape

/-- The Goldilocks family's state holds the node in its field `node`, with the clock `now`. -/
noncomputable def goldilocksHost (S : Setup) (pub : Public) (hn : 1 ≤ pub.n) :
    Host (compiled (goldilocks S)) pub where
  P := (S.params pub hn).toParams
  A := goldilocksNode (S.params pub hn)
  node st := (st.1 hn).node
  now st := (st.1 hn).now

end Consensus.Goldilocks.DynastyRule
end
