module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.QuorumMargin

public section

/-! # Fault bounds in quorum form

`FGParams.faults_lt_quorum_margin`: the positive population and the `3f ≤ n - 1` bound
suffice for `f < 2q - n`. The proof is the shared `ProtocolBlocks.faults_lt_quorum_margin`. -/

namespace Consensus.Goldilocks.FG.FGParams

/-- `3f ≤ n - 1` gives the strict fault margin of two quorums. -/
theorem faults_lt_quorum_margin (gp : FGParams) {f : Nat}
    (hf : 3 * f ≤ gp.n - 1) : f < 2 * gp.q - gp.n :=
  Consensus.ProtocolBlocks.faults_lt_quorum_margin gp hf

end Consensus.Goldilocks.FG.FGParams

end
