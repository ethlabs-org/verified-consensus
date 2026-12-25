module
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants

public section

/-! # Goldilocks milestone M₁: FG safety

`FGSafety` from the claim groups of `Lemmas/FG/Chain/`: quorum intersection (G1.1), the
chain-state invariants and the facts about one block (G0.2, G0.9), finality before
the gate (G0.8), the client (G0.5, G0.10) and accountable safety (G1.3). -/

namespace Consensus.ProtocolBlocks.FG

open Goldilocks Goldilocks.FG

/-- **Milestone M₁ (FG safety).** -/
theorem fg_safety : FGSafety := fun gp =>
  { quorumIntersection := quorum_intersection gp
    chainInvariants := chain_invariants gp
    heightStep := height_step gp
    finalityBeforeGate := finality_before_gate gp
    retention := retention gp
    aggregation := aggregation gp
    clientSafety := client_safety gp
    accountableSafety := accountable_safety gp }

end Consensus.ProtocolBlocks.FG

end
