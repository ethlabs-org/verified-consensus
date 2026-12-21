module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedStatusFinal

/-! # The healed readers agree, with cast finality and the status final case discharged

`carriedOn_confLock_of_drained` and `healedReads_compatible_of_drained` (HealedCarry) with
cast finality and `StatusFinalCase` supplied by HealedStatusFinal, for a base `b` after
the drain slot `u` (`4Δu ≤ b`). The remaining named inputs are `ConfWalkDomain`
(P2), `ConfAnchor` (P1) and the pre-base tip coverage. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
