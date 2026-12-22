module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

/-! # Transfer through the old status split

As in the beacon cover argument, a carried signature can count as a wildcard on both
sides; only a non-equivocating signer can give the winning side a strict edge. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- The stock optimistic count pays the cover margin when equivocal signers are strictly
below half the assigned committee. At equality the arithmetic permits a score tie, which
does not guarantee transfer of EMPTY. -/
theorem optimistic_cover_margin (S K E : Finset (Fin n)) (hOpt : 3 * K.card ≤ 4 * S.card)
    (hFault : 2 * E.card < K.card) : K.card + E.card < 2 * S.card := by
  omega

end Consensus.EpbsGoldilocks

end
