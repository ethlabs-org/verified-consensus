module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor

/-! # The status carry in a drained run

`StatusCarried` (Refined.lean) in a drained run, from the remaining named inputs: the anchor and
the domain of the recorded walk (`StatusAnchorInput`, `StatusDomainInput`), the cover at the first
successor (`StatusFirstCover`), the sampled line and FULL-domain retention (`StatusLineSampled`,
`StatusFullRetained`), the beacon carry of later honest ballots and the readers' finalized blocks
below the honest targets. The honest view majority is discharged (`honestViewMajority_of_drained`,
ReadMajority.lean), as is `RegularCounted` (`regularCounted_of_drained`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
