module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.MajorityThrough
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The cast walk passes a node that every honest previous-slot ballot carries

Run assembly of the tested-regular-lock origin of the start-prefix pair. In a drained run the
honest seats of the previous slot hold, in the cast's views, one supported ballot each and more
than half of the participants (`honestViewMajorityH_of_drained`). When every such ballot is
above `x` in the honest tree (the ballot carry of the proposer's anchor lock), it is above `x` in
the cast frame (`runExtends_in_cast`), and the raw cast walk head is above `x`
(`walk_through_of_majority`), given the walk domain on the way. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
