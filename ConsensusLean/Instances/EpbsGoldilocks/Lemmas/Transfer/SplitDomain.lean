module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ProposerWalk

/-! # The proposer's recorded domain -/

public section

namespace Consensus.EpbsGoldilocks

/-- The proposer's recorded domain contains its unrestricted walk domain. -/
theorem dp_of_domain {sp : Goldilocks.AC.ACParams} {p : Tally sp.n} {P : State sp.n}
    (hP : WalkInput sp p true P) {a : Node} {d : Node → Prop}
    (hp : p.walkDomain = some (a, d)) {x : Node}
    (hx : AC.domain sp P p.frame p.frame.tree x) : d x :=
  ((proposer_walk_head_eq hP hp).2.2.1 x).mpr hx

end Consensus.EpbsGoldilocks

end
