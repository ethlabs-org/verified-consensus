module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The deadline cast of a held proposal's slot

A deadline HEAD of a proposal's slot targets the proposal's PENDING node when the deadline
replay of lane B applies (`deadline_walk_of_proposer_replay_of_ready`, with
`cast_full_line_ready_of_accepted_of_ready`). Its inputs are collected in
`DeadlineCastInputs`, each in its owner's form: the proposal in the cast frame, FULL-ancestor
readiness on the cast input, the proposer's tally with the shared frame geometry and score view,
the proposal's binding parent and the proposer walk's resolved tip, the proposal's viability in
the cast frame, and the replay's prefix, rival-domain and PTC comparisons. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

variable {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
