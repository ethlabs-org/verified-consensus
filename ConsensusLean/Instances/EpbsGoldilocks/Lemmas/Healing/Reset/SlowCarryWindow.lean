module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The older slow-lock carry in a frame window (step D)

`OlderSlowCarry` at an honest proposal `C` of the warm window: a slow lock held at an honest cut
before `ts(C)`, of slot in `[C.slot − k, C.slot − 2]`, is run-below `⟨C, PENDING⟩`. The lock is a
written lock of the window family (`slowLock_regular_writer`), of slot at least the seed's
(`B.slot + k ≤ C.slot`). The combined induction (`runExtends_writtenAny`) puts it below every
honest HEAD of the previous slot emitted by `ts(C)`, and the proposal follows those HEADs
(`proposal_above_of_prevSlot_votes`, step C), given the lock's target in the proposer's read
frame. The stock analogue is the proposal half of the Carry/Later induction
(Goldilocks/Lemmas/AC/Steps/Compatible/Later.lean). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
