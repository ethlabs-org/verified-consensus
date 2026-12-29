module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.BestChild
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.HeadLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPointLocks
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel

public section

/-! # Goldilocks outage: the arming steps (cover label, saved attestations, slow-lock formation)

For an outage `[b₀, b₁)` armed at `T` under the lag `(4k+6)Δ` (node units), every origin `C` within
`T` has a label `σ` with `σ + k < j₀`, `j₀ := coverLabel b₀` (`armed_label_lt`); the saved
attestations of an update are above `C`; an own optimistic selection is compatible with a later
result of the same label; and the pure AC formation of a slow lock
(`updateConfirmation_slow_lock_effective`). -/

namespace Consensus.Goldilocks.AC

end Consensus.Goldilocks.AC

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-! ### The arithmetic -/

-- The cover label and its arithmetic are the shared ones.
export ProtocolBlocks (coverLabel coverLabel_eq coverLabel_gates)

/-! ### The saved attestations -/

/-! ### The veto analysis at the cover gate -/

end Consensus.Goldilocks.Compose

end
