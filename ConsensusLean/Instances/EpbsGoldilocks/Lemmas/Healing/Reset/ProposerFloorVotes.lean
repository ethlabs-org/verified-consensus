module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # An honest call's finalized block is below the votes after a seed

In a frame window with a seed proposal `B` (honest, every HEAD of its slot targeting it), an
honest call in the window has its finalized block below `B` (`proposal_floor_of_window`), and
every emitted HEAD of slot `B.slot` up to `N` is at or above `⟨B, PENDING⟩` (`HeadsTargetProposal`
at `B`'s slot, `emittedGapBallotsAbove_of_frameWindow` after it). So the call's finalized block is
below every such HEAD's target. At a proposal call of slot `s + 1` this is the `hFB` premise of
`proposerCover_committee_of_votes`, for every emitted slot-`s` HEAD. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks

end Consensus.EpbsGoldilocks

end
