module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Problem.Facts.Regimes
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

public section

namespace Consensus.EpbsGoldilocks

open Consensus.ProtocolBlocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

end Consensus.EpbsGoldilocks

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
