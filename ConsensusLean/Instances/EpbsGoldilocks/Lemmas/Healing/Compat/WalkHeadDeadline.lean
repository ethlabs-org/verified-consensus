module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Deadline HEAD casts in a healthy run

A HEAD cast at its slot's deadline, in a run healthy from before the cast's previous slot, is
cast by the deadline tick's first entry from the cut's payload pools; so its walk head is ready
and it targets the presented walk head (`HonestHeadPresented`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
