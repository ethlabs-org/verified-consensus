module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # Post-reset FG heights rest on honest high fast locks

Above the reset height, a held chain leaves a height only with a quorum of rows naming that
height's entry, one of them honest (`ProtocolBlocks.entry_att_of_lt`). An honest row names its
signer's source entry, which `ac_to_fg` takes below the target of a live fast lock of the
signer (`highLock_of_release`), written no later than the release's slot (`LockSlot`); above
the reset height that lock is a high joint lock (`highSourceFloor_of`). So the entry one height
below a held block of height at least `resetHeight + 2` lies, among the honest blocks, below
the target of an honest high fast lock released no later than the store's cut
(`postReset_entry_lock`). -/

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

end Consensus.EpbsGoldilocks

end
