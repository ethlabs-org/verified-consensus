module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.HeldAgree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import Mathlib.Tactic.Ring
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # The optimistic FULL read: the payload side

G4(b) optimistic FULL reads `⟨b, FULL⟩` in the slot-`(s+1)` batch. Beyond the beacon read,
a FULL node needs its payload ready at the reader: an envelope binding `b` held, and a sample of
its payload. `PromptEnvelope` supplies an honest holder by the first deadline. Its admission
and sample stamp suffice, regardless of who released it. After GST it reaches an honest reader
(`envelope_held_before_of_max`), and the reader holds its payload stamp within a further delay of
its wake (`sample_before_max`). Stock Goldilocks has no payload and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The releasing builder is one possible honest holder for a non-genesis block. -/
theorem promptEnvelope_of_release {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hgb : b.root ≠ ep.genesisRoot) : PromptEnvelope ep r b := by
  obtain ⟨P, o, u, -, hu, hhon, hrel, hm, ha, hb⟩ := hPR
  obtain ⟨i, hi, ho⟩ := hrel
  have hti : evtTime r i = u := by
    rcases hi with h | ⟨x, h⟩ <;> exact evtTime_of_getElem h
  have hil : i < r.2.events.length := by
    rcases hi with h | ⟨x, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hheld := event_holds_released_envelope r hm ha hi ho (hb.2.2.1.trans_ne hgb)
  have hcut : r.2.cutTime (i + 1) = u := hti
  exact ⟨_, i + 1, P, hil, hcut.trans_le hu, hcut ▸ hhon, hheld, hb⟩

end Consensus.EpbsGoldilocks

end
