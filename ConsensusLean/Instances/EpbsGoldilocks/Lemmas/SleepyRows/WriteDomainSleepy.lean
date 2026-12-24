module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The walk domain grows with the payload

A node in the walk domain of an AC state stays in it when the payload pools grow: the domain reads
the pools only to find a FULL node's payload ready (`readyPayload_mono`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- The walk domain only grows with the payload. -/
theorem domain_of_growsPayload {sp : Goldilocks.AC.ACParams} {A A' : State sp.n}
    {Φ : Frame sp.n} {S : Set (Beacon sp.n)} {x : Node} (h : AC.domain sp A Φ S x)
    (hA : AC.GrowsPayload A A') : AC.domain sp A' Φ S x := by
  obtain ⟨B, hB, hBr, hcase⟩ := h
  refine ⟨B, hB, hBr, hcase.imp id fun ⟨hr, hh⟩ => ⟨fun hf => ?_, hh⟩⟩
  exact readyPayload_mono (hr hf) (AC.growsPayload_iff.mp hA).1 (AC.growsPayload_iff.mp hA).2

end Consensus.EpbsGoldilocks

end
