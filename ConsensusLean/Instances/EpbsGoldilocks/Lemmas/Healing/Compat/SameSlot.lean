module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # Reads of one slot

An honest read of slot `s` confirms a node `x` (`SlotRead`): regularly at `t_s + 6Δ`, or
optimistically before `t_s + 2Δ`. Its votes are HEAD ballots, whose targets are nodes: a beacon
block with a payload status. The counting is `ProtocolBlocks.AC.Confirms` (`SlotRead.counted`),
where a vote's signer is its seat and the committee is the slot's seats:

* `SlotRead.comparable`: two reads of one slot confirm comparable nodes, since a ballot that both
  count has its target above both;
* `SlotRead.supporter`: a read counts a ballot that an honest seat cast.

The first needs that a regular read holds each ballot that the other read supports, or two others of
its signer. The proofs for a sleepy run, the healing proofs and the lock writers get this from
different network services, so it is a premise. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The timing of a recorded read**: a regular read of slot `s` is at `ts(s+1) + 2Δ`, with its
ballots pooled after the event; an optimistic one is in `[ts(s), ts(s) + 2Δ)`. -/
theorem tallyRead_timing (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i < r.2.events.length) {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) :
    (q.kind = .regular →
      evtTime r i = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC ∧ ReadPooled r v i q) ∧
    (q.kind = .optimistic →
      4 * r.1.ΔAC * q.slot ≤ evtTime r i ∧ evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC) := by
  have hqt : q.time = evtTime r i := (tally_frame_retained r.2 hv v i q hq).1
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨-, -, -, -, A, hReg, -, hPool, -, -⟩ := Family.regular_event hv v hq hk
    obtain ⟨htime, -, -, hSupport, hHeld, -⟩ := AC.regTally_iff.mp hReg
    refine ⟨?_, readPooled_iff.mpr fun a ha => ?_⟩
    · change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
      push_cast at htime
      linarith
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨t, ht, hs⟩ := hHeld a ha
        exact ⟨hs, t, hPool _ ht⟩
      · obtain ⟨t, -, ht, hs⟩ := hSupport a ha
        exact ⟨hs, t, hPool _ ht⟩
  · obtain ⟨hslot, hlt, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)
    have ht0 : 0 ≤ evtTime r i := by
      rw [evtTime_of_getElem (List.getElem?_eq_getElem hi)]
      exact (hv.in_horizon _ (List.getElem_mem hi)).1
    rw [hqt] at hslot hlt
    have hle := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v i)) ht0
      (q.slot : Int)).mpr (by exact_mod_cast hslot.le)
    exact ⟨hle, hlt⟩

end Consensus.EpbsGoldilocks

end
