module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCarrier

/-! Standalone proof targets for the remaining outage reader work. These are
propositions, not assumed facts, and are not inputs to the frozen theorem. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Counts at or before the first restored regular gate still look back to
the start of the arming window. The gate must be in the run's horizon. -/
theorem first_restored_cast_arming_lookback {r : (epbsSystem ep V).Run} {T b₀ b₁ d : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (horizon : 0 ≤ r.2.horizon) :
    let sp := clock ep (Model.pubOf r.1) hn
    let g : Time := 4 * r.1.ΔAC * outageRestoredLabel sp b₁ + 6 * r.1.ΔAC
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    d ≤ g → d ≤ r.2.horizon → max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon := by
  intro sp g η hgate hd
  have hwin : d ≤ outageWinEnd sp b₁ r.2.horizon := by
    rw [outageWinEnd_eq]
    exact le_min (hgate.trans (outage_restored_gate_le_winEnd hout hn)) hd
  exact (max_le_max_left 0 (sub_le_sub_right hwin η)).trans
    (outage_window_start_le hout hn horizon)

/-- A slot from the first restored one on is positive, and its votes are cast after the stop. -/
theorem outage_restored_slot {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) {s : Nat}
    (hs : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s) :
    1 ≤ s ∧ b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨_, hlt, _, hb⟩ := outage_restored_window hout hn
  have hts := (ts_le_iff sp).2 (show (outageRestoredLabel sp b₁ : Int) ≤ s by exact_mod_cast hs)
  exact ⟨by omega, hb.trans (add_le_add_left hts _)⟩

end Consensus.EpbsGoldilocks.Correct

end
