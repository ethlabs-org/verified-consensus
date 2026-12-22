module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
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

/-- Compare the actual finalized floors at the gate and the read cut. The
same proof also serves intervening cuts. `fast` is the producer line through
the read cut, not the bounded line at the end of the arming window. -/
def OutageReaderFloors (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Relayed r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ i ≤ k,
      CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩

/-- The first restored vote window is the exceptional predecessor case: its
preceding timeout need not be restored. Bridge from the fixed-window producer,
not from a post-stop service bound that requires a restored predecessor. -/
def OutageFirstRestoredCast (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x} (hn : 0 < (Model.pubOf r.1).n),
    CleanRun r → Relayed r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → PrefixKernel r b₀ → ReadyRead ep r x T →
    let sp := clock ep (Model.pubOf r.1) hn
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let a := confirmedRead r x T
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
      max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
      OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
      RunExtends r a v.target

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

end Consensus.EpbsGoldilocks.Correct

end
