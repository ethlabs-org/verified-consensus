module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.FinalWindow
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

public section

/-! # Timing of the final window

Leaders that come in time give the progress that healing needs, and the last proposal of a window
reaches every reader one delay later. -/

namespace Consensus.EpbsGoldilocks

open Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- **A run that is led in time has the progress of the available output**, as long as a whole
window still fits. -/
theorem available_of_ledInTime {L : Nat} {X : ℕ+} {g stop : Time} (led : RunLedInTime r L X g)
    (h : stop + (L : Time) * (4 * r.1.ΔAC) ≤ r.2.horizon) :
    (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .available X
      ((epbsSystem ep V).ready (epbsContract ep) g r) stop r := by
  refine PatternRecurrence.mono (LedInTime.single led) le_rfl ?_
  change stop ≤ min r.2.horizon r.2.horizon - (L : Time) * (4 * r.1.ΔAC)
  rw [min_self]
  linarith only [h]

/-- At the exact relay deadline the accepting event precedes the reader's call.
Normalize the deadline at both the consuming call and possible processing calls. -/
theorem finalRelay_at_deadline {g z : Time} {x y : V} {i j : Nat}
    {B : Beacon (Fintype.card V)} (net : NetService r g z)
    (hx : r.2.point.HonestAt x (evtTime r i)) (accept : AcceptAt r x i B)
    (hg : g ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (call : IsCall r y j) (hz : evtTime r j ≤ z)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (normalized : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j)
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    ∃ k < j, AcceptAt r y k B ∧ evtTime r k < evtTime r i + r.1.ΔAC := by
  obtain ⟨k, hk, hB, htime⟩ := NetService.relay r net hx accept hg hy call hz
    (normalized j le_rfl).le hfloor
  rw [normalized k hk] at htime
  exact ⟨k, lt_of_le_of_ne hk (fun he => (lt_irrefl _ (he ▸ htime))), hB, ht ▸ htime⟩

end Consensus.EpbsGoldilocks

end
