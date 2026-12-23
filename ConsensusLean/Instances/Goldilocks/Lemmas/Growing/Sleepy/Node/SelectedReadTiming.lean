module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read timing

Calendar calls are located by their actual offsets, not by a stock handler.
The latest view supplies a completed earlier tick and excludes later restarts.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Selected honest cut laws identify the AC projection at an observation. -/
theorem selected_read_ac_state
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.projAC.upTo t).state y i = (tr.state y i).ac := by
  have h := Compose.projAC_stateWith (hrun.upTo ht) hy i
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr y hi] at h

/-- A selected tick contains an actual AC tick at its own local offset. -/
theorem selected_tick_ac_call (hcal : Compose.TickCalendar labels)
    {y : Fin sp.n} {j : Nat} {t : Time}
    (hg : tr.TickAtWith labels y j t) :
    ∃ k, j ≤ k ∧ ∃ ell, tr.projAC.CallAt y k ell ∧ ell.call = .tick ∧ tr.time k = t := by
  obtain ⟨x, due, hg⟩ := hg
  have hm : false ∈ Compose.calendarCalls (labels y j t (.tick x due)) := by
    rw [Compose.tickCalendar_iff] at hcal
    rw [hcal y j t x due]
    simp
  obtain ⟨ell, hm, he⟩ := (Compose.calendarCalls_mem _ false).mp hm
  obtain ⟨off, ho, hoff⟩ := List.getElem_of_mem hm
  obtain ⟨hc, ht⟩ := Compose.group_cutWith hg
    (List.getElem?_eq_some_iff.mpr ⟨ho, hoff⟩)
  exact ⟨j + off, Nat.le_add_right _ _, ell, Compose.projAC_callAt.mpr hc, he, ht⟩

end Consensus.Goldilocks.Generic

end
