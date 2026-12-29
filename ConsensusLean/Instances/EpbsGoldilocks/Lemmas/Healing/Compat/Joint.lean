module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # What an emitted HEAD names, and the times of a run

* The walk's head, and the target of an emitted HEAD, name a block of the frame, if the frame holds
  its root. So the voter holds the target of its HEAD after the event.
* The blocks that honest nodes hold are among the blocks that some node holds.
* Cut times are monotone, and an event's time lies within the run. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

variable {r : (epbsSystem ep V).Run}

/-! ### The held-block universe -/

theorem honestBlocks_subset_held : HonestBlocks r ⊆ HeldBlocks r :=
  fun _ ⟨y, j, _, _, _, _, _, hB⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hB⟩

/-! ### The target of an emitted ballot names a frame block -/

section Target

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The walk's head names a block of the frame when the frame holds its root `F`. -/
theorem walk_root_mem (A : State sp.n) (Φ : Frame sp.n) (t : Time) (hF : Φ.F ∈ Φ.tree)
    (proposer : Bool) : ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t proposer).2.1.root := by
  classical
  unfold AC.walk
  dsimp only
  have hb := fun x => (AC.beacon_mem (sp := sp) (Φ := Φ) x).elim id (fun h => h ▸ hF)
  exact root_of_extends ⟨_, hb _, rfl⟩ (headWalk_extends _ _ _ _ _ _ _ _ (hb _))

/-- **An emitted HEAD's target names a block of the frame** when the frame holds its root `F`:
the target presents the walk's head, a deepest ready ancestor of it, or `⟨F, PENDING⟩`. -/
theorem tryHead_target_root (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : Φ.F ∈ Φ.tree) : ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ h : HeadVote sp.n,
      e.msg = .head h → ∃ B ∈ Φ.tree, B.root = h.target.root := by
  classical
  have hW := walk_root_mem A Φ t hF false
  intro e he h hm
  unfold AC.tryHead at he
  dsimp only at he
  generalize AC.walk sp A Φ t false = w at hW he
  obtain ⟨U, H, d⟩ := w
  dsimp only at hW he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hm
  split_ifs
  · obtain ⟨B, hB, hr⟩ := hW
    exact ⟨B, hB, hr⟩
  · generalize hy : Confirmation.deepest Φ _ = y
    cases y with
    | none => exact ⟨Φ.F, hF, rfl⟩
    | some y =>
      obtain ⟨B, hB, hr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (Confirmation.deepest_spec hy).1.1
      exact ⟨B, hB, hr⟩
end Target

/-- **An emitted HEAD's target is held by the voter after the event**: the target names a block
of the cast frame (`tryHead_target_root`, `cast_frame_F_mem`), held in the AC block list after
the event (`cast_frame_blocks`), which mirrors the FG store (`blockCorrespondence_atCut`). -/
theorem emitted_target_held (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ T ∈ (Reads.atCut r v (j + 1)).node.fg.tree, T.root = h.target.root := by
  have hF := cast_frame_F_mem r hv hq hh
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hh
  obtain ⟨B, hB, hBr⟩ := tryHead_target_root A q.frame q.time self hF e he h hm
  obtain ⟨u, hu⟩ := cast_frame_blocks r hv hq hh B hB
  have hc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v (j + 1))).2.1
  rcases hu with hu | hu
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (congrArg (fun X : Beacon (Fintype.card V) => X.root) hDe).trans hBr⟩
  · obtain ⟨D, hD, hDe⟩ := hc _ _ hu
    exact ⟨D, hD, (root_of_erase hDe).trans hBr⟩

/-! ### Emission times -/

/-- Cut times are monotone within the execution. -/
theorem cutTime_le (hv : (epbsSystem ep V).Valid r) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ r.2.events.length) : r.2.cutTime a ≤ r.2.cutTime b :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono a b hab hb

/-- An event's time is within the run. -/
theorem evtTime_bounds (hv : (epbsSystem ep V).Valid r) {i : Nat} (hi : i < r.2.events.length) :
    0 ≤ evtTime r i ∧ evtTime r i ≤ r.2.horizon := by
  simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hi]
  exact (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hi)

end Consensus.EpbsGoldilocks

end
