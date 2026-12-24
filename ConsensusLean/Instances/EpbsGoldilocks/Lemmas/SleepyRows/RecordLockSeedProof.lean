module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.DeadlineClip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-!
# The lock of an optimistic record

The reader's record `c` was selected optimistically at `(j₀, q)` in its own slot `s` (a regular
selection happens in the next slot). Every AC frame of the event from the selection on holds the
block of the earlier read `x` above its finalized tip and keeps `x` in its walk domain
(`LaterRead.domain_at_call_of_ne`), which gives the held-frames and write-domain premises of
`optimistic_select_held_prefix_of_frames`. The deadline clip is `deadlineClip_of_write`, and the
selection stability of `x` is `selectionStable_of_select`, with fewer than half of the slot's
committee compromised by the committee clause's look-ahead (`committee_half_at`).
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- A node above the finalized tip of an erased call frame is named by a frame block above
the tip. -/
private theorem held_of_extends_F {y : V} {j p : Nat} {x : Node}
    (h : Extends (eraseFrame (fgBeforeCall r y j p).toFrame)
      ⟨(eraseFrame (fgBeforeCall r y j p).toFrame).F.root, .pending⟩ x) :
    ∃ X ∈ (eraseFrame (fgBeforeCall r y j p).toFrame).tree,
      (eraseFrame (fgBeforeCall r y j p).toFrame).Anc
        (eraseFrame (fgBeforeCall r y j p).toFrame).F X ∧ X.root = x.root := by
  have hr := reachable_fgBeforeCall (r := r) y j p
  obtain ⟨_, ⟨X, ⟨hX, hFX⟩, rfl⟩, hXr⟩ := root_of_extends ⟨_, AC.erase_F_mem hr, rfl⟩ h
  exact ⟨eraseBlock X, ⟨X, ⟨hX, hFX⟩, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hFX), hXr⟩

/-- **An optimistic record leaves an armed fast lock at or above the earlier read** at the cut after
its selection's event, unless that read is the record itself at FULL: a lock above `⟨C, FULL⟩` can
be clipped when the reader has not yet sampled the payload. -/
theorem LaterRead.lock_seed {y : V} {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s)
    (hopt : s = (Family.params (Reads.atCut r y j₀)).slot (evtTime r j₀))
    (hres : confirmedReadAtCut r y i ≠ (Reads.atCut r y i).node.ac.latestConfirmed ∨
      (confirmedReadAtCut r y i).status ≠ .full) :
    ∃ l ∈ (Reads.atCut r y (j₀ + 1)).node.ac.locks, l.fast = true ∧ l.slot = s ∧
      s + 2 ≤ l.expiry ∧ RunExtends r (confirmedReadAtCut r y i) l.target := by
  have ⟨hv, hnc⟩ := h.run.clean
  have hj1 : HonestCut r y (j₀ + 1) := honestCut_of_le hv h.lt_later h.cut
  obtain ⟨hlo, hhi⟩ := slot_evtTime hv hopt
  have hdom {p' : Nat} {e' : LogEntry (Family.params (Reads.atCut r y j₀))} {ℓ'} (hp : q ≤ p')
      (he' : (eventLog r y j₀)[p']? = some e') (hc' : e'.cut = .ac ℓ') {A'}
      (hA' : AC.GrowsPayload (eraseState e'.acPre) A') :=
    h.domain_at_call_of_ne hres le_rfl h.lt_later he' (fun _ => hp) hc' hA'
  obtain ⟨e, he, ℓ, hℓ, ⟨qt, hqt, hk, hqs, -⟩ | ⟨-, U, hU, hsel⟩⟩ :=
    slottedConfirmation_iff.mp h.selected
  · -- a regular selection of slot `s` happens at `ts(s + 1) + 2Δ`, in slot `s + 1`
    linarith [hqs ▸ logged_regular_time hv he hℓ hqt hk, r.1.ΔAC_pos]
  -- the frames of the event hold the read's block from the selection on
  have hA : ∀ p' (e' : LogEntry (Family.params (Reads.atCut r y j₀))) ℓ', q ≤ p' →
      (eventLog r y j₀)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree, (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧
        X.root = (confirmedReadAtCut r y i).root := by
    intro p' e' ℓ' hp he' hc'
    have h := (hdom hp he' hc' (AC.GrowsPayload.refl _)).1
    rw [acCall_frame_eq_replay he' hc'] at h ⊢
    exact held_of_extends_F h
  -- the read is below the record in the selection's frame
  have hxcΦ : Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i)
      (Reads.atCut r y i).node.ac.latestConfirmed := by
    have hcΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree,
        B.root = (Reads.atCut r y i).node.ac.latestConfirmed.root := by
      simp only [Confirmation.optimisticSelect] at hsel
      split at hsel
      · obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hsel).1.1
        exact ⟨B, hB, hBr⟩
      · contradiction
    obtain ⟨X, hX, -, hXr⟩ := hA q e ℓ le_rfl he hℓ
    rw [acCall_frame_eq_replay he hℓ] at hX hcΦ ⊢
    exact frame_extends_of_runExtends (honestBlocks_root_inj h.run.clean)
      (reachable_fgBeforeCall (r := r) y j₀ q) (fgBeforeCall_honestBlocks hv hj1.1 hj1.2)
      ⟨X, hX, hXr⟩ hcΦ h.le_record
  have hD : WriteDomain r y j₀ q (confirmedReadAtCut r y i) := writeDomain_iff.mpr
    fun p' e' ℓ' hp he' hc' _ _ _ _ _ A' hA' => (hdom hp he' hc' hA').2
  -- the selection is stable: fewer than half of the committee is compromised by the look-ahead
  have hth := (evtTime_bounds hv (Nat.lt_of_succ_le hj1.1)).2
  have hHalf := committee_half_at h.run y h.slot_le hlo hhi hth
  subst hopt
  have hd : evtTime r j₀ ≤ min (evtTime r j₀ + 5 * r.1.ΔAC) r.2.horizon :=
    le_min (by linarith [r.1.ΔAC_pos]) hth
  obtain ⟨l, hl, hf, hls, hle, hxl, -⟩ := optimistic_select_held_prefix_of_frames hv hnc he hℓ
    hj1.2 hU hsel hxcΦ (selectionStable_of_select hv hnc he hℓ hj1.2 hU hsel hxcΦ hd hHalf) hD
    (deadlineClip_of_write hv he hℓ hj1.2 hU _) hA
  exact ⟨l, hl, hf, hls, hle, hxl⟩

/-- **A same-slot read that is not a FULL record is covered by the record's lock.** -/
theorem LaterRead.coveringLock_of_ne {y : V} {i k j₀ q s : Nat} (h : LaterRead r s₀ y i k j₀ q s)
    (hs : SameSlotRead r y k j₀ s)
    (hres : confirmedReadAtCut r y i ≠ (Reads.atCut r y i).node.ac.latestConfirmed ∨
      (confirmedReadAtCut r y i).status ≠ .full) :
    CoveringLock r y k (confirmedReadAtCut r y i) := by
  obtain ⟨l, hl, -, hls, hle, hxl⟩ := h.lock_seed hs.slot hres
  exact h.coveringLock_of_seed hs hres hl hls hle hxl

end Consensus.EpbsGoldilocks

end
