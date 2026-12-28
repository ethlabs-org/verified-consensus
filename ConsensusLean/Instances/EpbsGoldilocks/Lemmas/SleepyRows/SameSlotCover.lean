module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainInput
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry

/-! # A same-slot lock covers the earlier read at the later cut

Let the reader's record be an optimistic selection of its own slot `s`, read again before the next
slot's cutoff (`SameSlotRead`). A lock of slot `s` above the earlier read `x`, expiring no earlier
than `s + 2`, survives every AC call of the reader up to the later cut
(`LaterRead.call_keeps_lock`): `x` is in the call's walk domain above its floor, the lock target is
held by the call's store (`entry_lock_held`), and the call's slot is at most `s + 1`
(`clock_ge_of_event`). `LaterRead.sameSlot_lock` folds this step over the call log. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A reader whose clock is before the cutoff of slot `s + 1` is at most in that slot. -/
theorem clock_slot_le {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V}
    {k s : Nat} (hk : k ≤ r.2.events.length)
    (h : (Reads.atCut r y k).time < 4 * r.1.ΔAC * s + 6 * r.1.ΔAC) :
    (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ s + 1 := by
  obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hk
  by_contra! hn
  have h2 : 4 * r.1.ΔAC * ((s + 2 : Nat) : Int) ≤ (Reads.atCut r y k).time :=
    (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0 _).mpr
      (by exact_mod_cast hn)
  push_cast at h2
  linarith [r.1.ΔAC_pos]

/-- `runExtends_to_frame` with the target only held by the store: it is above the frame's root,
since the path starts at a frame node. -/
theorem runExtends_to_frame_of_held {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ HonestBlocks r)
    {x y : Node} (hx : ∃ X ∈ st.toFrame.tree, X.root = x.root)
    (hy : ∃ Y ∈ st.tree, Y.root = y.root) (h : RunExtends r x y) :
    Extends (eraseFrame st.toFrame) x y := by
  obtain ⟨X, hX, hXr⟩ := hx
  obtain ⟨Y, hY, hYr⟩ := hy
  exact runExtends_to_frame clean.1 clean.2 hr hsub ⟨X, hX, hXr⟩ ⟨Y, ⟨hY, hX.2.trans
    (Store.anc_of_honest (honestBlocks_coherent clean) hr hsub (honest_anc_of_runExtends clean.1
      clean.2 h (hsub hX.1) hXr (hsub hY) hYr) hY)⟩, hYr⟩ h

namespace LaterRead

variable {r : (epbsSystem ep V).Run} {s₀ : Start} {y : V} {i k j₀ q s : Nat}

/-- **A lock above the earlier read, unexpired at the later cut, covers it there.** -/
theorem coveringLock (h : LaterRead r s₀ y i k j₀ q s) {l : Lock}
    (hl : l ∈ (Reads.atCut r y k).node.ac.locks)
    (hexp : (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time ≤ l.expiry)
    (hxl : RunExtends r (confirmedReadAtCut r y i) l.target) :
    CoveringLock r y k (confirmedReadAtCut r y i) := by
  have hchain := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  exact coveringLock_iff.mpr ⟨l, hl, hexp, extends_of_eraseFrame (runExtends_to_frame_of_held
    h.run.clean hchain.1 (fun _ hB => honestBlocks_of_cut h.run.clean.1 h.cut hB) h.rooted
    (hchain.2.2.1 _ hl) hxl)⟩

/-- **One call keeps a lock above the earlier read**, if the read is in the call's walk domain, the
lock is unexpired and the call is at most one slot after it. -/
theorem call_keeps_lock (h : LaterRead r s₀ y i k j₀ q s) {j p : Nat} (hjk : j < k)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    (hdom : let Φ := eraseFrame ℓ.frame
      Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r y i) ∧
        AC.domain (Family.params (Reads.atCut r y j)) (eraseState e.acPre) Φ Φ.tree
          (confirmedReadAtCut r y i))
    {l : Lock} (hl : l ∈ e.acPre.locks) (hxl : RunExtends r (confirmedReadAtCut r y i) l.target)
    (hexp : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry)
    (hbatch : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 1) :
    ∃ w, {l with target := w} ∈ e.acPost.locks ∧
      Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) w := by
  have hv := h.run.clean.1
  have hj1 : HonestCut r y (j + 1) := honestCut_of_le hv (by omega) h.cut
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  obtain ⟨hFa, hD⟩ := hdom
  have hframe := acCall_frame_eq_replay he hℓ
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hal : Extends (eraseFrame ℓ.frame) (confirmedReadAtCut r y i) l.target := by
    rw [hframe] at hFa ⊢
    obtain ⟨_, ⟨X, hX, rfl⟩, hXr⟩ := root_of_extends ⟨_, AC.erase_F_mem hr, rfl⟩ hFa
    exact runExtends_to_frame_of_held h.run.clean hr
      (fgBeforeCall_honestBlocks hv hj1.1 hj1.2) ⟨X, hX, hXr⟩
      (entry_lock_held hv y j p e he _ hl) hxl
  obtain ⟨w, hxw, hw⟩ := armed_lock_call (t := evtTime r j) self ℓ.call
    (hframe ▸ AC.erase_finite hr) (hframe ▸ AC.erase_injOn hr) (hframe ▸ AC.erase_F_mem hr)
    hFa hD hl hexp hal hbatch
  rw [hstep] at hw
  exact ⟨w, hw, hxw⟩

end LaterRead

end Consensus.EpbsGoldilocks

end
