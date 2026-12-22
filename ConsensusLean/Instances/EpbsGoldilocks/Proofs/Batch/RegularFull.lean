module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RegularAboveFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCastViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.UnlockFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrameFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RegularFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # G4(b): the regular FULL read

`Batch.RegularFull` on every valid excuse-free run. With `σ = b.slot + 1` and the read
`T = ts(σ + 1) + 2Δ = ts(b.slot) + 10Δ`, the read is the reader's regular tick of the slot-`σ`
batch at `T` (`onChain_of_regular_above_x`, with `x = ⟨b, FULL⟩`):
- the batch votes in the regular view, above `x` (`regularView_batch_node`), on the tally the tick
  appends (`regularClose_read`);
- the honest ballots of slots `σ` and `σ + 1` above `x` (`nextSlotBallot_above_full`), so the
  reader's locks before the tick are on `x`'s line (`readerLocks_at_tick_node` with
  `unlock_of_view_full`), the lock chain is the run's, and the anchor is on `x`'s line;
- every rooted stored lock below the record (`storedLock_le_record_atCut`);
- the read frame, with `x` in the domain (`readFrame_full`). -/

public section

namespace Consensus.EpbsGoldilocks.Batch

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Store ancestry from the finalized tip is ancestry in the store's frame. -/
private theorem anc_toFrame_full {r : (epbsSystem ep V).Run} {y : V} {K : Nat}
    {X : Beacon (Fintype.card V)}
    (h : (Reads.atCut r y K).node.fg.Anc (Reads.atCut r y K).node.fg.F X) :
    (Goldilocks.Node.frame (Reads.atCut r y K).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r y K).node).F X := by
  induction h with
  | refl => exact .refl
  | @tail P Q hFP hp ih => exact ih.tail ⟨⟨hp.1, hFP⟩, ⟨hp.2.1, hFP.tail hp⟩, hp.2.2⟩

/-- A vote supported in a head view at any cut names a block of the frame. -/
private theorem root_of_support_cut {n s : Nat} {A : State n} {Φ : Frame n}
    {a : HeadVote n} {cut : Goldilocks.AC.ETime} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have ht := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at ht
  split at ht
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (not_top_lt ht).elim

/-- **The regular FULL read** (`Batch.RegularFull`) on every valid excuse-free run. -/
theorem regularFull [ep.Stock] : RegularFull (V := V) ep := by
  classical
  intro r hv hnc i b hP _
  dsimp only
  intro hPR hB hRD hprop v hRR
  have : Nonempty V := ⟨v⟩
  obtain ⟨g, aR, hWindow⟩ := hRD
  have hD := drainedFrom_of_window hv hnc hWindow
  set T : Time := 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC with hTdef
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hs0 := proposed_slot_pos hP
  have hb := honestBlocks_of_proposal_held hv ⟨hP, hprop⟩
    (proposal_held_after hv hnc ⟨hP, hprop⟩ hs0)
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hgb : b.root ≠ ep.genesisRoot := by
    obtain ⟨o, _, item, _, _, hp⟩ := hP.2
    rw [hp]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have hgt : g ≤ 4 * r.1.ΔAC * b.slot := by simpa using gst_le_prevSlot_of_drained hD
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hTH : T ≤ r.2.horizon := hRR.2.1
  have hvT : r.2.point.HonestAt v T := hRR.2.2.1
  have honest_le : ∀ τ, τ ≤ T → r.2.point.HonestAt v τ := fun τ hτ hf =>
    hvT (r.2.point.faultyAt_mono hτ hf)
  have hts1 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 4 * r.1.ΔAC := by
    push_cast; ring
  have hts2 : 4 * r.1.ΔAC * ((b.slot + 1 + 1 : Nat) : Int) =
      4 * r.1.ΔAC * b.slot + 8 * r.1.ΔAC := by
    push_cast; ring
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  have hcut : ∀ {a c : Nat}, a ≤ c → c ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime c :=
    fun hac hc => ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono _ _
      hac hc
  obtain ⟨hfb, hPH⟩ := hB
  -- the honest ballots of slots `σ` and `σ + 1` are above `⟨b, FULL⟩`
  have hNextF := nextSlotBallot_above_full hv hnc hD (by push_cast; linarith) hfb hPH hb hPR
  obtain ⟨hfin, htick, hFΨ, hbΨ, hFxΨ, hDom⟩ := readFrame_full hv hnc hD hfb hPH hb hPR
    hNextF hRR
  -- the reader's ticks at `T - Δ` and `T`
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  have hTk : 4 * r.1.ΔAC * ((b.slot + 1 + 1 : Nat) : Int) + 2 * r.1.ΔAC = T := by
    rw [hts2]; ring
  have hTk' : 4 * r.1.ΔAC * ((b.slot + 1 + 1 : Nat) : Int) + r.1.ΔAC = T - r.1.ΔAC := by
    rw [hts2]; ring
  obtain ⟨jT, hjT⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T (by linarith) hTH hvT
    (hRR.2.2.2 T (max_le (by linarith) (by rw [hc]; linarith)) le_rfl))
  obtain ⟨kD, hkD⟩ := List.mem_iff_getElem?.mp (hv.tick_total v (T - r.1.ΔAC) (by linarith)
    (by linarith) (honest_le _ (by linarith))
    (hRR.2.2.2 _ (max_le (by linarith) (by rw [hc]; linarith)) (by linarith)))
  have hjTl : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have hkDl : kD < r.2.events.length := (List.getElem?_eq_some_iff.mp hkD).1
  have hjT1 : r.2.cutTime (jT + 1) = T := Family.evtTime_of hjT
  have hkD1 : r.2.cutTime (kD + 1) = T - r.1.ΔAC := Family.evtTime_of hkD
  have hvjT : r.2.point.HonestAt v (r.2.cutTime jT) :=
    honest_le _ ((hcut (Nat.le_succ jT) hjTl).trans hjT1.le)
  obtain ⟨hbT, hFbT⟩ := htick jT hjT
  -- the reader's store at the deadline tick holds blocks of slot at most `b.slot + 2`
  have hslotD : ∀ B ∈ (Reads.atCut r v (kD + 1)).node.fg.tree, B.slot ≤ b.slot + 2 := by
    have hb' := Family.lockSlot_atCut r hv v (show kD + 1 ≤ r.2.events.length by omega)
      (b.slot + 2) fun j hj e he _ _ => by
        have hjt : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
        have := hcut (show j + 1 ≤ kD + 1 by omega) (show kD + 1 ≤ r.2.events.length by omega)
        rw [hjt, hkD1] at this
        push_cast
        linarith
    exact (AC.lockSlot_iff.mp hb').1
  -- the locks before the regular tick are on `⟨b, FULL⟩`'s line
  have hFs := committeeHonestHalf_of_healthy_gst hv hD.healthy (σ := b.slot + 1) (by linarith)
  have hlocks := readerLocks_at_tick_node hv hnc hD.healthy hb (P := ⟨b.root, .full⟩) rfl
    (s := b.slot + 1) hFs (max_le (by linarith) (by linarith)) (by rw [hTk']; exact hkD)
    (by rw [hTk]; exact hjT) (by rw [hTk]; exact hvT) hNextF
    fun q j' hj' hq hk hqs st hr hBd hf hsub => by
      have hj'1 : r.2.cutTime (j' + 1) ≤ T :=
        (hcut (by omega) (show kD + 1 ≤ r.2.events.length by omega)).trans
          (by rw [hkD1]; linarith)
      exact unlock_of_view_full hv hnc hD hb hPH hH hgt (by linarith) (by omega)
        (honest_le _ hj'1) hq hk hqs (hfin _ (by omega) (honest_le _ hj'1) hj'1)
        (show kD + 1 ≤ r.2.events.length by omega) (honest_le _ (by rw [hkD1]; linarith)) hr hBd
        hf hsub hslotD
  -- the erased tick frame and the anchor on `⟨b, FULL⟩`'s line
  obtain ⟨hΦfin, hΦinj, -, hΦanc, hΦlc⟩ := Family.frame_wellFormed_atCut r v jT
  obtain ⟨hr, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v jT)
  have hsubT := store_subset_honestBlocks hv hjTl.le hvjT
  have hFb' : (Goldilocks.Node.frame (Reads.atCut r v jT).node).Anc
      (Goldilocks.Node.frame (Reads.atCut r v jT).node).F b := anc_toFrame_full hFbT
  have hxΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node)).tree,
      B.root = (⟨b.root, .full⟩ : Node).root := ⟨eraseBlock b, ⟨b, ⟨hbT, hFbT⟩, rfl⟩, rfl⟩
  have hanchor : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node))
      ⟨b.root, .full⟩ (AC.anchor (Family.params (Reads.atCut r v jT))
        (eraseState (Reads.atCut r v jT).node.ac)
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node)) T) ∨
      Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node))
        (AC.anchor (Family.params (Reads.atCut r v jT)) (eraseState (Reads.atCut r v jT).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node)) T) ⟨b.root, .full⟩ := by
    refine AC.anchor_comparable (AC.erase_anchored hBound _ hxΦ) fun l hl => ?_
    refine AC.live_comparable (AC.erase_injOn hr) (fun l₀ h₀ _ hr₀ => ?_) hl
    exact comparable_into_frame hv hnc hr hsubT hxΦ hr₀ (hlocks l₀ h₀)
  have hChain := AC.lockChain_of_locks_eq (A := (Reads.atCut r v jT).node.ac)
    (B := eraseState (Reads.atCut r v jT).node.ac) rfl hΦlc
  -- the regular tick's read
  have hST : slotStart r (b.slot + 1 + 1) + 2 * r.1.ΔAC = T := hTk
  obtain ⟨hLt, hsl, hlk, hlc, hS, hC, q, hq, hqk, hqs, hqf, hqh⟩ :=
    regularClose_read (s := b.slot + 1) hv hD.healthy (max_le (by
      change g ≤ 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int); linarith) (by
      change (0 : Time) ≤ 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int); linarith))
      (by rw [hST]; exact hjT) (by rw [hST]; exact hvT)
  rw [hST] at hLt hsl hlk hlc hS hC
  -- the batch votes in the regular view, above `⟨b, FULL⟩`
  have hB1 := regularView_batch_node hv hnc hD ⟨hfb, hPH⟩ hH (by linarith)
    (by linarith) hq hqk hqs (by rw [hjT1]; exact hvT) (fun c jc hc hcs hch B hB hBr => by
      obtain ⟨R, hR, hRr, T', hT', hT'r, hRT⟩ := ballotAbove_iff.mp
        (ballotAbove_of_runExtends_honest hv hnc hb (promptBallot_runExtends hv hPH hH hc hcs hch))
      rw [hinj hR hb hRr, hinj hT' hB (hT'r.trans hBr.symm)] at hRT
      exact (hfin _ hjTl (by rw [hjT1]; exact hvT) hjT1.le).trans hRT)
  rw [hqh] at hB1
  obtain ⟨hHs, hcard, hfault, hpart, hheld⟩ := hB1
  have hcandRoot : b.root ≠ ep.genesisRoot := hgb
  obtain ⟨observed, hobs, hon⟩ := onChain_of_regular_above_x (s := b.slot + 1) (status := .full)
    (eraseState (Reads.atCut r v jT).node.ac)
    (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v jT).node)) (r.2.sel (.c1 (b.slot + 1)))
    _ ⟨hΦfin, hΦinj,
      ⟨eraseBlock b, ⟨b, ⟨hbT, hFbT⟩, rfl⟩, anc_erase hFb', rfl, Or.inr (by
        change b.slot < b.slot + 1; omega)⟩, hcandRoot,
      hHs, hcard, hfault, hpart, fun k hk => by
        obtain ⟨a, ha, hka, hsup, hext, huniq⟩ := hheld k hk
        refine ⟨a, ha, hka, hsup, ?_, huniq⟩
        obtain ⟨X, hX, hXr⟩ := root_of_support_cut hsup
        obtain ⟨X₀, hX₀, rfl⟩ := hX
        exact runExtends_to_frame hv hnc hr hsubT ⟨b, ⟨hbT, hFbT⟩, rfl⟩ ⟨X₀, hX₀, hXr⟩ hext,
      hΦanc _ hxΦ, hanchor, fun l hl hr' => storedLock_le_record_atCut r v jT l hl hr',
      fun l hl => AC.comparable_live_of_anchor hΦfin hΦinj
        (AC.live_comparable_of_chain hΦinj hChain) hanchor hl,
      hFΨ, hbΨ, hFxΨ, hDom, hS, hC, hLt, hsl, hlk, hlc⟩
  obtain rfl : observed = .full := (hobs.resolve_left (by decide)).symm
  exact hon

end Consensus.EpbsGoldilocks.Batch

end
