module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StatusSelection
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWindow
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net

/-! # The score view of a same-slot read covers the record

From the cutoff of the selection's slot on, the reader scores the ballots that its optimistic
selection counted, so that quorum covers the record. -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- A resolved supporter at the optimistic selection is still held and resolved above
the selection at a later honest cut, if the reader did not restart and the selection is
rooted in the later frame. The block and envelope receipts need not be served again. -/
theorem optimistic_supporter_atCut {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {y : V} {j k : Nat} (hjk : j + 1 ≤ k) (hk : HonestCut r y k)
    (hno : ∀ i, j + 1 ≤ i → i < k → ∀ w, r.2.events[i]? ≠ some (.restart y w))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j) (hkind : q.kind = .optimistic)
    {x : Node} {a : HeadVote (Fintype.card V)} (ha : a ∈ q.heads.support)
    (he : Extends q.frame x a.target) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (∃ X ∈ Φ.tree, X.root = x.root) →
    let W := L.node.ac.headView Φ q.slot ⊤
    a ∈ W.held ∧ a ∈ W.support ∧ Extends Φ x a.target := by
  intro L Φ hx W
  have hj : j < r.2.events.length := by have := hk.1; omega
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hkind)
  obtain ⟨u, hu, hs⟩ := hpool a ha
  have huk := Family.heads_persist hv y hjk hno _ hu
  have hpost := (honestCut_of_le hv hjk hk).2
  have hxe := runExtends_of_tally hv hj hpost hq he
  obtain ⟨⟨B, hB, hBr, hBs, hBp⟩, ⟨C, w, hC, hCr⟩, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq) hkind a ha
  obtain ⟨Y, hY, rfl⟩ := (tally_frame_retained r.2 hv y j hj q hq).2 hB
  have hYL := held_atCut_mono y hjk hY
  obtain ⟨X, ⟨hX, hFX⟩, hXr⟩ := hx
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have heL := extends_store_of_run_valid hv hnc hk hxe ⟨Y, hYL, hBr⟩
  have heX : Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ ⟨X.root, x.status⟩ a.target := by
    rw [hXr]
    exact heL
  obtain ⟨Z, hZ, hZr, hXZ⟩ := anc_of_extends hinj hX heX
  have hZY : Z = Y := hinj hZ hYL (hZr.trans hBr.symm)
  rw [hZY] at hXZ
  have hYΦ : Y ∈ Φ.tree := ⟨hYL, hFX.trans hXZ⟩
  refine ⟨mem_headView_top_held huk hs, ?_, ?_⟩
  · refine mem_headView_top_support.mpr ⟨⟨u, huk, hs⟩, ?_⟩
    unfold State.headStamp
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Y, hYΦ, hBr, hBs, hBp⟩)]
    have hblocks {E t} (h : (E, t) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) :
        (E, t) ∈ L.node.ac.blocks := Family.blocks_persist hv y hjk h
    have next (t : Time) : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have hblock : State.stamp L.node.ac.blocks (fun B => B.root = a.target.root) < ⊤ := by
      rcases hC with h | h <;>
        exact (stamp_lt_of_entry (d := w + 1) (hblocks h) hCr (next w)).trans_le le_top
    unfold State.targetStamp
    split
    · rename_i hf
      obtain ⟨E, t, hE, D, z, hD, hDr, hED⟩ := hfull hf
      refine max_lt hblock ((stamp_lt_of_entry (d := t + 1)
        (envelope_mono r.2 hv y hjk hk.1 hE) ?_ (next t)).trans_le le_top)
      rcases hD with h | h
      · exact ⟨D, z, hblocks h, hDr, hED⟩
      · exact ⟨eraseBlock D, z, hblocks h, hDr, hED⟩
    · exact hblock
  · exact extends_of_eraseFrame (runExtends_to_frame (L := L) hv hnc hr
      (store_subset_honestBlocks hv hk.1 hk.2) ⟨X, ⟨hX, hFX⟩, hXr⟩ ⟨Y, hYΦ, hBr⟩ hxe)

open Classical in
/-- **From the cutoff of its slot on, a same-slot read scores the selection's optimistic tally.**
Its awake window excludes a restart since the selection, so the supporters are still held and
resolved above the selection (`optimistic_supporter_atCut`). They are three quarters of the
committee, and an equivocator among them is compromised at the read, within the slot's committee
look-ahead (`sleepy_committee_faults`). -/
theorem LaterRead.cover_after_cutoff {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {s₀ : Start} {y : V} {i k j p s : Nat}
    (h : LaterRead r s₀ y i k j p s) (hsame : SameSlotRead r y k j s)
    (hrec : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hlo : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time) :
    ReadWildcardCover r y k (confirmedReadAtCut r y i) := by
  have sleepy := h.run
  have hv := sleepy.clean.1
  have hk := h.later
  have hhi := hsame.cut_le
  have hclockHi := hsame.clock_lt
  have hΔ := r.1.ΔAC_pos
  have hc : SlottedConfirmation r y j p s (confirmedReadAtCut r y i) := hrec ▸ h.selected
  have hH : r.2.cutTime k ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon k hk.1
  obtain ⟨hpos, q, hq, hkind, hqs, hconf⟩ :=
    hc.optimistic hv (by linarith [hc.before_cutoff hv hsame.slot])
  have hno : ∀ i, j + 1 ≤ i → i < k → ∀ w, r.2.events[i]? ≠ some (.restart y w) := by
    intro i hji hik w hi
    have ht : evtTime r i = w := evtTime_of_getElem hi
    have hrew := ready_restart_event_le hv ⟨(evtTime_nonneg hv i).trans (cutTime_le hv hik hk.1),
      hH, hk.2⟩ hi (ht ▸ cutTime_le hv hik hk.1)
    have hlow := (slottedConfirmation_time hv hc).1.trans
      (evtTime_mono hv (show j ≤ i by omega) (List.getElem?_eq_some_iff.mp hi).1)
    rw [ht] at hlow
    have hstart : 0 < 4 * r.1.ΔAC * (s : Int) := by positivity
    exact (not_lt_of_ge hrew) (max_lt hstart (by linarith) |>.trans_le hlow)
  -- the committee, and its faults at the read
  have hsel := headSeats_card hv s
  have hclock : (Reads.atCut r y k).time ≤ r.2.cutTime k := by
    obtain ⟨-, -, ht, -, -⟩ := Family.key_time_queuedHeads r hv y hk.1
    cases k <;> exact ht
  have hfaults := sleepy_committee_faults sleepy y h.slot_le (by linarith [hclock.trans hH])
  -- the read scores the selection's batch
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let L := Reads.atCut r y k
  have hw := (scoreView_eq (sp := Family.params L) L.node.ac (Goldilocks.Node.frame L.node)
    (m := m) hlo (show L.time < 4 * r.1.ΔAC * (m + 2 : Nat) + 2 * r.1.ΔAC by
      change L.time < _ at hclockHi
      push_cast at hclockHi ⊢
      linarith)).1
  rw [readWildcardCover_iff]
  dsimp only
  rw [hw]
  let W := L.node.ac.headView (Goldilocks.Node.frame L.node) (m + 1) ⊤
  obtain ⟨hQ, hS⟩ := optimistic_quorum (r := r) hkind hconf
  let S := (optimisticSupporters q (confirmedReadAtCut r y i)).image Ballot.signer
  have hCarry : ∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧
      Extends (Goldilocks.Node.frame L.node) (confirmedReadAtCut r y i) c.target := by
    intro v hvS
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvS
    obtain ⟨hh, hs, he⟩ := optimistic_supporter_atCut hv sleepy.clean.2 h.lt_later h.cut hno hq
      hkind (hS a ha).1 (hS a ha).2 h.rooted
    rw [hqs] at hh hs
    exact ⟨a, hh, rfl, hs, he⟩
  have seat : W.participants ⊆ r.2.sel (.c1 (m + 1)) := by
    intro v hvp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvp
    obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) ht
  have part (v) (hv' : v ∈ S) : v ∈ W.participants :=
    let ⟨c, hc, hcv, _⟩ := hCarry v hv'
    Finset.mem_image.mpr ⟨c, hc, hcv⟩
  refine ⟨S, S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card,
    (Nat.add_le_add_right (Finset.card_le_card seat) _).trans_lt
      (optimistic_cover_margin _ (r.2.sel (.c1 (m + 1))) _ (by rwa [hsel]) ?_),
    fun v hv' => ⟨part v hv', .inr (hCarry v hv')⟩, fun v hv' he => Finset.mem_filter.mpr ⟨hv', he⟩⟩
  rw [hsel]
  refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun v hvE => ?_)).trans_lt hfaults
  obtain ⟨hvS, hvE⟩ := Finset.mem_filter.mp hvE
  refine Finset.mem_filter.mpr ⟨seat (part v hvS), fun hh => hvE.not_ge
    (Finset.card_le_one.mpr fun a ha b hb => ?_)⟩
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha.1
  obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held hb.1
  exact pool_ballot_unique hv hk.1 ht hu (ha.2.trans hb.2.symm) (hs.trans hbs.symm)
    (ha.2 ▸ honestAt_of_le (le_min hhi hH) hh)

end Consensus.EpbsGoldilocks

end
