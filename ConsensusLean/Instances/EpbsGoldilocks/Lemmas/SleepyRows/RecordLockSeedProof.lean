module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The lock of an optimistic record

A resolved supporter either names the FULL node itself, with a binding envelope, or extends
it through a stored child. In both cases the selecting call already has the payload, even
when it is the very call receiving the envelope. Carry readiness and the lock together. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
  {s₀ : Start} {y : V} {i k j q s : Nat}

/-- Every envelope has its sample even inside an event. -/
private theorem stamped_post (hv : (epbsSystem ep V).Valid r) (hj : j < r.2.events.length)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[q]? = some e) :
    ∀ x ∈ e.acPost.envelopes, e.acPost.sampled x.1 := by
  let stamped := fun (es : List (Envelope (Fintype.card V) × Time))
      (os : List (SampleObs × Time)) =>
    ∀ x ∈ es, ∃ t, (x.1.stampId, t) ∈ os
  have step : ∀ (p : Nat) (f : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some f → stamped f.acPre.envelopes f.acPre.observations →
      stamped f.acPost.envelopes f.acPost.observations := by
    intro p f hf h x hx
    by_cases hold : x ∈ f.acPre.envelopes
    · obtain ⟨t, ht⟩ := h x hold
      exact ⟨t, (entry_payload_step hv y (List.mem_of_getElem? hf)).2 _ ht⟩
    cases hc : f.cut with
    | fg g => exact (hold ((entry_fg_payload y (List.mem_of_getElem? hf) hc).1 ▸ hx)).elim
    | ac ℓ =>
      obtain ⟨self, hs⟩ := eventLog_ac_step r hv (List.mem_of_getElem? hf) hc
      have hpost := congrArg Prod.fst hs
      dsimp only at hpost
      rw [← hpost] at hx ⊢
      cases hcall : ℓ.call <;> rw [hcall] at hx
      case message m =>
        let sp := Family.params (Reads.atCut r y j)
        let A := AC.receive sp (eraseState f.acPre) (evtTime r j) m
        let W := (AC.tryHead sp (AC.optimistic sp A (eraseFrame ℓ.frame) (evtTime r j))
          (eraseFrame ℓ.frame) (evtTime r j) self).1
        change x ∈ W.envelopes at hx
        change ∃ t, (x.1.stampId, t) ∈ W.observations
        rw [show W.envelopes = A.envelopes from
          (tryHead_envelopes ..).trans (optimistic_envelopes ..)] at hx
        rw [show W.observations = A.observations from
          (tryHead_observations ..).trans (optimistic_observations ..)]
        obtain ⟨_, _, _, _, _, hr, -, -, -, hE, -⟩ := AC.receive_eq
          (Family.params (Reads.atCut r y j)) (eraseState f.acPre) (evtTime r j) m
        unfold A sp at hx ⊢
        rw [hr] at hx ⊢
        exact (hE x ((List.mem_append.mp hx).resolve_right hold)).2.2.2
      case tick =>
        have ht := tick_envelopes (Family.params (Reads.atCut r y j)) (eraseState f.acPre)
          (eraseFrame ℓ.frame) (evtTime r j) self
        rw [show ((epbsAC (Family.params (Reads.atCut r y j))).step self f.acPre ℓ.frame
          (evtTime r j) .tick).1.envelopes = f.acPre.envelopes from ht] at hx
        exact (hold hx).elim
      case block B =>
        apply False.elim; apply hold
        exact (show ((epbsAC (Family.params (Reads.atCut r y j))).step self f.acPre ℓ.frame
          (evtTime r j) (.block B)).1.envelopes =
          f.acPre.envelopes from (tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans
            (by split <;> rfl))) ▸ hx
      case proposal =>
        apply False.elim; apply hold
        change x ∈ (AC.proposal (Family.params (Reads.atCut r y j)) (eraseState f.acPre)
          (eraseFrame ℓ.frame) (evtTime r j)).1.envelopes at hx
        unfold AC.proposal at hx
        dsimp only at hx
        split at hx <;> exact hx
      all_goals exact (hold hx).elim
  exact step q e he ((eventLog_payload_forward (r := r) y j (P := fun _ => stamped)
    (envelope_stamped r.2 hv y hj.le) step).2 q e he)

/-- The block witnessing a finite stamp comes from the same store as the call's frame. -/
private theorem post_blocks (hv : (epbsSystem ep V).Valid r)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[q]? = some e) :
    e.acPost.blocks ⊆ (Reads.atCut r y (j + 1)).node.ac.blocks := by
  let tr := (logChain_atCut (r := r) y j).read (g := State.blocks) fun _ _ h => by
    simp only [bare, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.1
  have h := tr.forward (P := fun p bs => (∀ x ∈ bs, eraseBlock x.1 = x.1) ∧
    (q < p → e.acPost.blocks ⊆ bs)) 0 ⟨Family.blocks_erased hv y j, by omega⟩ (by
      intro p f hf hp
      rw [Nat.zero_add] at hp ⊢
      have hstep : f.acPre.blocks ⊆ f.acPost.blocks ∧
          ∀ x ∈ f.acPost.blocks, eraseBlock x.1 = x.1 := by
        cases hc : f.cut with
        | fg g => rw [tr.fg_eq (List.mem_of_getElem? hf) hc]; exact ⟨List.Subset.refl _, hp.1⟩
        | ac ℓ =>
          obtain ⟨self, hs⟩ := eventLog_ac_step r hv (List.mem_of_getElem? hf) hc
          obtain ⟨-, hm, hr⟩ := AC.ob_step f.acPre ℓ.frame (evtTime r j) self ℓ.call hp.1
          rw [hs] at hm hr
          exact ⟨fun _ h => hm _ h, fun x h => (hr x h).1⟩
      refine ⟨hstep.2, fun hq => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with lt | rfl
      · exact List.Subset.trans (hp.2 lt) hstep.1
      · cases he.symm.trans hf; exact List.Subset.refl _)
  exact h.1.2 (by rw [Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp he).1)

open Classical in
/-- The record's own payload is present at the selection, including a terminal FULL vote. -/
private theorem selected_ready (h : LaterRead r s₀ y i k j q s)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[q]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    (hB : eraseBlock X ∈ (eraseFrame ℓ.frame).tree)
    (hb : e.acPost.blocks = U.blocks) (hen : e.acPost.envelopes = U.envelopes)
    (hsel : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some ⟨X.root, .full⟩) :
    ReadyPayload X e.acPost.holds e.acPost.sampled id := by
  have hv := h.run.clean.1
  have hj := honestCut_of_le hv h.lt_later h.cut
  have hpos : 0 < (Family.params (Reads.atCut r y j)).committeeSize :=
    lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos
  have hQ := Confirmation.actual_quorum_of_optimisticSelect hsel .refl
  have hcard := Nat.pos_of_mul_pos_left ((Nat.mul_pos (by decide : 0 < 3) hpos).trans_le hQ)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
  obtain ⟨b, hb', -, hpath, -⟩ := Compat.mem_actual ha
  by_cases hn : (⟨X.root, .full⟩ : Node) = b.target
  · have hs := (AC.mem_read_support.mp hb').2
    obtain ⟨E, t, hE, -, D, u, hD, hDr, hbind⟩ := (AC.headStamp_lt_iff.mp hs).2.2
      (by rw [← hn])
    rw [← hb] at hD
    rw [← hen] at hE
    obtain ⟨Y, hY, rfl⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (j + 1))).2.1
      _ _ (post_blocks hv he hD)
    obtain rfl : Y = X := honestBlocks_root_inj h.run.clean (honestBlocks_of_cut hv hj hY) hX
      (by rw [← hn] at hDr; exact hDr)
    exact ⟨E, ⟨t, hE⟩, hbind, stamped_post hv hj.1 he _ hE⟩
  · have hr := armed_call_ready_below hv he hc hpath hn _ hB .refl
    have hg := entry_payload_step hv y (List.mem_of_getElem? he)
    exact readyPayload_mono (A := e.acPre) (C := X) hr hg.1 hg.2

open Classical in
/-- The selecting call leaves the lock above the earlier read. A HEAD attempt may clip the
lock, but the earlier read is in the domain of that attempt. -/
private theorem selection_lock (h : LaterRead r s₀ y i k j q s) (hs : SameSlotRead r y k j s)
    {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    (hXr : X.root = (confirmedReadAtCut r y i).root)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[q]? = some e) :
    (confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed →
      (confirmedReadAtCut r y i).status = .full →
        ReadyPayload X e.acPost.holds e.acPost.sampled id) ∧
    ∃ l ∈ e.acPost.locks, l.slot = s ∧ s + 2 ≤ l.expiry ∧
      RunExtends r (confirmedReadAtCut r y i) l.target := by
  have hv := h.run.clean.1
  have hj := honestCut_of_le hv h.lt_later h.cut
  obtain ⟨e', he', ℓ, hc, hcase⟩ := slottedConfirmation_iff.mp h.selected
  cases he.symm.trans he'
  rcases hcase with ⟨qt, hqt, hk, hqs, -⟩ | ⟨-, U, hU, hsel⟩
  · linarith [hqs ▸ logged_regular_time hv he hqt hk, (slot_evtTime hv hs.slot).2, r.1.ΔAC_pos]
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let W := AC.optimistic sp U Φ t
  have ht : t < sp.ts (sp.slot t) + 2 * sp.Δ := by
    unfold Confirmation.optimisticSelect at hsel
    dsimp only at hsel
    split at hsel
    · rename_i hg; exact hg.2.2
    · cases hsel
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hpost : e.acPost = W ∨ e.acPost = (AC.tryHead sp W Φ t self).1 := by
    rcases hU with ⟨a, ha, b, _, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
    · have hp := AC.step_head_emit (A := e.acPre) (Ψ := ℓ.frame) self ht ℓ.call a
        (by rw [hstep]; exact ha)
      rw [hstep] at hp; exact Or.inl hp
    · rw [hm] at hstep; exact Or.inr (congrArg Prod.fst hstep).symm
    · rw [hB] at hstep; exact Or.inr (congrArg Prod.fst hstep).symm
  have fields : e.acPost.blocks = W.blocks ∧ e.acPost.envelopes = W.envelopes ∧
      e.acPost.observations = W.observations := by
    rcases hpost with hp | hp <;> rw [hp]
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨AC.tryHead_blocks .., tryHead_envelopes .., tryHead_observations ..⟩
  have hf := acCall_frame_eq_replay he hc
  have hr := reachable_fgBeforeCall (r := r) y j q
  have hsub := fgBeforeCall_honestBlocks hv hj.1 hj.2 (p := q)
  obtain ⟨C, hC, hFC, hCr⟩ := slotted_root_in_store hv h.selected
  have hmem : eraseBlock C ∈ Φ.tree := by unfold Φ; rw [hf]; exact ⟨C, ⟨hC, hFC⟩, rfl⟩
  have ready : confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed →
      (confirmedReadAtCut r y i).status = .full →
        ReadyPayload X e.acPost.holds e.acPost.sampled id := by
    intro heq hfull
    have hCX : C = X := honestBlocks_root_inj h.run.clean (hsub hC) hX
      (hCr.trans ((congrArg Node.root heq).symm.trans hXr.symm))
    subst C
    refine selected_ready h he hc hX hmem (fields.1.trans (AC.optimistic_blocks ..))
      (fields.2.1.trans (optimistic_envelopes ..)) ?_
    rw [hXr, ← hfull, heq]; exact hsel
  refine ⟨ready, ?_⟩
  obtain ⟨l, hl, hy, hls, hle⟩ := AC.lockP_optimistic_of_select
    (P := fun l => l.target = (Reads.atCut r y i).node.ac.latestConfirmed ∧ l.slot = s ∧
      s + 2 ≤ l.expiry) hsel fun ex hex => ⟨rfl, hs.slot.symm, hs.slot ▸ hex⟩
  rcases hpost with hp | hp
  · rw [hp]; exact ⟨l, hl, hls, hle, hy ▸ h.le_record⟩
  have hg := entry_payload_step hv y (List.mem_of_getElem? he)
  have grow : AC.GrowsPayload (eraseState e.acPre) W := AC.growsPayload_iff.mpr
    ⟨fun x hx => fields.2.1 ▸ hg.1 x hx, fun x hx => fields.2.2 ▸ hg.2 x hx⟩
  obtain ⟨hFa, hd⟩ := h.domain_at_call le_rfl h.lt_later he (fun _ => le_rfl) hc grow (by
    intro eq full B hB hBr
    rw [hf] at hB
    obtain ⟨D, ⟨hD, -⟩, rfl⟩ := hB
    obtain rfl := honestBlocks_root_inj h.run.clean (hsub hD) hX (hBr.trans hXr.symm)
    exact readyPayload_mono (ready eq full) (fun _ h => fields.2.1 ▸ h) (fun _ h => fields.2.2 ▸ h))
  change l ∈ W.locks at hl
  unfold W at hl hp hd
  unfold Φ at hl hp hd hmem
  rw [hf] at hFa hd hmem hl hp
  have hx := root_of_extends ⟨_, AC.erase_F_mem hr, rfl⟩ hFa
  have hxc := frame_extends_of_runExtends (honestBlocks_root_inj h.run.clean) hr hsub hx
    ⟨_, hmem, hCr⟩ h.le_record
  obtain ⟨w, hw, hw'⟩ := AC.tryHead_keeps_armed_lock (t := t) (AC.erase_finite hr)
    (AC.erase_injOn hr) (AC.erase_F_mem hr) hFa hd hl (by rw [← hs.slot]; omega) (hy ▸ hxc)
    (fun hlt => by rw [← hs.slot] at hlt; omega) self
  rw [hp]
  exact ⟨_, hw', hls, hle, _, hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1,
    extends_of_erase (Ψ := (fgBeforeCall r y j q).toFrame) (fun _ h => hsub h.1) hw⟩

/-- From selection through the next slot's update window, the record's lock covers the read. -/
theorem LaterRead.sameSlot_lock (h : LaterRead r s₀ y i k j q s) (hs : SameSlotRead r y k j s) :
    CoveringLock r y k (confirmedReadAtCut r y i) := by
  have hv := h.run.clean.1
  obtain ⟨X, hXv, hXr, -⟩ := h.domain
  have hX := honestBlocks_of_cut hv h.cut hXv.1.1
  let good (A : State (Fintype.card V)) :=
    (confirmedReadAtCut r y i = (Reads.atCut r y i).node.ac.latestConfirmed →
      (confirmedReadAtCut r y i).status = .full → ReadyPayload X A.holds A.sampled id) ∧
    ∃ l ∈ A.locks, l.slot = s ∧ s + 2 ≤ l.expiry ∧ RunExtends r (confirmedReadAtCut r y i) l.target
  have link {A B : State (Fintype.card V)} (hab : bare A = bare B) (ha : good A) : good B := by
    simp only [bare, Prod.mk.injEq] at hab
    obtain ⟨-, -, -, -, hl, -, -, he, ho, -⟩ := hab
    exact ⟨fun eq full => readyPayload_mono (ha.1 eq full) (fun _ hx => he ▸ hx)
      (fun _ hx => ho ▸ hx), hl ▸ ha.2⟩
  have clock := clock_slot_le hv h.later.1 hs.clock_lt
  have event (n : Nat) (hjn : j ≤ n) (hn : n < k)
      (prev : n ≠ j → good (Reads.atCut r y n).node.ac) :
      good (Reads.atCut r y (n + 1)).node.ac := by
    have tr := logChain_atCut (r := r) y n
    refine (tr.forward (P := fun p b => ∀ A, bare A = b → (n = j → q < p) → good A) 0
      (fun A hA hq => link hA.symm (prev fun hj => Nat.not_lt_zero _ (hq hj)))
      fun p e he hP A hA hq => link hA.symm ?_).1 _ rfl (fun hj => ?_)
    · rw [Nat.zero_add] at hP hq
      by_cases first : n = j ∧ p = q
      · obtain ⟨rfl, rfl⟩ := first
        exact selection_lock h hs hX hXr he
      have hp : n = j → q < p := fun hj => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hq hj))
        (fun eq => first ⟨hj, eq.symm⟩)
      have hg := hP e.acPre rfl hp
      cases hc : e.cut with
      | fg f => exact link (tr.fg_eq (List.mem_of_getElem? he) hc).symm hg
      | ac ℓ =>
        have hj1 := honestCut_of_le hv hn h.cut
        have sub := fgBeforeCall_honestBlocks hv (i := n) (y := y) (p := p) hj1.1 hj1.2
        have hf := acCall_frame_eq_replay he hc
        have grow := entry_payload_step hv y (List.mem_of_getElem? he)
        refine ⟨fun eq full => readyPayload_mono (hg.1 eq full) grow.1 grow.2, ?_⟩
        obtain ⟨l, hl, hls, hex, hxl⟩ := hg.2
        obtain ⟨ev, hev, hy⟩ := eventLog_node he
        have ht : evtTime r n ≤ (Reads.atCut r y k).time := by
          rw [evtTime_of_getElem hev]; exact clock_ge_of_event hv hev hy hn
        have hslot := (ProtocolBlocks.slot_mono (Family.params (Reads.atCut r y n))
          (evtTime_nonneg hv n) ht).trans clock
        obtain ⟨w, hw, hxw⟩ := h.call_keeps_lock hn he hc
          (h.domain_at_call hjn hn he (fun eq => (hp eq).le) hc (AC.GrowsPayload.refl _) (by
            intro eq full B hB hBr
            rw [hf] at hB
            obtain ⟨D, ⟨hD, -⟩, rfl⟩ := hB
            obtain rfl := honestBlocks_root_inj h.run.clean (sub hD) hX (hBr.trans hXr.symm)
            exact hg.1 eq full)) hl hxl (by omega) (by omega)
        rw [hf] at hxw
        have hr := reachable_fgBeforeCall (r := r) y n p
        exact ⟨_, hw, hls, hex, _, sub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1,
          extends_of_erase (Ψ := (fgBeforeCall r y n p).toFrame) (fun _ h => sub h.1) hxw⟩
    · subst n
      obtain ⟨e, he, -⟩ := slottedConfirmation_iff.mp h.selected
      rw [Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp he).1
  have claim (n : Nat) (hn : j + 1 ≤ n) : n ≤ k → good (Reads.atCut r y n).node.ac := by
    induction n, hn using Nat.le_induction with
    | base => exact fun hk => event j le_rfl hk fun h => absurd rfl h
    | succ n hn ih => exact fun hk => event n (by omega) hk fun _ => ih (by omega)
  obtain ⟨l, hl, -, hex, hxl⟩ := (claim k h.lt_later le_rfl).2
  exact h.coveringLock hl (clock.trans (by omega)) hxl

end Consensus.EpbsGoldilocks

end
