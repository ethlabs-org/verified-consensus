module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHeadWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredStatusDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadFrameProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Every split below the source read is at least two slots behind the
recovered reader's clock. In particular there is no fresh FULL split on
that span, even when the read is later than the arming window. -/
theorem outage_reader_split_not_fresh {T b₀ b₁ t : Time} {x y : V}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hx : ReadyRead ep r x T) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    ∀ C ∈ Φ.tree, ∀ st, Extends Φ ⟨C.root, st⟩ (confirmedRead r x T) →
      C.slot + 2 ≤ (Family.params L).slot L.time := by
  intro k L Φ C hC st hCa
  have hv := clean.1
  let j := ((epbsSystem ep V).trace r).endCut T
  let S := Reads.atCut r x j
  have hj := honestCut_endCut hv hx.1 hx.2.2.1
  have hk := honestCut_endCut hv hy.1 hy.2.2.1
  obtain ⟨_, _, hF, _⟩ := rawFrame_wellFormed r x j
  obtain ⟨B, hB, hBa⟩ := root_of_extends ⟨_, hF, rfl⟩
    (confirmedReadAtCut_record_or_floor r x j).1
  -- `C` is no later than the source block, so its slot starts by `T`
  obtain ⟨F, _, hpath⟩ := runExtends_of_honestCut hv hk hCa
  obtain ⟨D, hD, hDa, hCD⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
    (honestBlocks_root_inj clean) hpath (honestBlocks_of_cut hv hk hC.1) rfl
  obtain rfl : D = B :=
    honestBlocks_root_inj clean hD (honestBlocks_of_cut hv hj hB.1) (hDa.trans hBa.symm)
  obtain ⟨_, hS₀, hSclock, _, _⟩ := Family.key_time_queuedHeads r hv x hj.1
  have hCT : 4 * r.1.ΔAC * (C.slot : Time) ≤ T := by
    have h := (ts_le_iff_le_slot (Family.params S) hS₀ (C.slot : Time)).mpr
      (by exact_mod_cast hCD.trans (frame_block_slot_le_clock hv hj.1 hB))
    exact h.trans (hSclock.trans (cutTime_endCut_le hv hx.1))
  -- the reader's clock is past a regular gate after the restoration
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨s, hs, hg, _, _, haw⟩ := outage_reader_window hout hn ht hy
  obtain ⟨i, _, _, hik, _, hev, _⟩ := regular_gate_logged hv s hg hy.2.1 hy.2.2.1 haw
  have hclock : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ L.time := clock_ge_of_event hv hev rfl hik
  have hrestore : b₁ ≤ 4 * r.1.ΔAC * (s : Time) + r.1.ΔAC :=
    (outage_restored_window hout hn).2.2.2.trans
      (add_le_add_left ((ts_le_iff _).mpr (by exact_mod_cast hs)) _)
  obtain ⟨-, hlag, hstop, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  push_cast at hlag
  have hΔ := r.1.ΔAC_pos
  have hkΔ : 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC := by positivity
  obtain ⟨_, hL₀, _, _, _⟩ := Family.key_time_queuedHeads r hv y hk.1
  have hts : (Family.params L).ts ((C.slot + 2 : Nat) : Int) ≤ L.time := by
    change 4 * r.1.ΔAC * ((C.slot + 2 : Nat) : Time) ≤ L.time
    push_cast
    linarith
  exact_mod_cast (ts_le_iff_le_slot (Family.params L) hL₀ _).mp hts

/-- Unlike `OutageLiveFastCompatible`, raw read anchor compatibility concerns
both fast and slow locks, including locks written after the reader's last gate. -/
def OutageReaderStoredLocks (r : (epbsSystem ep V).Run) (y : V) (t : Time) (a : Node) : Prop :=
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
    (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target

theorem outageReaderStoredLocks_iff {r : (epbsSystem ep V).Run} {y : V} {t : Time} {a : Node} :
    OutageReaderStoredLocks r y t a ↔
      let k := ((epbsSystem ep V).trace r).endCut t
      let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
        (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target :=
  Iff.rfl

/-- A refined source can stop at its beacon or continue through a viable child
binding its status. The comparison with a pending row respects the child binding. -/
theorem outage_reader_terminal_support {t : Time} {y : V} {a : Node}
    (clean : CleanRun r) (hfail : FaultyShort r) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    OutageLiveFastCompatible r a k → ∀ B ∈ Φ.tree, B.root = a.root → a.status ≠ .pending →
      B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status := by
  intro k L Φ live B hB hBr hs
  let st := L.node.fg
  have hi := honestCut_endCut clean.1 hy.1 hy.2.2.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsub {Z} (hZ : Z ∈ st.tree) := honestBlocks_of_cut clean.1 hi hZ
  have ha : a = ⟨B.root, a.status⟩ := congrArg (fun root => Node.mk root a.status) hBr.symm
  have hrows : ∀ Y ∈ st.tree, ∀ row ∈ Y.fgPayload, HonestRow r k row → 0 < row.h →
      ∀ E ∈ st.tree, E.root = row.T → st.Anc E B ∨
        ∃ C ∈ st.tree, ChildBinds B C a.status ∧ st.Anc C E := by
    intro _ _ row _ hrow _ E hE he
    by_cases eq : E.root = B.root
    · have hEq := honestBlocks_root_inj clean (hsub hE) (hsub hB.1) eq
      exact Or.inl (hEq ▸ .refl)
    have hc := outage_honest_row_compatible clean live hrow
    rw [← he] at hc
    rcases hc with h | h
    · exact Or.inr (outage_status_binding_child_of_runExtends clean hi hs
        hE rfl hB.1 eq (ha ▸ h))
    · obtain ⟨D, hD, hDr, hED⟩ := anc_of_runExtends clean.1 clean.2 (hsub hE) rfl h
      obtain rfl := honestBlocks_root_inj clean hD (hsub hB.1) (hDr.trans hBr.symm)
      exact Or.inl (store_anc_of_held_anc (heldBlocks_coherent clean.1 clean.2)
        (hED.mono honestBlocks_subset_held) hB.1)
  rcases viable_or_child hr (certRows_atCut clean hfail hi) 0 hrows hB.1
      (Goldilocks.Store.entry_input hr B.root).1 with
    hv | ⟨C, hC, hb, E, hE, hCE, _, hv, _⟩
  · exact Or.inl ⟨hB.1, hB.2, hv⟩
  · have hFC := hB.2.tail ⟨hB.1, hC, hb.1⟩
    exact Or.inr ⟨C, ⟨⟨hC, hFC⟩, Goldilocks.Anc.restrict .refl hFC, E,
      ⟨hE, hFC.trans hCE⟩, ⟨hE, hFC.trans hCE, hv⟩, Goldilocks.Anc.restrict hFC hCE⟩, hb⟩

/-- **The read domain holds the source's line.** The live-fast line makes the source block viable,
and `outage_reader_terminal_support` gives a refined terminal status its stopping head or matching
child. A FULL node strictly below the source block has a FULL-binding child in the read frame, whose
admission already made the payload ready; only a terminal FULL needs its own payload evidence. -/
theorem outage_reader_domain_of_terminal {T t : Time} {x y : V}
    (clean : CleanRun r) (hfail : FaultyShort r) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    OutageLiveFastCompatible r a k → ∀ B ∈ Φ.tree, B.root = a.root →
      (a.status = .full → ReadyPayload B L.node.ac.holds L.node.ac.sampled id) →
      ∀ u, Extends Φ u a → AC.domain (Family.params L) L.node.ac Φ Φ.tree u := by
  intro k L Φ a live B hB hBr hfull
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r y k
  obtain ⟨_, _, W, _, hW, hBW⟩ := outage_fg_viable_of_live_fast clean hfail
    (honestCut_endCut clean.1 hy.1 hy.2.2.1) live hB.1 hBr hB.1 hB.2 .refl
  have hV : B ∈ Φ.viableTree Φ.tree := ⟨hB, Goldilocks.Anc.restrict .refl hB.2, W, ⟨hW.1, hW.2.1⟩,
    hW, Goldilocks.Anc.restrict hB.2 (Goldilocks.Anc.mono (fun _ h => h.1) hBW)⟩
  refine AC.domain_on_line_tree (Φ := Φ) hR (fun _ h => Goldilocks.Anc.restrict .refl h.2) hV
    hBr.symm (fun C hC hCa => ?_) (outage_reader_terminal_support clean hfail hy live B hB hBr)
  by_cases hr : a.root = C.root
  · obtain rfl : C = B := hR hC hB (hr.symm.trans hBr.symm)
    have ha : a = ⟨C.root, a.status⟩ := congrArg (fun root => Node.mk root a.status) hBr.symm
    exact hfull (status_eq_of_extends_same hR hB (by decide) (ha ▸ hCa)).symm
  · obtain ⟨st, D, hD, hbind, hs, _⟩ := extends_child hR hC hCa hr
    have hst : .full = st := hs.resolve_left (by decide)
    exact (run_fullParentsReady r.2 k y).ready_of_binding hC.1 hD.1 (hst.symm ▸ hbind)

/-- At the original read, a terminal FULL source has a ready payload even if
the read stops at that beacon. This can supply the old envelope for relay. -/
theorem outage_source_full_ready {T : Time} {x : V} {B : Beacon (Fintype.card V)} :
    let k := ((epbsSystem ep V).trace r).endCut T
    let L := Reads.atCut r x k
    B ∈ (Goldilocks.Node.frame L.node).tree → confirmedRead r x T = ⟨B.root, .full⟩ →
      ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro k L hB htip
  let Φ := Goldilocks.Node.frame L.node
  let H := AC.outputHead (Family.params L) L.node.ac Φ L.time
  classical
  have hext : Extends Φ ⟨B.root, .full⟩ H := by
    change AC.refinedTip (Family.params L) L.node.ac Φ L.time = _ at htip
    simp only [AC.refinedTip, Confirmation.deepest] at htip
    split at htip
    · rename_i hex
      exact htip ▸ hex.choose_spec.1.2.2
    · exact (Status.noConfusion (congrArg Node.status htip))
  obtain ⟨_, hR, _, _⟩ := rawFrame_wellFormed r x k
  rcases hext.cases_head with he | ⟨_, ⟨D, hD, hr, hsplit | ⟨_, C, hC, _, hbind⟩⟩, _⟩
  · have hs : H.status = .full := (congrArg Node.status he).symm
    obtain ⟨D, hD, hr, hdom⟩ := outputHead_full_in_domain _ _ _ _ hs
    have heq : D = B := hR hD.1 hB (hr.trans (congrArg Node.root he).symm)
    subst D
    exact ((hdom.resolve_left (by rw [hs]; decide)).1 hs)
  · cases hsplit.1
  · have heq : D = B := hR hD hB hr
    subst D
    exact (run_fullParentsReady r.2 k x).ready_of_binding hB.1 hC.1 hbind

open Classical in
/-- The first call of the recovered regular gate serves an old envelope even when the
gate does not consume it. Its earlier logged witness bounds the durable receipt stamp. -/
private theorem outage_envelope_before_gate (hv : (epbsSystem ep V).Valid r)
    {b₁ d : Time} (post : PostStopService r b₁) {x y : V} {i j : Nat}
    {P : Envelope (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (hx : r.2.point.HonestAt x (evtTime r i)) (source : SendOrAdmitAt r x i (.envelope P))
    (hy : r.2.point.HonestAt y (evtTime r j)) (huse : (eventLog r y j)[0]? = some use)
    (deadline_le : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ d)
    (call : d ≤ evtTime r j) :
    ∃ u < d, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
  obtain ⟨_, _, k, p, e, earlier, hlog, hw, htime, _⟩ :=
    post.message x i (.envelope P) hx source y j 0 hy
      (List.getElem?_eq_some_iff.mp huse).1 (deadline_le.trans call)
  have hkj : k < j := earlier.elim id fun h => (Nat.not_lt_zero p h.2).elim
  have hk : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hlog
  have he := List.mem_of_getElem? hlog
  have hheld : e.acPost.holds P := by
    rcases hw with ⟨_, ℓ, hcut, hcall⟩ | hheld | ⟨hf, _⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hcut
      have h := (AC.envelopes_step e.acPre ℓ.frame (evtTime r k) self ℓ.call (by simp [hcall])).2.1
        P hcall
      rw [hstep] at h
      exact h.resolve_right (envelope_root_ne_of_sendOrAdmit hv source)
    · exact hheld
    · exact hf.elim
  obtain ⟨u, hu⟩ := hheld
  have hmem := entry_envelopes_cut hv y he _ hu
  obtain ⟨k', hk', hstamp, _⟩ := envelope_receipt_cut r.2 hv y (Nat.succ_le_of_lt hk) hmem
  have hu' : u ≤ evtTime r k := by
    change r.2.cutTime k' = u at hstamp
    rw [← hstamp]
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      k' (k + 1) hk' (Nat.succ_le_of_lt hk)
  exact ⟨u, (hu'.trans_lt htime).trans_le ((Family.deadline_mono hv hkj.le _ _).trans deadline_le),
    envelope_mono r.2 hv y (Nat.succ_le_of_lt hk) le_rfl hmem⟩

/-- Source FULL evidence is relayed and sampled by the recovered reader before the
actual read cut. The frame at the service gate need not yet contain the source beacon. -/
theorem outage_reader_terminal_full_ready {T b₀ b₁ t : Time}
    {x y : V} (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let L := localAt ep r y t
    ∀ B ∈ (Goldilocks.Node.frame L.node).tree, confirmedRead r x T = ⟨B.root, .full⟩ →
      ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L B hB hfull
  have hv := clean.1
  let j := ((epbsSystem ep V).trace r).endCut T
  let k := ((epbsSystem ep V).trace r).endCut t
  have hj : HonestCut r x j := honestCut_endCut hv hx.1 hx.2.2.1
  have hk : HonestCut r y k := honestCut_endCut hv hy.1 hy.2.2.1
  obtain ⟨_, _, hF, _⟩ := rawFrame_wellFormed r x j
  obtain ⟨D, hD, hDr⟩ := root_of_extends ⟨_, hF, rfl⟩
    (confirmedReadAtCut_record_or_floor r x j).1
  obtain rfl := honestBlocks_root_inj clean (honestBlocks_of_cut hv hj hD.1)
    (honestBlocks_of_cut hv hk hB.1) (hDr.trans (congrArg Node.root hfull))
  -- the source's envelope, admitted by `T`
  have source : ReadyPayload D (Reads.atCut r x j).node.ac.holds
    (Reads.atCut r x j).node.ac.sampled id := outage_source_full_ready hD hfull
  have hjT : r.2.cutTime j ≤ T := cutTime_endCut_le hv hx.1
  obtain ⟨P, i, hb, hav, hxi, hsrc, _, hiT⟩ : ∃ P i, P.Binds D id ∧
      availFromSamples r (payloadId D) T ∧ r.2.point.HonestAt x (evtTime r i) ∧
      SendOrAdmitAt r x i (.envelope P) ∧ 0 ≤ evtTime r i ∧ evtTime r i ≤ T := by
    generalize j = m at hj source hjT
    cases m with
    | zero =>
      obtain ⟨_, ⟨_, h⟩, _⟩ := source
      cases h
    | succ m => exact full_source_of_ready hv hj.1 hj.2 hjT hx.2.1 source
  -- a regular gate `q` after the restoration, awake since its slot start `a`
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨s, hs, hg, _, _, haw⟩ := outage_reader_window hout hn ht hy
  let a : Time := 4 * r.1.ΔAC * s
  change a + 6 * r.1.ΔAC ≤ t at hg
  obtain ⟨q, use, _, _, hqg, htick, huse, _⟩ :=
    regular_gate_logged hv s hg hy.2.1 hy.2.2.1 haw
  change evtTime r q = a + 6 * r.1.ΔAC at hqg
  have hrestore : b₁ ≤ a + r.1.ΔAC := (outage_restored_window hout hn).2.2.2.trans
    (add_le_add_left ((ts_le_iff _).mpr (by exact_mod_cast hs)) _)
  have hΔ := r.1.ΔAC_pos
  obtain ⟨_, hlag, hstop, _⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTa : T ≤ a + r.1.ΔAC :=
    ((le_add_of_nonneg_right (by positivity)).trans (hlag.trans hstop)).trans hrestore
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hd := restored_regular_deadline hv htick (fun u hu hut => haw u hu (hut.trans hg))
    hrestore (hiT.trans hTa)
  -- the envelope and its sample reach `y` by `a + 2Δ`
  have hmax : max T (a + r.1.ΔAC) + r.1.ΔAC = a + 2 * r.1.ΔAC := by
    rw [max_eq_right hTa]
    ring
  rw [← hmax] at hd
  have hcall : max T (a + r.1.ΔAC) + r.1.ΔAC ≤ evtTime r q := by linarith
  obtain ⟨u, hult, hheld⟩ := outage_envelope_before_gate hv post hxi hsrc
    (fun hf => hy.2.2.1 (r.2.point.faultyAt_mono (hqg.le.trans hg) hf)) huse hd hcall
  have hdt := hcall.trans (hqg.le.trans hg)
  obtain ⟨l, hl, hlt, P', ⟨e, he⟩, hb', v, hv'⟩ := full_ready_cut_of_early_envelope
    (relayed_of_valid clean.1).1 hb hav (by linarith) hheld hult (hdt.trans hy.2.1)
    (fun hf => hy.2.2.1 (r.2.point.faultyAt_mono hdt hf))
    (fun u hu hut => haw u ((le_add_of_nonneg_right hΔ.le).trans hu) (hut.trans hdt))
  -- receipts and samples survive to the read cut
  have hlk : l ≤ k := Nat.le_findGreatest (P := fun i => r.2.cutTime i ≤ t) hl (hlt.le.trans hdt)
  exact ⟨P', ⟨e, envelope_mono r.2 hv y hlk hk.1 he⟩, hb', v, samples_mono r.2 y hlk hv'⟩

/-- Read-cut domain assembly from the joint induction's lines and post-stop service.
The raw anchor also needs compatibility for all stored locks, not just live fast locks. -/
theorem outage_reader_head_domain_of_read_cut
    {T b₀ b₁ t : Time}
    {x y : V} (clean : CleanRun r) (hfail : FaultyShort r) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let a := confirmedRead r x T
    let sp := Family.params L
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
    (∀ n ≤ r.2.events.length,
      OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n) →
    OutageReaderStoredLocks r y t a →
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) := by
  intro k L Φ a sp s an hn lines locks hFa
  have hk := honestCut_endCut clean.1 hy.1 hy.2.2.1
  obtain ⟨_, hR, hF, _⟩ := rawFrame_wellFormed r y k
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  refine ⟨gate_anchor_comparable_of_locks hR hFa fun l hl he hL => ?_, fun u _ hua => ?_, ?_⟩
  · -- the read uses the locks and frame at the end cut, not the gate's pre-state
    have inFrame {u v : Node} (hu : ∃ B ∈ Φ.tree, B.root = u.root)
        (hv : ∃ B ∈ Φ.tree, B.root = v.root) (h : RunExtends r u v) : Extends Φ u v :=
      extends_of_eraseFrame (frame_extends_of_runExtends (honestBlocks_root_inj clean)
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
        (store_subset_honestBlocks clean.1 hk.1 hk.2)
        (hu.imp' eraseBlock fun B h => ⟨⟨B, h.1, rfl⟩, h.2⟩)
        (hv.imp' eraseBlock fun B h => ⟨⟨B, h.1, rfl⟩, h.2⟩) h)
    exact (outageReaderStoredLocks_iff.mp locks l hl he hL).imp (inFrame ⟨B, hB, hBr⟩ hL)
      (inFrame hL ⟨B, hB, hBr⟩)
  · refine outage_reader_domain_of_terminal clean hfail hy (lines k hk.1).2 B hB hBr
      (fun hs => ?_) u hua
    apply outage_reader_terminal_full_ready clean hout post hx ht hy B hB
    change a = ⟨B.root, .full⟩
    rw [hBr, ← hs]
  · intro C hC st _ _ hCa
    have hgap : C.slot + 2 ≤ s := outage_reader_split_not_fresh clean hout hx ht hy C hC st hCa
    exact ⟨by omega, fun he _ => False.elim (by omega)⟩

end Consensus.EpbsGoldilocks.Correct

end
