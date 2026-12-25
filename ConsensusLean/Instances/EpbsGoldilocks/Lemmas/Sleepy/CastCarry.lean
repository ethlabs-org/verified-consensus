module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.RestrictedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CoverThrough
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The Sleepy directed carry at one cast

Strict event-index induction (`sleepy_votesBefore`) carries the exact refined origin to
every honest later-slot HEAD. If the origin is below the cast root, the cast already extends it.
Otherwise the walk needs compatible locks, restricted viability and pre-freeze receipts on the
origin line, and enough predecessor votes to carry that line through the walk. The predecessor
cover comes from the strict-cut induction for older origins and from receipt transport for
adjacent regular or optimistic origins. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- When finality is already above the origin, the cast extends it without a
previous-slot carrier or a vote count. -/
theorem cast_extends_below_root (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {x : Node}
    (hx : RunExtends r x ⟨q.frame.F.root, .pending⟩) : RunExtends r x a.target := by
  obtain ⟨_, _, _, _, _, _, hF, hanch⟩ := castFrame_facts hv hq ha
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast r hv hq ha
  exact hx.trans (nextSlot_cast_above_run hv hj hy hq ha ⟨q.frame.F, hF, rfl⟩
    (hanch _ (tryHead_target_root A q.frame q.time self hF e he a hem)))

theorem castFrame_mem_between (clean : CleanRun r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j)) {x b : Node}
    (hFx : RunExtends r ⟨q.frame.F.root, .pending⟩ x) (hxb : RunExtends r x b)
    (hb : ∃ B ∈ q.frame.tree, B.root = b.root) : ∃ X ∈ q.frame.tree, X.root = x.root := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨st, hr, _, hfr, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqa
  rw [hfr] at hFx hb ⊢
  obtain ⟨_, ⟨B, ⟨hB, _⟩, rfl⟩, hBr⟩ := hb
  have hsub : st.tree ⊆ HonestBlocks r := hhi.trans (store_subset_honestBlocks hv hj hy)
  have hinj := (heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
  obtain ⟨X, hX, hXr, hFX⟩ := anc_of_runExtends hv clean.2
    (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) rfl hFx
  have hXB := reachable_anc_of_honest_anc hinj (v := v) (j := j + 1) hr hsub
    (honest_anc_of_runExtends hv clean.2 hxb hX hXr (hsub hB) hBr) hB
  have hXst : X ∈ st.tree := by
    by_cases h : X = B
    · exact h ▸ hB
    · exact (Goldilocks.Anc.mem hXB h).1
  exact ⟨eraseBlock X, ⟨X, ⟨hXst, reachable_anc_of_honest_anc hinj hr hsub hFX hXst⟩, rfl⟩, hXr⟩

/-- In a cast's frame, an extension above the frame root holds if its upper end is in the frame. -/
private theorem castFrame_extends_of_upper (clean : CleanRun r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j)) {x b : Node}
    (hFx : RunExtends r ⟨q.frame.F.root, .pending⟩ x) (hxb : RunExtends r x b)
    (hb : ∃ B ∈ q.frame.tree, B.root = b.root) : Extends q.frame x b :=
  castFrame_extends_of_run clean (head_cast_sends clean.1 hq hqa).1.2.1 hy hq hqa
    (castFrame_mem_between clean hq hqa hy hFx hxb hb) hb hxb

/-- A block that the caster stored by the cast, above the frame root, is in the cast's frame. -/
private theorem stored_mem_castFrame (clean : CleanRun r) {v : V} {j k : Nat} (hkj : k ≤ j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j)) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v k).node.fg.tree) {x : Node} (hBx : B.root = x.root)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) : eraseBlock B ∈ q.frame.tree := by
  have hv := clean.1
  obtain ⟨st, hr, _, hfr, hlo, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqa
  have hsub : st.tree ⊆ HonestBlocks r := hhi.trans
    (store_subset_honestBlocks hv (head_cast_sends hv hq hqa).1.2.1 hy)
  have hBst := hlo (Family.fg_blocks_mono hv v hkj hB)
  rw [hfr] at hF ⊢
  exact ⟨B, ⟨hBst, reachable_anc_of_honest_anc
    ((heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held) hr hsub
    (honest_anc_of_runExtends hv clean.2 hF
      (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) rfl (hsub hBst) hBx) hBst⟩, rfl⟩

/-- The finalized block before a cast is below the honest block of a node above the frame root. -/
private theorem cut_root_anc (clean : CleanRun r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (evtTime r j)) {B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) {x : Node} (hBx : B.root = x.root)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B := by
  have hj := (head_cast_sends clean.1 hq hqa).1.2.1
  have hcut : HonestCut r v j := honestCut_of_le clean.1 (Nat.le_succ j) ⟨hj, hy⟩
  exact honest_anc_of_runExtends clean.1 clean.2
    ((castFrame_root_above_cut clean hj hy hq hqa).trans hF)
    (store_subset_honestBlocks clean.1 hcut.1 hcut.2 (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1).1) rfl hB hBx

/-- An honest HEAD of an older slot above `x` names a beacon that the caster stored before the
freeze: its voter held it by the voting deadline, and the service relays it. Keep the ballot's
status: its beacon need not be a strict descendant of `x`. -/
theorem emitted_line_early_cut (clean : CleanRun r) {g stop : Time} (svc : ACService r g stop)
    {a c : HeadVote (Fintype.card V)} {i j : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    let y := r.2.key a.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ k ≤ j, r.2.cutTime k < Goldilocks.AC.freeze sp (sp.slot q.time) ∧
      ∃ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = c.target.root ∧
        (B.slot ≤ c.slot ∧ (B.slot = c.slot → c.target.status = .pending)) ∧
        eraseBlock B ∈ q.frame.tree ∧ Extends q.frame x c.target := by
  intro y sp
  have hv := clean.1
  obtain ⟨B, hB, hBr, hBs⟩ := emitted_target_slot_le hv hc
  have hcut := emittedAt_honestCut hv hc
  have hFc := hF.trans hxc
  have hi : r.2.cutTime (i + 1) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    linarith [(emittedAt_time hv hc).2, r.1.ΔAC_pos,
      slotStart_le (E := r.1) (show c.slot ≤ a.slot - 1 by omega)]
  obtain ⟨k, hkj, hBk, hkf⟩ := cast_line_stored_svc hv svc hy hq hqa (by omega) hjb hg hcut.1
    hcut.2 hB hi (cut_root_anc clean hq hqa hy (honestBlocks_of_cut hv hcut hB) hBr hFc)
  have hBq := stored_mem_castFrame clean hkj hq hqa hy hBk hBr hFc
  exact ⟨k, hkj, hkf, B, hBk, hBr, ⟨hBs, emitted_target_pending hv hc hB hBr⟩, hBq,
    castFrame_extends_of_upper clean hq hqa hy hF hxc ⟨_, hBq, hBr⟩⟩

-- `hFj` is not needed, but callers outside this file pass it.
set_option linter.unusedVariables false in
/-- A predecessor HEAD need not target a predecessor-slot block. If the cast root is below
its target, that target is nevertheless in the cast frame and has a pre-freeze block entry
at the cut before the emitting event. -/
theorem cast_predecessor_target_stamp (clean : CleanRun r)
    {g b : Time} (svc : ACService r g b) {a c : HeadVote (Fintype.card V)} {j i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ b) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hc : EmittedAt r c i) (hs : c.slot + 1 = a.slot)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ c.target)
    (hFj : RunExtends r ⟨(Reads.atCut r (r.2.key a.signer) j).node.fg.F.root, .pending⟩
      ⟨q.frame.F.root, .pending⟩) :
    let y := r.2.key a.signer
    let sp := Family.params (Reads.atCut r y j)
    ∃ B ∈ q.frame.tree, B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending) ∧
      ∃ u < Goldilocks.AC.freeze sp (sp.slot q.time),
        (B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have ⟨G, hG, _⟩ := hF
  obtain ⟨k, hkj, hkf, B, hBk, hBr, ⟨hBs, hP⟩, hBq, _⟩ := emitted_line_early_cut clean svc hc
    (by omega) ⟨G, hG, .refl⟩ hq ha hy hjb hg hF
  obtain ⟨u, hu, hBu⟩ :=
    block_entry_of_early_cut clean.1 (head_cast_sends clean.1 hq ha).1.2.1 hkj hBk
  exact ⟨_, hBq, hBr, hBs, hP, u, hu.trans_lt hkf, hBu⟩

/-- A FULL predecessor ballot supplies a binding envelope to the actual successor call once
its target is in that call's frame. The consuming service row gives the receipt's stamp. -/
theorem cast_predecessor_envelope_stamp (clean : CleanRun r)
    {g b : Time} (svc : ACService r g b) {a c : HeadVote (Fintype.card V)} {j i p : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (ha : EmittedAt r a j)
    (hjb : evtTime r j ≤ b) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hc : EmittedAt r c i) (hs : a.slot = c.slot + 1) (hf : c.target.status = .full)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key a.signer) j))}
    (he : (eventLog r (r.2.key a.signer) j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) j)))}
    (hℓ : e.cut = .ac ℓ) (hfr : q.frame = eraseFrame ℓ.frame)
    (hjoin : AC.joined (Family.params (Reads.atCut r (r.2.key a.signer) j)) e.acPre (evtTime r j))
    (hrow : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = c.target.root) :
    ∃ P u, (P, u) ∈ e.acPre.envelopes ∧
      u < Goldilocks.AC.freeze (Family.params (Reads.atCut r (r.2.key a.signer) j))
        ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) ∧ P.Binds B id := by
  have hv := clean.1
  obtain ⟨Q, hQ, hQc, _⟩ := emittedAt_iff.mp hc
  obtain ⟨_, _, hready, _⟩ := Family.mem_talliesAt hv hQ hQc
  obtain ⟨D, hD, hDr, P, hP, hbind⟩ :=
    AC.fullReady_iff.mp hready (cast_frame_F_mem r hv hQ hQc) hf
  -- the block of the ballot's frame is the one of the successor's frame
  have hcutC := emittedAt_honestCut hv hc
  have hcutA := emittedAt_honestCut hv ha
  obtain ⟨D, hD', rfl⟩ := (tally_frame_retained r.2 hv _ i hcutC.1 Q hQ).2 hD
  obtain ⟨B₁, hB₁, hBeq⟩ := (tally_frame_retained r.2 hv _ j hcutA.1 q hq).2 hB
  rw [(heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held
    (store_honest_erased hv hcutC hD').1 (hBeq ▸ (store_honest_erased hv hcutA hB₁).1)
    (hDr.trans hBr.symm)] at hbind
  obtain ⟨B₀, hB₀, rfl⟩ : ∃ B₀ ∈ ℓ.frame.tree, eraseBlock B₀ = B := by rwa [hfr] at hB
  obtain ⟨m, hm, had⟩ := Family.envelope_admitted hv _ hP
  obtain ⟨u, hu, hum⟩ :=
    nextSlot_envelope_relay_at_call hv svc (by rwa [hs, Nat.add_sub_cancel] at hg) hc ha hs
      (by omega) hjb had he hℓ ⟨ℓ, hℓ, hjoin, Or.inl (List.ne_nil_of_mem hrow), B₀, hB₀, hbind⟩
  obtain ⟨_, hfreeze, _⟩ := cast_times hv hq hqa (by omega)
  rw [hs, Nat.add_sub_cancel] at hfreeze
  exact ⟨P, u, hum, hfreeze.symm ▸ hu, hbind⟩

/-- A prior-slot emission extends the origin by the strict-event induction whenever
its slot is strictly newer than the origin's. Same-label votes need separate counting. -/
theorem predecessor_extends_of_votesBefore (hv : (epbsSystem ep V).Valid r)
    {a c : HeadVote (Fintype.card V)} {i j s : Nat} {x : Node}
    (votes : VotesBefore r s₀ j) (hx : OriginFrom r s₀ s x)
    (ha : EmittedAt r a j) (hc : EmittedAt r c i) (hca : c.slot + 1 = a.slot) (hs : s < c.slot) :
    RunExtends r x c.target := by
  obtain ⟨C, hC, hCc, hCh⟩ := emittedAt_iff.mp hc
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hC hCc hCh
  exact votes.extends hx (emitted_lt_of_slot_lt hv hc ha (by omega)) hp hs

/-- A row whose entry is not below the origin comes from a selection above both.
Its supporting cast is strictly before the destination cast. -/
theorem origin_row_source (clean : CleanRun r) (start : StartsAt r s₀)
    {j i : Nat} {x : Node}
    (hEv : ∀ c, EventFrom r s₀ j c → CompatibleNodes r x c) (hij : i < j)
    {v : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (hah : s₀.height < att.h) (hh : r.2.point.HonestAt v (evtTime r i))
    (supporter : ∀ {w n p s z}, n ≤ i → r.2.point.HonestAt w (evtTime r n) →
      s₀.slot ≤ s → SlottedConfirmation r w n p s z →
      ∃ b k, EmittedAt r b k ∧ k ≤ n ∧ b.slot = s ∧ RunExtends r z b.target)
    (hn : ¬ RunExtends r ⟨att.T, .pending⟩ x) :
    ∃ c, RunExtends r x c ∧ RunExtends r ⟨att.T, .pending⟩ c ∧ (c = s₀.node ∨
      ∃ w n p s b k, n ≤ i ∧ r.2.point.HonestAt w (evtTime r n) ∧ s₀.slot ≤ s ∧
        SlottedConfirmation r w n p s c ∧ EmittedAt r b k ∧ b.slot = s ∧ k ≤ i ∧
        RunExtends r c b.target) := by
  obtain ⟨c, hc, hEc⟩ := attestation_source_from clean start hs ho hm hah hh
  have hxc : RunExtends r x c := by
    rcases hEv c (hc.mono hij) with hl | hr
    · exact hl
    · exact (hn (runExtends_trans hEc hr)).elim
  refine ⟨c, hxc, hEc, (eventFrom_iff.mp hc).imp_right fun ⟨w, n, p, s, hni, hw, hs₀, hc⟩ => ?_⟩
  obtain ⟨b, k, hb, hkn, hbs, hcb⟩ := supporter (Nat.lt_succ_iff.mp hni) hw hs₀ hc
  exact ⟨w, n, p, s, b, k, by omega, hw, hs₀, hc, hb, hbs, by omega, hcb⟩

/-- A row released strictly before the destination's deadline either uses an older
supporting cast or uses a current-slot cast at slot start. -/
theorem row_cast_before_deadline (hv : (epbsSystem ep V).Valid r)
    {i k s : Nat} {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b k) (hki : k ≤ i)
    {v : V} {t : Time} {o : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hm : o.msg = .data (.fg att))
    (ht : t < 4 * r.1.ΔAC * s + r.1.ΔAC) :
    b.slot < s ∨ b.slot = s ∧ evtTime r k = 4 * r.1.ΔAC * s := by
  have he := (FGProjection.RunCuts.released_fg_attest r.2 hs ho hm).1
  have hkt : evtTime r k ≤ t := (evtTime_mono hv hki (List.getElem?_eq_some_iff.mp he).1).trans_eq
    (evtTime_of_getElem he)
  have hlo : 4 * r.1.ΔAC * b.slot ≤ evtTime r k := (emittedAt_time hv hb).1
  rcases lt_trichotomy b.slot s with hlt | rfl | hgt
  · exact Or.inl hlt
  · have hts := fg_release_time_eq_slot_start hs ho hm (hlo.trans hkt) ht
    exact Or.inr ⟨rfl, le_antisymm (hkt.trans_eq hts) hlo⟩
  · have hgap := slotStart_le (E := r.1) (show s + 1 ≤ b.slot from hgt)
    push_cast at hgap
    linarith [r.1.ΔAC_pos]

open Classical in
/-- A row's same-slot confirmation before the HEAD deadline has a supporter
that remains honest through that deadline, not just through the confirmation. -/
private theorem row_optimistic_supporter_through_cast (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} (budget : OptimisticCommitteeBudget r σ)
    {w : V} {n p s : Nat} (hσ : σ ≤ s) {c : Node} (hc : SlottedConfirmation r w n p s c)
    (hw : r.2.point.HonestAt w (evtTime r n)) {d : Time} (hnd : evtTime r n ≤ d)
    (hh : d ≤ r.2.horizon) (hd : d ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    ∃ b k, k ≤ n ∧ EmittedAt r b k ∧ b.slot = s ∧ RunExtends r c b.target ∧
      r.2.point.HonestAt (r.2.key b.signer) d := by
  have hΔ := r.1.ΔAC_pos
  have hlo := (slottedConfirmation_time hv hc).1
  obtain ⟨hn, Q, hQ, rfl, hconf⟩ := hc.read hv
  rcases Compat.confirms_iff.mp hconf with ⟨hk, _⟩ | ⟨hk, _⟩
  · linarith [((tallyRead_timing hv hn hQ).1 hk).1]
  obtain ⟨hm, hS⟩ := optimistic_quorum (r := r) hk hconf
  obtain ⟨b, k, hkn, hb, hbs, hcb, _, hhon⟩ := optimistic_supporter_emitted hv hn hw hQ hk hnd
    (optimisticCommitteeBudget_iff.mp budget _ d hσ (hlo.trans hnd) hh (by linarith)
      (headSeats_nonempty hv w _)) hm hS
  exact ⟨b, k, hkn, hb, hbs, hcb, hhon⟩

/-- A start-of-slot supporting cast before the row's attest tick targets its own proposal. -/
theorem row_slotStart_proposal (hv : (epbsSystem ep V).Valid r)
    {i k : Nat} {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b k) (hki : k ≤ i)
    (hs : 0 < b.slot) (ht : evtTime r k = 4 * r.1.ΔAC * b.slot)
    {v : V} (hi : r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * b.slot))) :
    ∃ B ∈ (Reads.atCut r (r.2.key b.signer) (k + 1)).node.fg.tree,
      B.root = b.target.root ∧ B.slot = b.slot ∧ Proposed ep r k B ∧ B.proposer = b.signer := by
  have hTick := head_at_slot_start_before_attest_tick hv hb ht hki hi
  obtain ⟨q, hq, hqb, _⟩ := emittedAt_iff.mp hb
  obtain ⟨C, hC, hCr, hCs⟩ := early_cast_target_slot hv hq hqb (by
    rw [← (head_cast_sends hv hq hqb).2.1, ht]
    exact lt_add_of_pos_right _ r.1.ΔAC_pos)
  obtain ⟨st, _, _, hf, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq hqb
  rw [hf] at hC
  obtain ⟨B, hB, rfl⟩ := hC
  obtain ⟨hPr, hBp⟩ := slotStart_block_own hv hs hTick (hhi hB.1) hCs
  exact ⟨B, hhi hB.1, hCr, hCs, hPr, hBp.trans (r.2.key.symm_apply_apply _)⟩

open Family FGProjection.RunCuts in
/-- The deadline cast is the tick even without a Healthy hypothesis: the emitting
cast already bounds its own preceding restarts. A delivery at the deadline is after the tick, whose
vote guard is kept by the events between them. -/
private theorem sleepy_deadline_cast_is_tick (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hs : 0 < a.slot)
    (hj : evtTime r j = 4 * r.1.ΔAC * a.slot + r.1.ΔAC) :
    r.2.events[j]? = some (.tick v (4 * r.1.ΔAC * a.slot + r.1.ΔAC)) := by
  obtain ⟨⟨e, he, l, hl, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨t, htick | ⟨o, hdel⟩⟩ := sends_iff.mp (sends_of_entry he (fun h => h.head a
    (headEntry_iff.mpr ⟨l, hl, Or.inr ⟨em, hem, hm⟩⟩)))
  · exact (evtTime_of_getElem htick).symm.trans hj ▸ htick
  generalize hT : 4 * r.1.ΔAC * a.slot + r.1.ΔAC = T at hj ⊢
  obtain rfl : T = t := hj.symm.trans (evtTime_of_getElem hdel)
  have hslot (L : Family.Local ep (Model.pubOf r.1)) : (params L).slot T = a.slot := by
    have h := (cast_times hv hq ha hs).1
    rwa [← (head_cast_sends hv hq ha).2.1, hj] at h
  have hmem := List.mem_of_getElem? hdel
  have hH := hv.in_horizon _ hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total v T hH.1 hH.2 (hv.honest_only _ hmem) (hv.deliver_awake _ _ _ hmem))
  have key {i l : Nat} {A B} (hi : r.2.events[i]? = some A) (hl : r.2.events[l]? = some B)
      (hil : i < l) : Model.Event.keyLe A B := by
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    exact List.pairwise_iff_getElem.mp hv.sorted i l h1 h2 hil
  have hkj : k < j := by
    rcases lt_trichotomy k j with h | rfl | h
    · exact h
    · rw [hk] at hdel; cases hdel
    · rcases key hdel hk h with h | ⟨-, h⟩
      · exact (lt_irrefl _ h).elim
      · exact absurd h (by decide : ¬ (2 : Nat) ≤ 1)
  have hGuard := voted_at_deadline hv (hT ▸ hk) (by
    rw [show (a.slot : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rcases restartTime_atCut (r := r) v k with h | ⟨i, hik, t, hi, h⟩ <;> rw [h]
    · exact bot_le
    · exact WithBot.coe_le_coe.mpr ((evtTime_of_getElem hi).symm.trans_le
        (head_cast_restarts hv hq ha i (by omega) (atCut_succ_restart v hi).2.1)))
  let Q : Family.Local ep (Model.pubOf r.1) → Prop := fun L => (a.slot : Int) ≤ L.node.ac.voted
  have qStep (ok : Wire.Object (Fintype.card V) → Prop) : NodeStepOn ok (fun τ => τ = T) Q := by
    have acStep (L : Family.Local ep (Model.pubOf r.1))
        (nd : Goldilocks.NodeState (epbsAC (params L)))
        (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (h : (a.slot : Int) ≤ nd.ac.voted) :
        (a.slot : Int) ≤ (Goldilocks.Node.acCall L.key nd T c).1.ac.voted := by
      change (a.slot : Int) ≤ ((epbsAC (params L)).step L.key nd.ac _ T c).1.voted
      rcases Compat.step_voted (sp := params L) nd.ac (Goldilocks.Node.frame nd) T L.key c hc
        with he | he <;> rw [he]
      · exact h
      · rw [hslot L]
    refine ⟨fun L U _ _ h _ he => ?_, fun L U _ _ h _ _ ⟨_, _, _, _, _, hac⟩ => ?_,
      fun L m _ _ h ht _ => ?_, fun L B _ _ h ht _ => ?_, fun _ _ _ _ h _ => h,
      fun L t _ _ h ht => ?_⟩
    all_goals dsimp only [Q] at h ⊢
    · rwa [he]
    · rwa [hac]
    · rw [ht]; exact acStep L L.node (.message m) nofun h
    · rw [ht]
      rcases Compat.onBlock_ac L.key L.node T B with he | ⟨fg, he⟩ <;> rw [he]
      · exact h
      · exact acStep L {L.node with fg := fg} (.block B) nofun h
    · rw [ht]; exact acStep L L.node .tick nofun h
  have hpres : ∀ i, k + 1 ≤ i → i ≤ j → Q (Reads.atCut r v i) := by
    intro i hki
    induction i, hki using Nat.le_induction with
    | base => exact fun _ => hGuard.ge
    | succ i hki ih =>
      intro hij
      have time {ev} (hev : r.2.events[i]? = some ev) : ev.time = T := le_antisymm
        ((key hev hdel hij).elim le_of_lt (·.1.le)) ((key hk hev hki).elim le_of_lt (·.1.le))
      refine Family.nodeStepOn_succ_exact r hv (qStep _) v i (fun ev hev _ => time hev) ?_
        (ih (by omega))
      intro w hw
      rcases key hk hw hki with h | ⟨-, h⟩
      · exact h.ne' (time hw)
      · exact absurd h (by decide : ¬ (1 : Nat) ≤ 0)
  obtain ⟨A, hCast, hlo, hhi, -⟩ := walkInput_of_head_cast_fresh r hv hq ha
  obtain ⟨-, -, hsl, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -, -⟩ := hCast
  rw [← hsl] at hhi hne
  exact (hne (le_antisymm hhi ((hpres j hkj le_rfl).trans hlo))).elim

/-- A row in the emitting frame that its signer signed while honest, before the emitting event, was
released strictly before the HEAD deadline by a signer honest then. A signing at the deadline itself
leaves the signer honest there, so the row was released before that tick. -/
theorem signed_row_released_before_deadline (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (hs : 0 < a.slot)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r v (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hrow : HonestRow r j att) :
    ∃ i < j, ∃ t o, t < 4 * r.1.ΔAC * a.slot + r.1.ΔAC ∧
      r.2.SendsAt (r.2.key att.val) i t ∧ o ∈ r.2.releasesAt i ∧ o.msg = .data (.fg att) ∧
      r.2.point.HonestAt (r.2.key att.val) (evtTime r i) := by
  obtain ⟨⟨-, hj, -⟩, -, -, hd⟩ := head_cast_sends hv hq ha
  obtain ⟨k, hkj, hsign, hh⟩ := honestRow_iff.1 hrow
  have time {i : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
      (hsend : r.2.SendsAt (r.2.key att.val) i t) (ho : o ∈ r.2.releasesAt i)
      (hm : o.msg = .data (.fg att)) : evtTime r i = t :=
    evtTime_of_getElem (FGProjection.RunCuts.released_fg_attest r.2 hsend ho hm).1
  rcases lt_or_ge (evtTime r k) (4 * r.1.ΔAC * a.slot + r.1.ΔAC) with hk | hk
  · obtain ⟨t, o, hsend, ho, hm⟩ := signAt_released hsign
    exact ⟨k, hkj, t, o, time hsend ho hm ▸ hk, hsend, ho, hm, hh⟩
  · have he := le_antisymm hd (hk.trans (evtTime_mono hv hkj.le hj))
    obtain ⟨i, hij, t, o, ht, hsend, ho, hm⟩ := held_row_released_before_deadline_tick hv
      (sleepy_deadline_cast_is_tick hv hq ha hs he) hk hY hatt hh
    exact ⟨i, hij, t, o, ht, hsend, ho, hm,
      honestAt_of_le ((time hsend ho hm).trans_le (ht.le.trans hk)) hh⟩

/-- An older cast above the row and origin gives an actual pre-freeze common carrier. -/
private theorem older_row_carrier (clean : CleanRun r) {g stop : Time} (svc : ACService r g stop)
    {a b : HeadVote (Fintype.card V)} {j k : Nat} {x : Node}
    (hb : EmittedAt r b k) (hs : b.slot < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) (hxb : RunExtends r x b.target)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∃ B ∈ q.frame.tree, B.root = b.target.root ∧
      ∀ D ∈ q.frame.tree, q.frame.Anc D B →
        A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze sp (sp.slot q.time)) := by
  intro sp
  have hv := clean.1
  obtain ⟨l, hlj, hlf, B, hBk, hBr, _, hBq, _⟩ :=
    emitted_line_early_cut clean svc hb hs hxb hq hqa hy hjb hg hF
  refine ⟨eraseBlock B, hBq, hBr, fun D hD hDB => ?_⟩
  obtain ⟨E, hE, hEr⟩ := (castFrame_line hv hq hqa).2.2 hlj hBk hBq rfl D hD hDB
  exact hEr ▸ cast_pending_stamp_of_early_cut hv (head_cast_sends hv hq hqa).1.2.1 hlj hE hlf hKeep

/-- A cast of the slot holds the proposal of the slot that an honest voter supported at the slot
start: a cast before its deadline because its own frame has a block of the slot, and there is only
one; a cast at the deadline because the service relays the block within one delay. -/
private theorem slotStart_target_mem_castFrame (clean : CleanRun r) {g stop : Time}
    (svc : ACService r g stop) {v : V} {j k : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a d : HeadVote (Fintype.card V)}
    (ha : q.emittedHead = some a) (hs : 0 < a.slot) (hy : r.2.point.HonestAt v (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * a.slot) (hd : EmittedAt r d k)
    (hkt : r.2.cutTime (k + 1) = 4 * r.1.ΔAC * a.slot)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ d.target)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r (r.2.key d.signer) (k + 1)).node.fg.tree)
    (hBr : B.root = d.target.root) (hBs : B.slot = a.slot) (hPr : Proposed ep r k B)
    (hBh : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r j)) :
    ∃ C ∈ q.frame.tree, C.root = d.target.root ∧ C.slot = a.slot := by
  have hv := clean.1
  obtain ⟨⟨-, hj, e, he, -⟩, ht, -, hhi⟩ := head_cast_sends hv hq ha
  rcases hhi.lt_or_eq with hlt | heq
  · obtain ⟨C, hC, _, hCs⟩ := early_cast_target_slot hv hq ha (ht ▸ hlt)
    have hsucc : a.slot = (a.slot - 1) + 1 := by omega
    have hCB := slot_succ_tree_unique r hv (hBs.trans hsucc) hPr hq ha (ht ▸ hBh) C hC
      (hCs.trans hsucc)
    exact ⟨C, hC, (congrArg Goldilocks.Block.root hCB).trans hBr, hCs⟩
  · have hcut := emittedAt_honestCut hv hd
    have hm : max (r.2.cutTime (k + 1)) (4 * r.1.ΔAC * a.slot) = 4 * r.1.ΔAC * a.slot := by
      rw [hkt, max_self]
    have hBj := (block_entry_of_service hv svc hcut.1 hcut.2 hB hy (List.length_pos_of_mem he)
      (fun l hl hR => (head_cast_restarts hv hq ha l hl hR).trans (slotStart_le (Nat.sub_le _ _)))
      (hm.symm ▸ hg) (by rw [hm, ← heq]; exact hjb) (by rw [hm, ← heq])
      (cut_root_anc clean hq ha hy (honestBlocks_of_cut hv hcut hB) hBr hF)).1
    exact ⟨_, stored_mem_castFrame clean le_rfl hq ha hy hBj hBr hF, hBr, hBs⟩

/-- A released row not already below the origin names a common carrier in the
cast frame. Older carriers are early stamped; same-slot carriers are current proposals. -/
theorem origin_row_cast_carrier (clean : CleanRun r) {g stop : Time}
    (svc : ACService r g stop) (start : StartsAt r s₀)
    (budget : OptimisticCommitteeBudget r s₀.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} {x : Node} (hs : 0 < a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hsup : ∃ c₀ i₀, EmittedAt r c₀ i₀ ∧ c₀.slot < a.slot ∧ RunExtends r s₀.node c₀.target)
    (hEv : ∀ c, EventFrom r s₀ j c → CompatibleNodes r x c)
    (supporter : ∀ {w n p s z}, n < j → r.2.point.HonestAt w (evtTime r n) →
      s₀.slot ≤ s → SlottedConfirmation r w n p s z →
      ∃ b k, EmittedAt r b k ∧ k ≤ n ∧ b.slot = s ∧ RunExtends r z b.target)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    {Y : Beacon (Fintype.card V)} (hY : Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree)
    {att : Goldilocks.FG.Att (Fintype.card V)} (hatt : att ∈ Y.fgPayload)
    (hrow : HonestRow r j att) (hah : s₀.height < att.h)
    (hn : ¬ RunExtends r ⟨att.T, .pending⟩ x) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
      RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
      ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
        A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
          (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot) := by
  intro sp
  have hv := clean.1
  obtain ⟨⟨_, hj, _⟩, _, _, hd⟩ := head_cast_sends hv hq ha
  obtain ⟨i, hij, t, o, htd, hsend, ho, hm, hiHon⟩ :=
    signed_row_released_before_deadline hv hq ha hs hY hatt hrow
  obtain ⟨c, hxc, hzc, hc⟩ := origin_row_source clean start hEv hij hsend ho hm hah hiHon
    (fun hni => supporter (hni.trans_lt hij)) hn
  -- any block of a supporting HEAD above `c` that is in the frame is a common carrier
  have carrier {b : HeadVote (Fintype.card V)} (hcb : RunExtends r c b.target)
      {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBr : B.root = b.target.root) :
      Extends q.frame x ⟨B.root, b.target.status⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, b.target.status⟩ := by
    have h : (⟨B.root, b.target.status⟩ : Node) = b.target := by rw [hBr]
    rw [h]
    exact ⟨castFrame_extends_of_upper clean hq ha hy hF (hxc.trans hcb) ⟨B, hB, hBr⟩,
      hzc.trans hcb⟩
  have old {b : HeadVote (Fintype.card V)} {k : Nat} (hb : EmittedAt r b k) (hbs : b.slot < a.slot)
      (hcb : RunExtends r c b.target) : ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
        ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
          A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot) := by
    obtain ⟨B, hB, hBr, hstamp⟩ :=
      older_row_carrier clean svc hb hbs hq ha hy hjb hg hF (hxc.trans hcb) hKeep
    exact ⟨B, hB, b.target.status, (carrier hcb hB hBr).1, (carrier hcb hB hBr).2, Or.inl hstamp⟩
  rcases hc with rfl | ⟨w, n, p, s, b, k, hni, hw, hs₀, hc, hb, rfl, hki, hcb⟩
  · obtain ⟨c₀, i₀, hc₀, hs₀, hcb⟩ := hsup
    exact old hc₀ hs₀ hcb
  rcases row_cast_before_deadline hv hb hki hsend ho hm htd with hold | ⟨heq, _⟩
  · exact old hb hold hcb
  -- a confirmation of the cast's slot has a supporter that is honest through the cast
  rw [heq] at hs₀ hc
  obtain ⟨d, l, hln, hde, hds, hcd, hdh⟩ := row_optimistic_supporter_through_cast hv budget hs₀ hc
    hw (evtTime_mono hv (hni.trans hij.le) hj) (evtTime_bounds hv hj).2 hd
  have hli := hln.trans hni
  obtain hlt | ⟨_, hlt⟩ := row_cast_before_deadline hv hde hli hsend ho hm htd
  · exact (hlt.ne hds).elim
  have hi := (FGProjection.RunCuts.released_fg_attest r.2 hsend ho hm).1
  have hstart := fg_release_time_eq_slot_start hsend ho hm (hlt.symm.trans_le
    ((evtTime_mono hv hli (hij.trans hj)).trans_eq (evtTime_of_getElem hi))) htd
  obtain ⟨B, hB, hBr, hBs, hPr, hBp⟩ := row_slotStart_proposal hv hde hli (hds.symm ▸ hs)
    (hds.symm ▸ hlt) (v := r.2.key att.val) (by rwa [hds, ← hstart])
  obtain ⟨C, hC, hCr, hCs⟩ := slotStart_target_mem_castFrame clean svc hq ha hs hy hjb
    (hg.trans (slotStart_le (Nat.sub_le _ _))) hde hlt (hF.trans (hxc.trans hcd)) hB hBr
    (hBs.trans hds) hPr (hBp ▸ hdh)
  exact ⟨C, hC, d.target.status, (carrier hcd hC hCr).1, (carrier hcd hC hCr).2, Or.inr hCs⟩

/-- The PENDING node of a block extends to every status of its root. -/
private theorem extends_own_root {n : Nat} {Φ : Frame n} {B : Beacon n} (hB : B ∈ Φ.tree) {x : Node}
    (h : B.root = x.root) : Extends Φ ⟨B.root, .pending⟩ x := by
  have hx := split_extends hB .pending x.status (by simp)
  rw [h] at hx ⊢
  exact hx

/-- Freeze-restricted viability along the origin, with a viable descendant
whose branch is consistent with the exact refined status at the origin. -/
private theorem origin_restricted_viability (clean : CleanRun r)
    {g stop : Time} (svc : ACService r g stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hfail : FaultyShort r)
    (start : StartsAt r s₀) (hcmp : CompatibleNodes r x s₀.node)
    (hsup : ∃ c₀ i₀, EmittedAt r c₀ i₀ ∧ c₀.slot < a.slot ∧ RunExtends r s₀.node c₀.target)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    (∀ Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      ∀ att ∈ Y.fgPayload, HonestRow r j att → s₀.height < att.h →
      ¬ RunExtends r ⟨att.T, .pending⟩ x →
      ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
        ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
          A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot)) →
    let S := voterSet sp A q.frame q.time
    ∃ P ∈ q.frame.tree, P.root = x.root ∧
      (∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ x → B ∈ q.frame.viableTree S) ∧
      ∃ W ∈ S, W ∈ q.frame.viableHeads ∧
        (W = P ∨ Extends q.frame x ⟨W.root, .pending⟩ ∧
          ∀ D ∈ q.frame.tree, q.frame.Anc D W → D ∈ S) := by
  intro sp row S
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  have hslot := (cast_times hv hq ha (by omega)).1
  obtain ⟨st, hr, hbt, hf, _, hhi, _, _, _⟩ := Family.castStore_in_cut hq ha
  have hRoot := hf ▸ AC.erase_injOn hr
  have hBound : BoundTree q.frame.tree := hf ▸
    boundTree_erase (boundTree_iff.mpr fun Y hY X hX he =>
      boundTree_iff.mp hbt Y hY.1 X hX.1 he)
  have hsub := hhi.trans (store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy)
  have ancestry {B C : Beacon (Fintype.card V)} (hB : B ∈ st.tree) (hC : C ∈ st.tree)
      {u v : Node} (hu : B.root = u.root) (hv' : C.root = v.root) (h : RunExtends r u v) :
      st.Anc B C :=
    reachable_anc_of_honest_anc ((heldBlocks_coherent hv clean.2).1.mono honestBlocks_subset_held)
      hr hsub (honest_anc_of_runExtends hv clean.2 h (hsub hB) hu (hsub hC) hv') hC
  -- the block of a node below an older honest HEAD is stored, and its line is in the frozen set
  have early {z : Node} {d : HeadVote (Fintype.card V)} {n : Nat} (hd : EmittedAt r d n)
      (hds : d.slot < a.slot) (hzd : RunExtends r z d.target)
      (hFz : RunExtends r ⟨q.frame.F.root, .pending⟩ z) :
      ∃ P ∈ st.tree, st.Anc st.F P ∧ (eraseBlock P).root = z.root ∧
        ∀ D ∈ q.frame.tree, q.frame.Anc D (eraseBlock P) → D ∈ S := by
    obtain ⟨k, hkj, hkf, C, hC, hCr, _, hCq, hLineC⟩ :=
      emitted_line_early_cut clean svc hd hds hzd hq ha hy hjb hg hFz
    obtain ⟨P', hPq, hPr⟩ := root_of_extends_left ⟨eraseBlock C, hCq, hCr⟩ hLineC
    obtain ⟨P, ⟨hP, hFP⟩, rfl⟩ : P' ∈ (eraseFrame st.toFrame).tree := hf ▸ hPq
    refine ⟨P, hP, hFP, hPr, fun B hBq hBP => ?_⟩
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hRoot hBq
      ((extends_pending_of_anc_bound hBound hBP).trans ((extends_own_root hPq hPr).trans hLineC))
    obtain rfl := hRoot hD hCq (hDr.trans hCr.symm)
    obtain ⟨E, hE, hEr⟩ := (castFrame_line hv hq ha).2.2 hkj hC hCq rfl B hBq hBD
    exact voterSet_iff.mpr
      ⟨hBq, Or.inl (hEr ▸ cast_pending_stamp_of_early_cut hv hj hkj hE hkf hKeep)⟩
  obtain ⟨P, hP, hFP, hPr, hLineP⟩ := early hc hs hxc hF
  have hLine B (hB : B ∈ st.tree) (hFB : st.Anc st.F B) (hBP : st.Anc B P) : eraseBlock B ∈ S :=
    hLineP _ (hf ▸ ⟨B, ⟨hB, hFB⟩, rfl⟩)
      (hf ▸ anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFB hBP))
  have hPq : eraseBlock P ∈ q.frame.tree := hf ▸ ⟨P, ⟨hP, hFP⟩, rfl⟩
  let good := fun W : Beacon (Fintype.card V) =>
    W = P ∨ Extends q.frame x ⟨(eraseBlock W).root, .pending⟩ ∧
      ∀ D ∈ q.frame.tree, q.frame.Anc D (eraseBlock W) → D ∈ S
  -- a block of the line above the start's height: `P` itself, or the block of the start above it
  obtain ⟨T, hT, hPT, hTS, hGoodT, hTh⟩ : ∃ T ∈ st.tree, st.Anc P T ∧ eraseBlock T ∈ S ∧ good T ∧
      s₀.height < (st.σ T.root).h := by
    rcases hcmp with hxb | hbx
    · obtain ⟨c₀, i₀, hc₀, hs₀, hbc⟩ := hsup
      obtain ⟨T, hT, hFT, hTr, hLineT⟩ := early hc₀ hs₀ hbc (hF.trans hxb)
      have hTq : eraseBlock T ∈ q.frame.tree := hf ▸ ⟨T, ⟨hT, hFT⟩, rfl⟩
      refine ⟨T, hT, ancestry hP hT hPr hTr hxb, hLineT _ hTq .refl,
        Or.inr ⟨(congrArg (fun ρ => Extends q.frame x ⟨ρ, .pending⟩) hTr).mpr ?_, hLineT⟩,
        start.height_lt clean ⟨hj, hy⟩ hr hhi hT hTr ⟨T, hsub hT, .refl⟩⟩
      exact castFrame_extends_of_upper clean hq ha hy hF hxb ⟨_, hTq, hTr⟩
    · exact ⟨P, hP, .refl, hLine P hP hFP .refl, Or.inl rfl,
        start.height_lt clean ⟨hj, hy⟩ hr hhi hP hPr hbx⟩
  obtain ⟨W, _, hWS, hgW, _, hWv, hV⟩ := restricted_viable_line hr
    (certRows_inEvent clean hfail ⟨hj, hy⟩ hr hhi) hf hP hFP (good := good) (Or.inl rfl)
    hT hPT hTS hGoodT hTh hLine (by
      intro Y hY att hatt hh hah E hE hEr hEP
      obtain ⟨B', hBq, _, hxB, hEB, hstamp⟩ := row Y (hhi hY) att hatt hh hah fun h =>
        hEP (ancestry hE hP hEr hPr h)
      obtain ⟨B, ⟨hB, _⟩, rfl⟩ : B' ∈ (eraseFrame st.toFrame).tree := hf ▸ hBq
      have hLineB D (hD : D ∈ q.frame.tree) (hDB : q.frame.Anc D (eraseBlock B)) : D ∈ S :=
        voterSet_iff.mpr ⟨hD, hstamp.imp (fun h => h D hD hDB)
          (fun h => ⟨_, hBq, h.trans hslot.symm, hDB⟩)⟩
      have hPB : B = P ∨ x.root ≠ (eraseBlock B).root := or_iff_not_imp_right.mpr fun h =>
        (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1 hB hP
          ((not_not.mp h).symm.trans hPr.symm)
      exact ⟨B, hB, hLineB _ hBq .refl,
        hPB.imp_right fun h => ⟨extends_pending_of_root hxB h, hLineB⟩,
        ancestry hP hB hPr rfl (runExtends_of_tally hv hj hy hq hxB), ancestry hE hB hEr rfl hEB⟩)
  refine ⟨eraseBlock P, hPq, hPr, ?_, eraseBlock W, hWS, hWv, hgW.imp_left (congrArg eraseBlock)⟩
  intro B hB hBx
  obtain ⟨P', hP', hP'r, hBP⟩ := anc_of_extends hRoot hB hBx
  exact hV _ hB ((castFrame_line hv hq ha).1 B hB) (hRoot hP' hPq (hP'r.trans hPr.symm) ▸ hBP)

open Classical in
/-- Restricted viability supplies the domain's beacon and status-binding child obligations.
Only the envelope and sample conditions for FULL nodes remain. -/
theorem origin_domain_of_full_checks (clean : CleanRun r)
    {g stop : Time} (svc : ACService r g stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hfail : FaultyShort r)
    (start : StartsAt r s₀) (hcmp : CompatibleNodes r x s₀.node)
    (hsup : ∃ c₀ i₀, EmittedAt r c₀ i₀ ∧ c₀.slot < a.slot ∧ RunExtends r s₀.node c₀.target)
    {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    (∀ Y ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      ∀ att ∈ Y.fgPayload, HonestRow r j att → s₀.height < att.h →
      ¬ RunExtends r ⟨att.T, .pending⟩ x →
      ∃ B ∈ q.frame.tree, ∃ st, Extends q.frame x ⟨B.root, st⟩ ∧
        RunExtends r ⟨att.T, .pending⟩ ⟨B.root, st⟩ ∧
        ((∀ D ∈ q.frame.tree, q.frame.Anc D B →
          A.targetStamp ⟨D.root, .pending⟩ < Goldilocks.AC.ETime.of
            (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨ B.slot = a.slot)) →
    WalkInput sp q false A →
    (∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ x →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧
          Extends q.frame ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B.root, .full⟩) →
    ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ z, Extends q.frame z x → dq z := by
  intro sp row hA hFull aq dq hqd
  obtain ⟨P, hP, hPr, hV, W, hWS, hWv, hgood⟩ :=
    origin_restricted_viability clean svc hc hs hxc hq ha hy hjb hg hF hfail start hcmp hsup
      hKeep row
  obtain ⟨_, _, _, _, _, hRoot, _⟩ := castFrame_facts clean.1 hq ha
  have hWm := (voterSet_iff.mp hWS).1
  have hne : q.frame.viableTree (voterSet sp A q.frame q.time) ≠ ∅ := fun he =>
    Set.notMem_empty P (he ▸ hV P hP (extends_own_root hP hPr))
  have hSet : voterDomainSet sp A q.frame q.time = voterSet sp A q.frame q.time :=
    voterDomainSet_eq.trans (ite_eq_right hne)
  have hTop (hn : x.status ≠ .pending) (B : Beacon (Fintype.card V)) (hB : B ∈ q.frame.tree)
      (hBr : B.root = x.root) : B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C x.status := by
    obtain rfl : P = B := hRoot hP hB (hPr.trans hBr.symm)
    rcases hgood with hWP | ⟨hpath, hline⟩
    · exact Or.inl (hWP ▸ hWv)
    rcases hpath.cases_head with he | ⟨z, he, hz⟩
    · exact (hn (congrArg Node.status he)).elim
    obtain ⟨B, hB, hBr, hsplit | ⟨hzp, C, hC, hCr, hb⟩⟩ := he
    · exact (hn hsplit.1).elim
    obtain rfl : B = P := hRoot hB hP (hBr.trans hPr.symm)
    have hz' : z = ⟨C.root, .pending⟩ := by cases z; simp_all only
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hRoot hC (hz' ▸ hz)
    have hCW : q.frame.Anc C W := (hRoot hD hWm hDr) ▸ hCD
    exact Or.inr ⟨C, hSet.symm ▸ ⟨hline C hC hCW, (castFrame_line clean.1 hq ha).1 C hC, W, hWS,
      hWv, hCW⟩, hb⟩
  refine dq_on_line hA hqd hRoot ⟨P, hP, hPr⟩ (fun B hB hb => hSet.symm ▸ hV B hB hb)
    (fun B hB hb => (hFull B hB hb).1) hTop ?_ ?_
  · intro y hy hfull
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨P, hP, hPr⟩ hy
    have he : y = ⟨B.root, .full⟩ := by cases y; simp_all only
    exact he.symm ▸ Or.inr (hFull B hB (he ▸ hy)).2.1
  · intro y hy C hC hCs he
    subst y
    exact (hFull C hC hy).2.2 C hC hCs rfl

open Classical in
/-- The origin's honest supporting cast supplies all three strict pre-freeze receipts
for every FULL node on the exact origin line. -/
theorem origin_full_receipts (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g stop : Time} (svc : ACService r g stop)
    {a c : HeadVote (Fintype.card V)} {j i : Nat} {x : Node}
    (hc : EmittedAt r c i) (hs : c.slot < a.slot) (hxc : RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) {A : State (Fintype.card V)}
    (hKeep : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.observations, e ∈ A.observations) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let f := Goldilocks.AC.freeze sp (sp.slot q.time)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ x →
      (∃ w < f, (B, w) ∈ A.blocks) ∧
      ∃ (P : Envelope (Fintype.card V)) (u τ : Time), P.Binds B id ∧
        (P, u) ∈ A.envelopes ∧ u < f ∧
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations ∧ τ < f := by
  intro sp f B hB hBx
  have hv := clean.1
  have hj := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hkf, C, hC, hCr, _, hCq, hLine⟩ :=
    emitted_line_early_cut clean svc hc hs hxc hq ha hy hjb hg hF
  have hBc := hBx.trans hLine
  have hentry {D : Beacon (Fintype.card V)}
      (hD : D ∈ (Reads.atCut r (r.2.key a.signer) k).node.fg.tree) :
      ∃ w < f, (eraseBlock D, w) ∈ A.blocks := by
    obtain ⟨w, hwt, hw⟩ := block_entry_of_early_cut hv hj hkj hD
    exact ⟨w, hwt.trans_lt hkf, (hKeep _ hw).elim id id⟩
  by_cases he : B.root = C.root
  · obtain ⟨_, _, _, _, _, hRoot, _⟩ := castFrame_facts hv hq ha
    obtain rfl : B = eraseBlock C := hRoot hB hCq he
    have hCh := store_subset_honestBlocks hv hj hy (Family.fg_blocks_mono hv _ (by omega) hC)
    obtain ⟨P, hP, ⟨u, hut, hu⟩, τ, hτt, hτ⟩ := earlier_full_receipts_before_freeze
      clean hS hSS svc hq ha hy hjb hg hc hs hCh (runExtends_of_tally hv hj hy hq hBc) hEnv hObs
    exact ⟨hentry hC, P, u, τ, hP, hu, hut, hτ, hτt⟩
  · have hp : Extends q.frame ⟨B.root, .full⟩ ⟨C.root, .pending⟩ := by
      have h := extends_pending_of_root hBc (he ∘ (·.trans hCr.symm))
      simpa only [← hCr] using h
    obtain ⟨_, ⟨D, hD, rfl⟩, P, u, τ, hb, hu, hut, hτ, hτt⟩ :=
      full_line_observations hv hj hkj hq hC hEnv hObs hB hp
    exact ⟨hentry hD, P, u, τ, hb, hu, hut.trans_lt hkf, hτ, hτt.trans_lt hkf⟩

/-- Above the origin, the older-slot induction supplies the line of every honest predecessor
ballot. Service makes those ballots countable in the successor's actual voter view. -/
private theorem older_origin_view_certificate (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j : Nat} {x : Node} (hs : s₀.slot < a.slot)
    (onLine : ∀ c i, EmittedAt r c i → c.slot = a.slot - 1 → RunExtends r x c.target)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ b ∈ q.heads.held, b.signer = k → b = c := by
  have hv := sleepy.clean.1
  obtain ⟨⟨-, hj, -⟩, htime, hlo, _⟩ := head_cast_sends hv hq hqa
  have ha := emittedAt_iff.mpr ⟨q, hq, hqa, htime.symm ▸ hy⟩
  have hσ : s₀.slot ≤ a.slot - 1 := by omega
  have hg : s₀.gst ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := sleepy.start.gst.trans (slotStart_le hσ)
  have hjh := (evtTime_bounds hv hj).2
  have target {c i} (hc : EmittedAt r c i) (hcs : c.slot = a.slot - 1) :=
    cast_predecessor_target_stamp sleepy.clean svc hq hqa hy hjh hg hc (by omega)
      (hF.trans (onLine _ _ hc hcs)) (castFrame_root_above_cut sleepy.clean hj hy hq hqa)
  have hslot : a.slot = (a.slot - 1) + 1 := by omega
  have hsH : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC ≤ r.2.horizon := by
    rw [hslot] at hlo
    push_cast at hlo
    linarith [r.1.ΔAC_pos]
  apply nextSlot_view_certificate hv svc hg hslot hq hqa (htime.symm ▸ hy) hjh
    (fun hseats hheld _ =>
      nextSlot_participant_margin sleepy (r.2.key a.signer) hσ hsH hseats hheld)
  · intro c i hc hcs _
    obtain ⟨B, hB, hBr, _⟩ := target hc hcs
    exact castFrame_extends_of_upper sleepy.clean hq hqa hy hF (onLine _ _ hc hcs) ⟨B, hB, hBr⟩
  · intro _ _ W hblocks p e ℓ he hℓ hfr hjoin hrow henv c i hc hcs _
    obtain ⟨B, hB, hBr, hBs, hpending, u, hu, hb⟩ := target hc hcs
    refine ⟨⟨B, hB, hBr, hBs, hpending⟩, ⟨B, u, hblocks hb, hBr, hu⟩, fun hfull => ?_⟩
    obtain ⟨P, v, hP, hv, hbind⟩ :=
      cast_predecessor_envelope_stamp sleepy.clean svc hq hqa ha hjh hg
      hc (by omega) hfull he hℓ hfr hjoin (tallyDelta_eq e ▸ hrow) hB hBr
    exact ⟨P, v, B, u, henv hP, hv, hblocks hb, hBr, hbind⟩

/-- A scoring ballot of a read names a beacon, and a FULL target an envelope, that the reader held
before the cutoff of the ballot's slot. -/
private theorem support_early_receipts (clean : CleanRun r) {w : V} {i : Nat}
    {Q : Tally (Fintype.card V)} {c : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r w i) (hi : i < r.2.events.length)
    (hk : Q.kind = .regular ∨ Q.kind = .optimistic) (hc : c ∈ Q.heads.support) :
    let early (m : Nat) := m ≤ i + 1 ∧ r.2.cutTime m < 4 * r.1.ΔAC * Q.slot + 2 * r.1.ΔAC
    ∃ (B : Beacon (Fintype.card V)) (m : Nat), early m ∧ B ∈ (Reads.atCut r w m).node.fg.tree ∧
      B.root = c.target.root ∧ B.slot ≤ c.slot ∧
      (B.slot = c.slot → c.target.status = .pending) ∧
      (c.target.status = .full → ∃ (P : Envelope (Fintype.card V)) (m : Nat) (u : Time), early m ∧
        (P, u) ∈ (Reads.atCut r w m).node.ac.envelopes ∧ P.Binds (eraseBlock B) id) := by
  intro early
  have hv := clean.1
  rcases hk with hk | hk
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := regularTally_native (y := w) (i := i)
      ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
      (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hQ hk
    obtain ⟨B, hB, hBr, hBs, hP, ⟨u, hu, hBu⟩, hf⟩ := regularSupport_early_receipts hv clean.2 hc
    obtain ⟨m, hm, hBm⟩ : ∃ m, early m ∧ B ∈ (Reads.atCut r w m).node.fg.tree := by
      by_cases hG : B.root = ep.genesisRoot
      · have hB0 := (Goldilocks.Store.accepted_tree _ _ _ _
          (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w 0)).1).2.2.1
        refine ⟨0, ⟨Nat.zero_le _, ?_⟩, (heldBlocks_coherent hv clean.2).1
          (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, 0, hB0⟩)
          (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) hG.symm ▸ hB0⟩
        have hΔ := r.1.ΔAC_pos
        change (0 : Time) < _
        positivity
      · obtain ⟨k, hk, hacc, hku⟩ := stamp_of_block_entry hv clean.2 hB hG hBu
        exact ⟨k + 1, ⟨by omega, hku.trans_lt hu⟩, Family.accept_tree hv hacc⟩
    refine ⟨B, m, hm, hBm, hBr, hBs, hP, fun h => ?_⟩
    obtain ⟨P, u, hPu, hu, hbind⟩ := hf h
    obtain ⟨n, hn, hnu, hPn⟩ := envelope_receipt_cut r.2 hv w hi.le hPu
    exact ⟨P, n, u, ⟨by omega, hnu.trans_lt hu⟩, hPn, hbind⟩
  · have hnow : early (i + 1) := ⟨le_rfl, ((tallyRead_timing hv hi hQ).2 hk).2⟩
    obtain ⟨⟨D, hD, hDr, hDs, hP⟩, -, hf⟩ :=
      (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hQ) hk c hc
    obtain ⟨B, hB, rfl⟩ := (tally_frame_retained r.2 hv w i hi Q hQ).2 hD
    refine ⟨B, i + 1, hnow, hB, hDr, hDs, hP, fun h => ?_⟩
    obtain ⟨P, u, hPu, Z, t, hZ, hZr, hbind⟩ := hf h
    have same {Z t} (hZ : (Z, t) ∈ (Reads.atCut r w (i + 1)).node.ac.blocks)
        (hZr : Z.root = c.target.root) : Z = eraseBlock B := by
      obtain ⟨T, hT, rfl⟩ :=
        (blockCorrespondence_iff.mp (blockCorrespondence_atCut r w (i + 1))).2.1 _ _ hZ
      exact congrArg eraseBlock ((heldBlocks_coherent hv clean.2).1
        (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, _, hT⟩)
        (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, _, hB⟩) (hZr.trans hDr.symm))
    refine ⟨P, i + 1, u, hnow, hPu, ?_⟩
    rcases hZ with hZ | hZ
    · exact same hZ hZr ▸ hbind
    · exact same hZ hZr ▸ (hbind : P.Binds (eraseBlock Z) id)

/-- A scoring ballot of an honest read that the next slot's voter view does not see equivocated is
supported there: the reader's early receipts reach the voter before the freeze. -/
private theorem nextSlot_resolve_support (clean : CleanRun r)
    {g stop : Time} (svc : ACService r g stop) {w : V} {i j : Nat} {x : Node}
    {Q q : Tally (Fintype.card V)} {a c : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r w i) (hi : i < r.2.events.length)
    (hw : r.2.point.HonestAt w (evtTime r i)) (hk : Q.kind = .regular ∨ Q.kind = .optimistic)
    (hs : a.slot = Q.slot + 1)
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hg : g ≤ 4 * r.1.ΔAC * Q.slot)
    (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (hc : c ∈ Q.heads.support) (hxc : Extends Q.frame x c.target)
    (uniq : ∀ d ∈ q.heads.held, d.signer = c.signer → d = c) :
    c ∈ q.heads.support ∧ Extends q.frame x c.target := by
  have hv := clean.1
  obtain ⟨⟨-, hj, -⟩, ht, _, _⟩ := head_cast_sends hv hq hqa
  have hyq := ht ▸ hy
  obtain ⟨hslot, hfreeze, _⟩ := cast_times hv hq hqa (by omega)
  rw [hs, Nat.add_sub_cancel] at hfreeze
  have hxc := runExtends_of_tally hv hi hw hQ hxc
  have hFc := hF.trans hxc
  have hcut {m} (hm : m ≤ i + 1) : HonestCut r w m := honestCut_of_le hv hm ⟨hi, hw⟩
  obtain ⟨B, m, ⟨hm, hmt⟩, hB, hBr, hBs, hP, hFull⟩ := support_early_receipts clean hQ hi hk hc
  obtain ⟨k, hkj, hBk, hkf⟩ := cast_line_stored_svc hv svc hy hq hqa (by omega) hjb
    (by rwa [hs, Nat.add_sub_cancel]) (hcut hm).1 (hcut hm).2 hB
    (by rw [hs, Nat.add_sub_cancel]; exact hmt.le)
    (cut_root_anc clean hq hqa hy (honestBlocks_of_cut hv (hcut hm) hB) hBr hFc)
  have hBq := stored_mem_castFrame clean hkj hq hqa hy hBk hBr hFc
  refine ⟨?_, castFrame_extends_of_upper clean hq hqa hy hF hxc ⟨_, hBq, hBr⟩⟩
  obtain ⟨W, hview, hcs, ⟨_, hVote, hBlocks, p, e, ℓ, he, hℓ, hfr, hjoin, hrow, hEnv⟩ |
    ⟨b, hb, d, hd, hbd, hbk, hdk, _, _⟩⟩ :=
    supporter_receipt_at_nextSlot hv svc hg hQ hi hw hk hq hqa hyq hs hjb hc
  · obtain ⟨u, hu, hBu⟩ := block_entry_of_early_cut hv hj hkj hBk
    rw [hview]
    refine (AC.views_mem_of_pool (by omega) hcs hVote ⟨_, hBq, hBr, hBs, hP⟩
      ⟨_, u, hBlocks hBu, hBr, hu.trans_lt hkf⟩ fun hf => ?_).2
    obtain ⟨P, n, v, ⟨hn, hnt⟩, hPv, hbind⟩ := hFull hf
    obtain ⟨l, hl, had⟩ := Family.envelope_admitted hv w ⟨v, hPv⟩
    have hln := cutTime_le hv (Nat.succ_le_of_lt hl) (hcut hn).1
    obtain ⟨B', hB', he'⟩ := hfr ▸ hBq
    obtain ⟨t, ht, hPt⟩ := nextSlot_early_envelope_relay_at_call hv svc
      (emittedAt_iff.mpr ⟨q, hq, hqa, hyq⟩) hs hjb (honestAt_of_le hln (hcut hn).2) hg
      (hln.trans_lt hnt) had he hℓ ⟨ℓ, hℓ, hjoin,
        Or.inl (List.ne_nil_of_mem (tallyDelta_eq e ▸ hrow)), B', hB',
        (he' ▸ hbind : P.Binds (eraseBlock B') id)⟩
    exact ⟨P, t, _, u, hEnv hPt, hfreeze.symm ▸ ht, hBlocks hBu, hBr, hbind⟩
  · exact (hbd ((uniq b hb hbk).trans (uniq d hd hdk).symm)).elim

open Classical in
/-- The predecessor committee bounds both the participants and the equivocating
participants of the actual successor view. The budget is at the later lookahead,
not the optimistic reader's own time. -/
private theorem nextSlot_view_committee_bounds (hv : (epbsSystem ep V).Valid r)
    {g stop : Time} (svc : ACService r g stop)
    {a : HeadVote (Fintype.card V)} {j s : Nat} (hs : a.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (budget : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
        (min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats) :
    q.heads.participants.card ≤ min (Fintype.card V) ep.headSeats ∧
    2 * (q.heads.participants.filter fun k =>
      1 < (q.heads.held.filter fun b => b.signer = k).card).card <
        min (Fintype.card V) ep.headSeats := by
  obtain ⟨⟨-, hj, -⟩, _, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hhor := (evtTime_bounds hv hj).2
  rw [hs] at hlo hhi
  push_cast at hlo hhi
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hseats, huniq⟩ := nextSlot_view_seats hv svc hs hq hqa hy
  refine ⟨(Finset.card_le_card hseats).trans_eq (headSeats_card hv s), ?_⟩
  refine (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_)).trans_lt
    (budget (by linarith) (headSeats_nonempty hv (r.2.key a.signer) s))
  obtain ⟨hp, hEq⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hseats hp, fun hh => ?_⟩
  obtain ⟨b, hb, c, hc, hne⟩ := Finset.one_lt_card.mp hEq
  rw [Finset.mem_filter] at hb hc
  exact hne ((huniq b hb.1 (honestAt_of_le (le_min (by linarith) hhor) (hb.2 ▸ hh))).2.2 c hc.1
    (hc.2.trans hb.2.symm)).symm

open Classical in
/-- **A cover of a view for `x`**: seats that equivocate in the view or support a node above `x`
there, more than the other participants and the equivocators together. -/
private def SeatCover (q : Tally (Fintype.card V)) (x : Node) : Prop :=
  ∃ S : Finset (Fin (Fintype.card V)),
    (∀ k ∈ S, k ∈ q.heads.participants ∧
      (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
        ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
    (q.heads.participants.filter fun k => k ∉ S ∨
      1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card

open Classical in
/-- The strict-cut induction and either kind of first successor furnish the
same wildcard cover for the walk's refined choices. -/
theorem origin_view_cover (clean : CleanRun r) {g stop : Time} (svc : ACService r g stop)
    {a : HeadVote (Fintype.card V)} {j s : Nat} {x : Node}
    (hg : g ≤ 4 * r.1.ΔAC * s)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (hjb : evtTime r j ≤ stop) (hF : RunExtends r ⟨q.frame.F.root, .pending⟩ x)
    (cases : (∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
          Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c) ∨
      a.slot = s + 1 ∧ OriginBy r stop s x)
    (budget : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty →
      2 * ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k)
        (min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon)).card <
          min (Fintype.card V) ep.headSeats) :
    ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card := by
  have hv := clean.1
  -- a majority of seats, each with one ballot, is a cover
  have uniqueCover (H : Finset (Fin (Fintype.card V)))
      (hmaj : q.heads.participants.card < 2 * H.card)
      (hH : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
        Extends q.frame x c.target ∧ ∀ d ∈ q.heads.held, d.signer = k → d = c) :
      SeatCover q x := by
    have hsub : H ⊆ q.heads.participants := fun k hk =>
      let ⟨c, hc, hck, _⟩ := hH k hk
      Finset.mem_image.mpr ⟨c, hc, hck⟩
    refine ⟨H, fun k hk => ⟨hsub hk, Or.inr ?_⟩, count_of_unique _ _ _ hsub (fun k hk he => ?_)
      hmaj⟩ <;> obtain ⟨c, hc, hck, hsup, hxc, uniq⟩ := hH k hk
    · exact ⟨c, hc, hck, hsup, hxc⟩
    · exact (not_lt_of_ge (signer_filter_card_le_one _ k c uniq)) he
  rcases cases with ⟨H, _, hmaj, hH⟩ | ⟨hslot, hx⟩
  · exact uniqueCover H hmaj hH
  obtain ⟨w, i, p, hi, hib, hw, hsel⟩ := originBy_iff.mp hx
  obtain ⟨_, Q, hQ, rfl, hconf⟩ := hsel.read hv
  have hyq := (head_cast_sends hv hq hqa).2.1 ▸ hy
  have resolve (hk : Q.kind = .regular ∨ Q.kind = .optimistic) c (hc : c ∈ Q.heads.support) hxc :=
    nextSlot_resolve_support clean svc hQ hi hw hk hslot hq hqa hy hjb hg hF hc hxc
  rcases Compat.confirms_iff.mp hconf with ⟨hk, hreg⟩ | ⟨hk, _⟩
  · -- neither relay identifies held names with support; together they transfer the exact majority
    obtain ⟨H, hmaj, hH⟩ := regularMajority_successor_cover Q.heads q.heads
      (Extends Q.frame x) (Extends q.frame x)
      (fun c => supporter_relay_to_nextSlot hv svc hg hQ hi hw (Or.inl hk) hq hqa hyq hslot hjb)
      (fun c => nextSlot_held_relay_to_regular hv svc hg hQ hw hk hq hqa hyq hslot hib)
      (resolve (Or.inl hk)) (Confirmation.deepest_spec hreg).1.2
    exact uniqueCover H hmaj hH
  -- the optimistic quorum: a supporter not resolved in the view is seen to equivocate
  obtain ⟨hquorum, hSupp⟩ := optimistic_quorum (r := r) hk hconf
  obtain ⟨hpart, heq⟩ := nextSlot_view_committee_bounds hv svc hslot hq hqa hyq budget
  let E := q.heads.participants.filter fun k =>
    1 < (q.heads.held.filter fun b => b.signer = k).card
  have hS : ∀ k ∈ (optimisticSupporters Q x).image Ballot.signer, k ∈ q.heads.participants ∧
      (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
        ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target) := by
    intro k hkS
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hkS
    obtain ⟨hcQ, hxc⟩ := hSupp c hc
    rcases holdsOrEquivocates_iff.mp (supporter_relay_to_nextSlot hv svc hg hQ hi hw (Or.inr hk) hq
      hqa hyq hslot hjb hcQ) with hh | ⟨b, hb, d, hd, hbd, _, _, hbk, hdk, _⟩
    · refine ⟨Finset.mem_image_of_mem _ hh, or_iff_not_imp_left.mpr fun h1 => ?_⟩
      exact ⟨c, hh, rfl, resolve (Or.inr hk) c hcQ hxc fun d hd hdk => Finset.card_le_one.mp
        (not_lt.mp h1) d (Finset.mem_filter.mpr ⟨hd, hdk⟩) c (Finset.mem_filter.mpr ⟨hh, rfl⟩)⟩
    · exact ⟨Finset.mem_image.mpr ⟨b, hb, hbk⟩, Or.inl (Finset.one_lt_card.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hbk⟩, d, Finset.mem_filter.mpr ⟨hd, hdk⟩, hbd⟩)⟩
  refine ⟨_, hS, ?_⟩
  have hsum := Finset.card_sdiff_add_card_eq_card fun k hk => (hS k hk).1
  have hbad := Finset.card_union_le (q.heads.participants \
    (optimisticSupporters Q x).image Ballot.signer) E
  rw [← Finset.filter_notMem_eq_sdiff, ← Finset.filter_or] at hbad
  rw [← Finset.filter_notMem_eq_sdiff] at hsum
  change 2 * E.card < _ at heq
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * _ at hquorum
  omega

private theorem supported_target_slot {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {c : HeadVote sp.n} (hc : c ∈ (AC.views sp A Φ t false).support) :
    ∃ C ∈ Φ.tree, C.root = c.target.root ∧ C.slot ≤ c.slot ∧
      (C.slot = c.slot → c.target.status = .pending) := by
  classical
  have merged (s : Nat) (ds : List (Declaration sp.n Node)) (d : Declaration sp.n Node)
      (hd : c ∈ d.support → A.headStamp Φ c < ⊤)
      (hc : c ∈ (d.merge s ds A.heads.counts (fun v => A.headStamp Φ v < ⊤)).support) :
      A.headStamp Φ c < ⊤ := by
    induction ds generalizing d with
    | nil => exact hd hc
    | cons d' ds ih =>
      apply ih _ _ hc
      intro h
      simp only [Finset.mem_union, Finset.mem_filter] at h
      rcases h with h | h
      · exact hd h
      · exact h.2
  by_cases h0 : sp.slot t = 0
  · simp [AC.views, h0] at hc
  simp only [AC.views, h0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hc
  have hr := merged _ _ _ (fun h => by
    simp only [State.headView, Pool.read, Finset.mem_filter] at h
    exact h.2.trans_le le_top) hc
  unfold State.headStamp at hr
  split at hr
  · assumption
  · exact (lt_irrefl _ hr).elim

open Classical in
/-- The strict ballot margin carries the actual emitting walk through `x` once the
freeze-restricted domain retains its line and `tryHead` can sample its FULL ancestors. -/
theorem cast_above_origin_of_domain (clean : CleanRun r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {x : Node}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j))
    (cover : ∃ S : Finset (Fin (Fintype.card V)),
      (∀ k ∈ S, k ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun b => b.signer = k).card ∨
          ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame x c.target)) ∧
      (q.heads.participants.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun b => b.signer = k).card).card < S.card)
    {A : State (Fintype.card V)}
    (hA : WalkInput (Family.params (Reads.atCut r (r.2.key a.signer) j)) q false A)
    (hem : ∃ self e, e ∈ (AC.tryHead (Family.params (Reads.atCut r (r.2.key a.signer) j))
      A q.frame q.time self).2 ∧ e.msg = .head a)
    (hl : ∀ l ∈ A.locks,
      (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≤ l.expiry →
      CompatibleNodes r x l.target)
    (hDom : ∀ aq dq, q.walkDomain = some (aq, dq) →
      ∀ z, Extends q.frame z x → dq z)
    (hReady : let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ x →
        ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) : RunExtends r x a.target := by
  have hv := clean.1
  have hj := (head_cast_sends hv hq hqa).1.2.1
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hA
  obtain ⟨_, -, -, -, ht, hRoot, hFm, hanch⟩ := castFrame_facts hv hq hqa
  obtain ⟨_, _, _, hslot, _⟩ := walkInput_of_head_cast_lower r hv hq hqa
  obtain ⟨S, hS, hBad⟩ := cover
  have hsub : S ⊆ q.heads.participants := fun k hk => (hS k hk).1
  have hex : ∃ c ∈ q.heads.held, c ∈ q.heads.support ∧ Extends q.frame x c.target := by
    by_contra! h
    have hle : S ⊆ q.heads.participants.filter (fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun c => c.signer = k).card) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨hsub hk, Or.inr ?_⟩
      rcases (hS k hk).2 with he | ⟨c, hc, _, hsup, hxc⟩
      · exact he
      · exact (h c hc hsup hxc).elim
    exact (not_lt_of_ge (Finset.card_le_card hle)) hBad
  obtain ⟨c, hc, hsup, hxc⟩ := hex
  obtain ⟨hcs, _⟩ := AC.views_held_counts ((walk_head_eq hA hqd).1 ▸ hc)
  obtain ⟨C, hC, hCr, hCs, hCp⟩ := supported_target_slot ((walk_head_eq hA hqd).1 ▸ hsup)
  obtain ⟨B, hB, hBr⟩ := root_of_extends_left ⟨C, hC, hCr⟩ hxc
  have hxroot : ∃ B ∈ q.frame.tree, B.root = x.root := ⟨B, hB, hBr⟩
  have hFx := hanch x hxroot
  have hcmp := walk_anchor_comparable hA hqd hRoot hFx fun l hm he hL =>
    (hl l hm he).imp (castFrame_extends_of_run clean hj hy hq hqa hxroot hL)
      (castFrame_extends_of_run clean hj hy hq hqa hL hxroot)
  have old {D : Beacon (Fintype.card V)} (hD : D ∈ q.frame.tree) {z : Node}
      (hDr : D.root = z.root) (hz : z.status ≠ .pending) (hzx : Extends q.frame z x) :
      D.slot + 2 ≤ a.slot := by
    rcases root_or_slot_lt hRoot (hzx.trans hxc) hD hDr with ⟨he, hp | he'⟩ | ⟨E, hE, hEr, hDE⟩
    · exact (hz hp).elim
    · have hDC := hRoot hD hC (hDr.trans (he.symm.trans hCr.symm))
      subst D
      have hlt : C.slot < c.slot := lt_of_le_of_ne hCs fun heq => hz (he'.symm ▸ hCp heq)
      omega
    · have hEC := hRoot hE hC (hEr.trans hCr.symm)
      subst E
      omega
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hH : Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
    rcases hcmp with hax | hxa
    · refine walk_through_of_cover hA hqd ht hRoot hB hBr.symm hax .refl S hS hBad ?_ ?_
      · intro B C st hB hC hBind _ hCx
        have hBC : Extends q.frame ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
          .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
        have hst : st ≠ .pending := fun h => by rw [h] at hBind; exact hBind.2.2
        exact ⟨hDom aq dq hqd _ hCx, hDom aq dq hqd _ (hBC.trans hCx),
          hslot ▸ old hB rfl hst (hBC.trans hCx)⟩
      · exact fun h => ⟨hDom aq dq hqd _ .refl, hslot ▸ old hB hBr h .refl⟩
    · have haq : ∃ B ∈ q.frame.tree, B.root = aq.root := by
        rw [walkInput_anchor hA hqd]
        exact AC.anchor_root (sp := sp) (Φ := q.frame) hFm
      obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) haq
      rw [(walk_head_eq hA hqd).2.2]
      refine hxa.trans ?_
      have hw := headWalk_extends aq (sp.slot q.time) q.heads q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false) dq A.holds
        q.frame.tree.ncard _ aq.status hB
      rwa [hBr] at hw
  obtain ⟨self, e, he, hea⟩ := hem
  exact runExtends_of_tally hv hj hy hq (AC.tryHead_target_of_walk_le ht hRoot hFm
    hFx hH hReady self e he a hea)

/-- Strict event-index induction: every honest later-slot cast carries the exact origin. -/
theorem sleepy_votesBefore (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) : ∀ j, VotesBefore r s₀ j := by
  classical
  refine votesBefore_of_cast_step fun j votes s x hx y p a hha hs => ?_
  have hv := sleepy.clean.1
  obtain ⟨hj, hy, _⟩ := honestHeadAt_iff.mp hha
  obtain ⟨q, hq, hqa, ht⟩ := tally_of_honestHeadAt hv hha
  obtain rfl := emitted_signer_key hv hq hqa
  have ha : EmittedAt r a j := emittedAt_iff.mpr ⟨q, hq, hqa, ht.symm ▸ hy⟩
  have hsupp := hx.supporter_before_later_cast sleepy svc ha hs
  have hEv c (hc : EventFrom r s₀ j c) : CompatibleNodes r x c :=
    compatible_of_origin_votesBefore sleepy svc votes hx hsupp hc
  rcases cast_root_compatible_with_origin sleepy hj hy hq hqa hEv with hF | hF
  · exact cast_extends_below_root hv hj hy hq hqa hF
  have hσ : s₀.slot < a.slot := hx.slot_le.trans_lt hs
  obtain ⟨hqs, _, hfs⟩ := cast_times hv hq hqa (by omega)
  -- the walk's locks are compatible with the origin
  obtain ⟨A, hA, hem, hlocks, hKeep, hEnv, hObs⟩ := castLocks_compatible sleepy.clean hj hy hq hqa
    (fun l hl hlive => by
      have h1 : l.expiry ≤ l.slot + ep.k := Family.lockExpiry_atCut r _ j l hl
      obtain ⟨c, hc, hlc⟩ := lock_from hv sleepy.start
        (honestCut_of_le hv (Nat.le_succ j) ⟨hj, hy⟩) hl (by omega)
      exact ⟨c, hEv c hc, hlc⟩)
    (fun _ _ _ _ hQi hqi hlt hc => compatible_of_tally_at_cast sleepy svc votes hx hy
      hQi hqa hs hqi hlt hc)
  have hjb := (evtTime_bounds hv hj).2
  obtain ⟨_, _, _, c, _, _, hc, hcs, hxc⟩ := hsupp
  obtain ⟨_, _, _, c₀, _, _, hc₀, hcs₀, hbc₀⟩ :=
    OriginFrom.start.supporter_before_later_cast sleepy svc ha hσ
  have hgs : s₀.gst ≤ 4 * r.1.ΔAC * s := sleepy.start.gst.trans (slotStart_le hx.slot_le)
  have hg : s₀.gst ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := hgs.trans (slotStart_le (by omega))
  obtain ⟨hS, hSS⟩ := relayed_of_valid hv
  have hRec := origin_full_receipts sleepy.clean hS hSS svc hc (hcs ▸ hs) hxc hq hqa hy hjb hg hF
    hKeep hEnv hObs
  obtain ⟨_, -, -, -, -, hRoot, -⟩ := castFrame_facts hv hq hqa
  have older (h : ∀ c i, EmittedAt r c i → c.slot = a.slot - 1 → RunExtends r x c.target) :=
    older_origin_view_certificate sleepy svc hσ h hq hqa hy hF
  have hCover := origin_view_cover sleepy.clean svc hgs hq hqa hy hjb hF (by
      rcases Nat.lt_or_ge s (a.slot - 1) with hold | hadj
      · exact .inl (older fun c i hc hcs =>
          predecessor_extends_of_votesBefore hv votes hx ha hc (by omega) (by omega))
      · rcases (originFrom_iff.mp hx).2 with hx' | ⟨hs₀, rfl⟩
        · exact .inr ⟨by omega, hx'⟩
        · exact .inl (older fun c i hc hcs => sleepy.start.votes c i hc (by omega)))
    (fun ht _ => sleepy_committee_faults sleepy (r.2.key a.signer) hx.slot_le ht)
  refine cast_above_origin_of_domain sleepy.clean hq hqa hy hCover hA hem hlocks
    (origin_domain_of_full_checks sleepy.clean svc hc (hcs ▸ hs) hxc hq hqa hy hjb hg hF
      sleepy.fail sleepy.start (hEv _ .start) ⟨c₀, _, hc₀, hcs₀.trans_lt hσ, hbc₀⟩ hKeep
      (fun Y hY att hatt hh hah hn =>
        origin_row_cast_carrier sleepy.clean svc sleepy.start
          (sleepy_optimistic_committee_budget sleepy) (by omega) hq hqa hy hjb hg
          ⟨c₀, _, hc₀, hcs₀.trans_lt hσ, hbc₀⟩ hEv (fun hnj hw hs' hz => by
            obtain ⟨_, i, _, b, _, hb, hin, hbs, hzb⟩ := hz.sleepy_supporter_index sleepy svc hs' hw
              ((evtTime_mono hv hnj.le hj).trans hjb)
            exact ⟨b, i, hb, hin, hbs, hzb⟩) hF hY hatt hh hah hn hKeep) hA ?_) ?_
  · intro B hB hBx
    obtain ⟨⟨w, hwt, hw⟩, P, u, τ, hP, hu, hut, hτ, hτt⟩ := hRec B hB hBx
    refine ⟨⟨P, ⟨u, hu⟩, hP, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨stamp_lt_of_entry hw rfl hwt,
        stamp_lt_of_entry hu ⟨B, w, hw, rfl, hP⟩ hut⟩
    · intro D hD _ he
      obtain rfl := hRoot hD hB (congrArg Node.root he).symm
      exact Or.inr ⟨⟨(D, w), hw, rfl, hwt⟩, (P, u), hu, hP, hut,
        (⟨P.slot, P.root, P.payload⟩, τ), hτ,
        (envelopePayload_eq P).symm.trans (payloadId_of_binds hP).symm, hτt⟩
  · intro sp B hB hBx
    obtain ⟨_, P, u, τ, hP, hu, _, hτ, hτt⟩ := hRec B hB hBx
    exact ⟨P, ⟨u, hu⟩, hP, τ, hτt.trans hfs, hτ⟩

/-- Any two honest confirmation events already observed at a cut are compatible. -/
theorem sleepy_eventSafety (sleepy : SleepyFrom r s₀)
    (svc : ACService r s₀.gst r.2.horizon) (hne : (HonestBlocks r).Nonempty) :
    ∀ i x y, EventFrom r s₀ i x → EventFrom r s₀ i y → CompatibleNodes r x y :=
  fun i _ _ => eventSafety_of_votesBefore sleepy svc hne (sleepy_votesBefore sleepy svc i)

section Start

variable (sleepy : SleepyFrom r s₀) (svc : ACService r s₀.gst r.2.horizon)
include sleepy svc

/-- **Nodes confirmed from the start on are compatible**, in a run with an honest cut. -/
theorem SleepyFrom.compatible {y : V} {k : Nat} (hk : HonestCut r y k) {i j : Nat} {x z : Node}
    (hx : EventFrom r s₀ i x) (hz : EventFrom r s₀ j z) : CompatibleNodes r x z :=
  sleepy_eventSafety sleepy svc ⟨_, honestBlocks_of_cut sleepy.clean.1 hk
    (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1).1⟩ (max i j) x z
    (hx.mono (le_max_left _ _)) (hz.mono (le_max_right _ _))

/-- A node below one confirmed from the start on is compatible with all of these. -/
theorem SleepyFrom.compatible_of_le {y : V} {k : Nat} (hk : HonestCut r y k) {i j : Nat}
    {b x z : Node} (hz : EventFrom r s₀ j z) (hbz : RunExtends r b z) (hx : EventFrom r s₀ i x) :
    CompatibleNodes r x b :=
  (sleepy.compatible svc hk hx hz).below sleepy.clean hbz

/-- Every honest HEAD of a slot after an origin's extends it. -/
theorem SleepyFrom.origin_le_vote {s : Nat} {x : Node} (hx : OriginFrom r s₀ s x)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) (hs : s < a.slot) :
    RunExtends r x a.target := by
  obtain ⟨q, hq, hqa, hw⟩ := emittedAt_iff.mp ha
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded sleepy.clean.1 hq hqa hw
  exact (sleepy_votesBefore sleepy svc (j + 1)).extends hx (Nat.lt_succ_self j) hp hs

/-- Every honest HEAD of a slot after a confirmation's extends the confirmed node. -/
theorem SleepyFrom.confirmed_le_vote {y : V} {i p s : Nat} {x : Node}
    (hy : r.2.point.HonestAt y (evtTime r i)) (hs₀ : s₀.slot ≤ s)
    (hx : SlottedConfirmation r y i p s x) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) (hs : s < a.slot) : RunExtends r x a.target :=
  have hi := hx.event_lt_length
  sleepy.origin_le_vote svc (originFrom_iff.mpr ⟨hs₀, .inl (originBy_iff.mpr ⟨y, i, p, hi,
    (evtTime_bounds sleepy.1.1 hi).2, hy, hx⟩)⟩) ha hs

/-- Every honest HEAD from the slot of the start on extends its block. -/
theorem SleepyFrom.start_le_vote {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hs : s₀.slot ≤ a.slot) : RunExtends r s₀.node a.target :=
  hs.lt_or_eq.elim (sleepy.origin_le_vote svc .start ha) fun h => sleepy.start.votes a j ha h.symm

end Start

end Consensus.EpbsGoldilocks

end
