module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Majority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Seen
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Viable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Voter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastRoot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # In a sleepy run every honest vote of the next slot is for FULL -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- What the argument uses about the block `B` of the start's slot: every honest vote of its slot
is for it, its envelope is out in time, and the honest payload votes are a majority. -/
structure PayloadStart (r : (epbsSystem ep V).Run) (st : Start) (B : Beacon (Fintype.card V)) :
    Prop where
  run : SleepyFrom r st
  service : ACService r st.gst r.2.horizon
  block : B ∈ HonestBlocks r
  root : st.root = B.root
  slot : st.slot = B.slot
  votes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩
  envelope : EnvelopeBy r B (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
  majority : PayloadMajority r B

variable {B : Beacon (Fintype.card V)}

/-- The edge from the block to its FULL status. -/
private theorem PayloadStart.edge (h : PayloadStart r st B) :
    RunExtends r ⟨B.root, .pending⟩ ⟨B.root, .full⟩ :=
  ⟨B, h.block, .single ⟨B, h.block, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩⟩

/-- A node at or below FULL of the block is FULL of it, or at or below the block. -/
private theorem below_full {x : Node} (h : RunExtends r x ⟨B.root, .full⟩) :
    x = ⟨B.root, .full⟩ ∨ RunExtends r x ⟨B.root, .pending⟩ := by
  obtain ⟨G, hG, h⟩ := h
  rcases h.cases_tail with h1 | ⟨z, hz, X, hX, hXz, h1 | h1⟩
  · exact Or.inl h1.symm
  · obtain ⟨zr, zs⟩ := z
    obtain ⟨h1, h2, -⟩ := h1
    cases h1
    have h3 : X.root = zr := hXz
    have h4 : B.root = X.root := h2
    exact Or.inr ⟨G, hG, by rwa [h4, h3]⟩
  · cases h1.1

/-- **A node confirmed before the cast is comparable with FULL of the block**, if the votes of the
next slot before the cast are at or above it. -/
private theorem PayloadStart.events (h : PayloadStart r st B) {j : Nat}
    (hjl : j < r.2.events.length)
    (ht : evtTime r j < 4 * r.1.ΔAC * (B.slot + 2 : Nat))
    (ih : ∀ c i, i < j → EmittedAt r c i → c.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .full⟩ c.target) :
    ∀ c, EventFrom r st j c → CompatibleNodes r ⟨B.root, .full⟩ c := by
  intro c hc
  rcases eventFrom_iff.mp hc with rfl | ⟨w, k, p, s, hk, hw, hσ, hc⟩
  · refine Or.inr ?_
    change RunExtends r ⟨st.root, .pending⟩ _
    rw [h.root]
    exact h.edge
  have hv := h.run.clean.1
  have hkj := evtTime_mono hv hk.le hjl
  have hkl := hk.trans hjl
  have hH := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (k + 1) hkl
  obtain ⟨-, i, -, v, -, hv', hik, hvs, hcv⟩ := hc.sleepy_supporter_index h.run h.service hσ hw hH
  have hlab := event_label_le hv hc
  have hs2 : s < B.slot + 2 := by
    by_contra! hn
    have := slotStart_le (E := r.1) hn
    change 4 * r.1.ΔAC * (B.slot + 2 : Nat) ≤ 4 * r.1.ΔAC * s at this
    linarith
  rw [h.slot] at hσ
  rcases hσ.eq_or_lt with h1 | h1
  · rw [h.votes v i hv' (hvs.trans h1.symm)] at hcv
    exact Or.inr (runExtends_trans hcv h.edge)
  · exact run_extends_total h.run.clean (ih v i (hik.trans_lt hk) hv' (by omega)) hcv

/-- The current cast's honest ballot cannot enter its pre-emission support via any
of the three replay sources. The cut's voted bound uses retained tallies, so it
also rules out a prior emission when a restart intervenes. -/
private theorem own_head_absent_before_cast (hv : (epbsSystem ep V).Valid r)
    {j : Nat} (hj : j < r.2.events.length) {a : HeadVote (Fintype.card V)}
    (hon : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)) {guard : Int}
    (hcut : (Reads.atCut r (r.2.key a.signer) j).node.ac.voted ≤ guard)
    (hguard : guard < (a.slot : Int))
    (hsource : (∃ t, (a, t) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) ∨
      (∃ o x, r.2.events[j]? = some (.deliver (r.2.key a.signer) o (evtTime r j)) ∧ x ∈ o.parts ∧
        x.msg = .data (.ac (.head a)) ∧ Wire.authentic x (.head a)) ∨
      (a.slot : Int) ≤ guard) : False := by
  obtain ⟨i, hij, ha⟩ := pre_cast_supporter_emitted_earlier hv hj hon hguard hsource
  obtain ⟨q, hq, hqa, _⟩ := emittedAt_iff.mp ha
  have hmem : q ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have persist : ∀ k, i + 1 ≤ k → q ∈ (Reads.atCut r (r.2.key a.signer) k).node.ac.tallies := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmem
    | succ k _ ih =>
      obtain ⟨qs, hqs, _⟩ := Compat.wMoved_iff.mp
        (wMoved_atCut_succ (r := r) (r.2.key a.signer) (j := k))
      rw [hqs]
      exact List.mem_append_right qs ih
  have hprior := (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj.le)).2.1 q (persist j hij) a hqa
  exact (not_le_of_gt hguard) (hprior.trans hcut)

/-- **In a sleepy run every honest vote of the next slot is at or above FULL.** -/
theorem PayloadStart.next_votes_full (h : PayloadStart r st B) :
    ∀ j a, EmittedAt r a j → a.slot = B.slot + 1 → RunExtends r ⟨B.root, .full⟩ a.target := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro a ha hs
  classical
  have hv := h.run.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨q, hq, hqa, hh⟩ := emittedAt_iff.1 ha
  obtain ⟨hsend, hjt, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hjl := hsend.2.1
  rw [← hjt] at hh
  have hsB : (a.slot : Time) = B.slot + 1 := by rw [hs]; push_cast; ring
  rw [hsB] at hlo hhi
  have hH := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hjl
  have hg : st.gst ≤ 4 * r.1.ΔAC * B.slot := h.slot ▸ h.run.start.gst
  have hev := h.events hjl (by push_cast; linarith) (fun c i hi hc hcs => ih i hi c hc hcs)
  -- finality is at or below the block, or the vote is above FULL at once
  rcases cast_root_compatible_with_origin h.run hjl hh hq hqa hev with hF | hF
  · exact cast_extends_below_root hv hjl hh hq hqa hF
  replace hF : RunExtends r ⟨q.frame.F.root, .pending⟩ ⟨B.root, .pending⟩ :=
    (below_full hF).resolve_left (by simp)
  -- the block is in the voter's store before the freeze
  have hup : RunExtends r ⟨B.root, .pending⟩ a.target := by
    have := h.run.start_le_vote h.service ha (by rw [h.slot, hs]; exact Nat.le_succ _)
    change RunExtends r ⟨st.root, .pending⟩ _ at this
    rwa [h.root] at this
  have hroots : Set.InjOn (fun X : Beacon (Fintype.card V) => X.root) (HonestBlocks r) :=
    honestBlocks_root_inj h.run.clean
  have hslot : st.slot < a.slot := by rw [h.slot, hs]; exact Nat.lt_succ_self _
  obtain ⟨-, i₀, -, c, -, -, hc, hcs, -⟩ := OriginFrom.supporter_before_later_cast h.run h.service
    (OriginFrom.start (r := r) (st := st)) ha hslot
  have hct := h.votes c i₀ hc (hcs.trans h.slot)
  have hg' : st.gst ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by rw [hs, Nat.add_sub_cancel]; exact hg
  obtain ⟨k, hkj, hkf, C, hC, hCr, -, hCq, -⟩ := emitted_line_early_cut h.run.clean h.service hc
    (hcs ▸ hslot) (x := ⟨B.root, .pending⟩) (hct ▸ ⟨B, h.block, .refl⟩) hq hqa hh hH hg' hF
  rw [hct] at hCr
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hcutk : HonestCut r (r.2.key a.signer) k := ⟨hkj.trans hjl.le,
    fun hf => hh (r.2.point.faultyAt_mono (laws.cutTime_mono k (j + 1) (by omega) hjl) hf)⟩
  have hCB : eraseBlock C = B := hroots (store_honest_erased hv hcutk hC).1 h.block hCr
  have hBq : B ∈ q.frame.tree := hCB ▸ hCq
  -- the state that the vote reads
  obtain ⟨A, hptc, ⟨⟨-, hblk, henv, hobs⟩, -, hAs, hAt, -, hRoot, -, hheads, hptc', -, -,
    ⟨self, e, he, hem⟩, -⟩, -, hvoted, hvlo, hvhi, hsrc, hlocks⟩ :=
    walkInput_of_head_cast_ptc_locks r hv hq hqa
  obtain ⟨S, hr, hbt, hfr, -, hhiS, -, -, -⟩ := Family.castStore_in_cut hq hqa
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hsq : sp.slot q.time = B.slot + 1 := hAs.symm.trans hs
  have hrooted : ∀ x : Node, (∃ X ∈ q.frame.tree, X.root = x.root) →
      Extends q.frame ⟨q.frame.F.root, .pending⟩ x := fun x hx => by
    rw [hfr] at hx ⊢
    exact AC.erase_anchored hbt x hx
  have hfreeze : Goldilocks.AC.freeze sp (sp.slot q.time) =
      4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC := by
    rw [hsq]; exact Family.freeze_succ _ _
  have hedge : Extends q.frame ⟨B.root, .pending⟩ ⟨B.root, .full⟩ :=
    .single ⟨B, hBq, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
  have hevp : ∀ x, EventFrom r st j x → CompatibleNodes r x ⟨B.root, .pending⟩ := fun x hx => by
    rcases hev x hx with h1 | h1
    · exact Or.inr (runExtends_trans h.edge h1)
    · rcases below_full h1 with rfl | h1
      · exact Or.inr h.edge
      · exact Or.inl h1
  have hviable : B ∈ q.frame.viableHeads := by
    have hcut : HonestCut r (r.2.key a.signer) (j + 1) := ⟨hjl, hh⟩
    rw [hfr] at hBq ⊢
    obtain ⟨B₀, ⟨hB₀, hFB₀⟩, hBe⟩ := hBq
    have hBr : B₀.root = B.root := by rw [← hBe]; rfl
    have hBs : B₀.slot = B.slot := by rw [← hBe]; rfl
    have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
    have hstB : RunExtends r st.node ⟨B₀.root, .pending⟩ := by
      change RunExtends r ⟨st.root, .pending⟩ _
      rw [h.root, hBr]
      exact ⟨B, h.block, .refl⟩
    refine ⟨B₀, mem_viableHeads_of_leaves hr (certRows_inEvent h.run.clean h.run.fail hcut hr hhiS)
      st.height (fun Y _ a' _ haH hah E hE hEr => ?_) hB₀ hFB₀
      (h.run.start.height_lt h.run.clean hcut hr hhiS hB₀ (x := ⟨B₀.root, .pending⟩) rfl hstB), hBe⟩
    obtain ⟨n, hn, hsign, hon⟩ := honestRow_iff.1 haH
    obtain ⟨t, o, hse, ho, hom⟩ := signAt_released hsign
    have hcmp := nodesComparable_iff.mp (released_row_comparable h.run.clean h.run.start hevp hse ho
      hom hah hn hon hEr)
    rw [← hBr] at hcmp
    rcases hcmp with h1 | h1
    · exact Or.inl (store_anc_of_run h.run.clean hcut hr hhiS hE hB₀ h1)
    replace h1 := store_anc_of_run h.run.clean hcut hr hhiS hB₀ hE h1
    by_cases hEB : E = B₀
    · exact Or.inl (hEB ▸ .refl)
    refine Or.inr ⟨h1, fun Y hY hEY => ?_⟩
    by_contra hne
    have h2 := (Goldilocks.Anc.slot_le hcoh h1).2 (Ne.symm hEB)
    have h3 := (Goldilocks.Anc.slot_le hcoh hEY).2 (Ne.symm hne)
    have h4 := castCut_slot_le hv hq hqa Y (hhiS hY)
    omega
  have hseen : AC.PayloadSeen sp A q.time B (payloadYes r B) (payloadVoters r B) := by
    obtain ⟨p, e', he', hdelta⟩ := (mem_talliesAt_iff hv).1 hq
    obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he' hdelta
    have hrs := head_cast_restarts hv hq hqa
    rw [hs, Nat.add_sub_cancel] at hrs
    have hj5 : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + 5 * r.1.ΔAC := by linarith
    have hfj : 4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC < evtTime r j := by linarith
    refine ⟨?_, ?_, payloadMajority_iff.1 h.majority, fun k hk => ?_, fun k hk e he =>
      yes_only hv hjl hj5 hk e (hptc' he), fun e he => voter_of_pool hv hjl hj5 e (hptc' he)⟩ <;>
      rw [hfreeze]
    · obtain ⟨u, hu, hmem⟩ := block_entry_of_early_cut hv hjl hkj hC
      rw [hfreeze] at hkf
      refine ⟨u, hu.trans_lt hkf, ?_⟩
      rcases hblk _ hmem with h1 | h1
      · exact hCB ▸ h1
      · exact hCB ▸ h1
    · obtain ⟨w, i, P, hsent, hwh, hti, hPB⟩ := envelopeBy_iff.1 h.envelope
      have hm : max (max (evtTime r i) st.gst) (4 * r.1.ΔAC * B.slot) ≤
          4 * r.1.ΔAC * B.slot + r.1.ΔAC := max_le (max_le hti (by linarith)) (by linarith)
      have hd := Family.deadline_le (y := r.2.key a.signer) (k := j) (S := 4 * r.1.ΔAC * B.slot)
        (τ := max (evtTime r i) st.gst) (δ := r.1.ΔAC) hrs
      obtain ⟨u, hu, hPu⟩ := envelope_held_before_of_service hv h.service hwh hsent hh
        ⟨p, e', ℓ, he', hcut⟩ (T := 4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC) (by linarith)
        ((by linarith : _ ≤ evtTime r j).trans hH) (by linarith)
      obtain ⟨n, hn, htn, hPn⟩ := envelope_receipt_cut r.2 hv _ hjl.le hPu
      obtain ⟨z, hz⟩ := envelope_stamped r.2 hv _ (hn.trans hjl.le) _ hPn
      have hzn := sample_time_le_cut r.2 hv _ (hn.trans hjl.le) hz
      have hun : u < 4 * r.1.ΔAC * B.slot + 3 * r.1.ΔAC := by linarith
      exact ⟨P, hPB, ⟨u, hun, henv _ hPu⟩, z, (hzn.trans htn.le).trans_lt hun,
        hobs _ (samples_mono r.2 _ hn hz)⟩
    · obtain ⟨u, hu, hm⟩ := yes_in_pool hv h.service hg hq hqa hh hs hH hk
      exact ⟨u, hu, hptc hm⟩
  have hcomp : ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      CompatibleNodes r ⟨B.root, .full⟩ l.target := by
    intro l hl hlive
    have hsubH := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjl) hh
    have hRF : (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.F ∈ HonestBlocks r :=
      hsubH (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r _ (j + 1))).1).1
    rcases hlocks l hl with ⟨l₀, hl₀, -, -, hx, hll⟩ | ⟨q', hq', -, -, ⟨x, hx, hlx⟩, -, hsup⟩
    · have hexp := Family.lockExpiry_atCut r _ j l₀ hl₀
      change l₀.expiry ≤ l₀.slot + ep.k at hexp
      rw [hsq] at hlive
      obtain ⟨c, hc, hlc⟩ := lock_from hv h.run.start ⟨hjl.le, fun hf =>
        hh (r.2.point.faultyAt_mono (laws.cutTime_mono j (j + 1) (Nat.le_succ j) hjl) hf)⟩ hl₀
        (by rw [h.slot]; omega)
      exact (hev c hc).below h.run.clean ((runExtends_of_local hsubH hRF hll).trans hlc)
    refine CompatibleNodes.below h.run.clean ?_ (runExtends_of_local hsubH hRF hlx)
    have hqt : q'.time = evtTime r j := (tally_frame_retained r.2 hv _ j hjl q' hq').1
    rcases Compat.confirms_iff.mp hx with ⟨hk, -⟩ | ⟨hk, -⟩
    · exfalso
      obtain ⟨-, -, -, -, A', hreg, -⟩ := Family.regular_event hv _ hq' hk
      have h1 : q'.time = 4 * r.1.ΔAC * (q'.slot + 1 : Nat) + 2 * r.1.ΔAC :=
        (AC.regTally_iff.1 hreg).1
      rw [hqt] at h1
      rcases Nat.lt_or_ge q'.slot (B.slot + 1) with h2 | h2
      · have h3 := slotStart_le (E := r.1) (Nat.succ_le_of_lt h2)
        rcases (Nat.succ_le_of_lt h2).eq_or_lt with h4 | h4
        · rw [show q'.slot + 1 = B.slot + 1 from h4] at h1
          push_cast at h1
          linarith
        · have h5 := slotStart_le (E := r.1) (Nat.le_of_lt_succ h4)
          change 4 * r.1.ΔAC * (q'.slot + 1 : Nat) ≤ 4 * r.1.ΔAC * B.slot at h5
          linarith
      · have h3 := slotStart_le (E := r.1) (Nat.succ_le_succ h2)
        change 4 * r.1.ΔAC * (B.slot + 1 + 1 : Nat) ≤ 4 * r.1.ΔAC * (q'.slot + 1 : Nat) at h3
        push_cast at h1 h3
        linarith
    · have hqs := (AC.optTally_iff.mp (Family.optimistic_event hv _ hq' hk)).1
      rw [hqt, hjt, hsq] at hqs
      obtain ⟨b, n, hn, hb, hbs, hxb⟩ := optimistic_supporter_before_cast hv
        (sleepy_optimistic_committee_budget h.run)
        (by rw [hqs, h.slot]; exact Nat.le_succ _) hq' hk hh hx ha le_rfl fun _ hmem => by
          obtain ⟨-, u, hu⟩ := hsup a (Finset.mem_union_right _ hmem)
          rw [← hAs] at hvoted hvhi
          refine own_head_absent_before_cast hv hjl hh hvlo (lt_of_le_of_ne hvhi hvoted) ?_
          exact (hsrc _ hu).imp (fun h1 => ⟨u, h1⟩) (·.imp_left fun h1 => hjt ▸ h1)
      exact run_extends_total h.run.clean (ih n hn b hb (hbs.trans hqs)) hxb
  have hanchor : ∀ W b, Extends q.frame (AC.anchor sp (AC.unlock sp A q.frame q.time W b) q.frame
      q.time) ⟨B.root, .pending⟩ ∨ Extends q.frame ⟨B.root, .full⟩ (AC.anchor sp
        (AC.unlock sp A q.frame q.time W b) q.frame q.time) := by
    intro W b
    rcases anchor_unlock_comparable (b := ⟨B.root, .full⟩) hRoot (hrooted _ ⟨B, hBq, rfl⟩)
      (fun l hl hlive hlt => (hcomp l hl hlive).imp
        (castFrame_extends_of_run h.run.clean hjl hh hq hqa ⟨B, hBq, rfl⟩ hlt)
        (castFrame_extends_of_run h.run.clean hjl hh hq hqa hlt ⟨B, hBq, rfl⟩)) W b with h1 | h1
    · exact Or.inr h1
    rcases h1.cases_tail with h2 | ⟨z, hz, X, hX, hXz, h2 | h2⟩
    · exact Or.inr (h2 ▸ .refl)
    · obtain ⟨zr, zs⟩ := z
      obtain ⟨h2, h3, -⟩ := h2
      cases h2
      have h4 : X.root = zr := hXz
      have h5 : B.root = X.root := h3
      exact Or.inl (by rwa [h5, h4])
    · cases h2.1
  have hroot := tryHead_target_root A q.frame q.time self (hfr ▸ AC.erase_F_mem hr) e he a hem
  refine runExtends_of_tally hv hjl hh hq (AC.tryHead_full (hfr ▸ AC.erase_finite hr) hRoot
    (hfr ▸ AC.erase_F_mem hr) hrooted hBq hsq ?_ hviable hseen hanchor he hem
    (castFrame_extends_of_run h.run.clean hjl hh hq hqa ⟨B, hBq, rfl⟩ hroot hup))
  rw [hfr] at hBq ⊢
  obtain ⟨B₀, ⟨hB₀, hFB₀⟩, rfl⟩ := hBq
  exact anc_erase (Φ := S.toFrame) (Goldilocks.Anc.restrict .refl hFB₀)

end Consensus.EpbsGoldilocks

end
