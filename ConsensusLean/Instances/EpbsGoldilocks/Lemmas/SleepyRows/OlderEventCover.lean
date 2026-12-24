module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read

/-! # Earlier confirmations in the Sleepy proposer's view -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {s₀ : Start}

/-- The votes that `C`'s proposer reads. -/
private noncomputable abbrev proposerView (r : (epbsSystem ep V).Run) (i : Nat)
    (C : Beacon (Fintype.card V)) : Declaration (Fintype.card V) Node :=
  AC.views (Family.params (proposerRead r i C)) (eraseState (proposerRead r i C).node.ac)
    (proposerFrame r i C) (4 * r.1.ΔAC * C.slot) true

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer of slot `s + 1` reads its unfrozen slot-`s` view**, whose ballots are pooled
after the proposal, and whose participants are seated. -/
private theorem proposerView_spec (hv : (epbsSystem ep V).Valid r) {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1) :
    proposerView r i C =
        (eraseState (proposerRead r i C).node.ac).headView (proposerFrame r i C) s ⊤ ∧
      (∀ a ∈ (proposerView r i C).held, a.slot = s ∧
        ∃ u, (a, u) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.heads) ∧
      (proposerView r i C).participants ⊆ r.2.sel (.c1 s) := by
  have hW : proposerView r i C =
      (eraseState (proposerRead r i C).node.ac).headView (proposerFrame r i C) s ⊤ :=
    proposer_view_eq _ _ (by rw [hs]; exact Family.slot_slotStart _ s)
  have held : ∀ a ∈ (proposerView r i C).held, a.slot = s ∧
      ∃ u, (a, u) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.heads := by
    intro a ha
    rw [hW] at ha
    obtain ⟨u, hu, hs⟩ := held_top_iff.mp ha
    exact ⟨hs, u, proposalRead_heads_after hv hC _ hu⟩
  refine ⟨hW, held, fun k hk => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨has, u, hu⟩ := held a ha
  exact has ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv _ (i + 1))).2 (a, u) hu

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- For a node that every honest HEAD of the proposer's voting slot extends, the honest seats supply
a strict cover (`honest_participants_majority`). The view may hold unresolved ballots: here it is
their authenticated targets in the run, rather than their resolution at the proposal, that
matters. -/
private theorem votes_proposal_cover {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1) {x : Node}
    (hvotes : ∀ a k, EmittedAt r a k → a.slot = s → RunExtends r x a.target)
    (hframe : ∃ B ∈ (proposerFrame r i C).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) :
    ProposerViewCover r i C x := by
  have hv := hC.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have R := hC.reader hs
  have hit : evtTime r i = 4 * r.1.ΔAC * C.slot := proposed_time hC.proposed
  have hT : 4 * r.1.ΔAC * C.slot = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by rw [hs]; push_cast; ring
  have hTH := hC.ready.2.1
  obtain ⟨hW, held, hseats⟩ := proposerView_spec hv hC.proposed hs
  have hTd : evtTime r i ≤ min (updateTime r s) r.2.horizon :=
    le_min (by unfold updateTime; linarith) hTH
  have hcount := honest_participants_majority hC.run (r.2.key C.proposer)
    (by have := hC.after; omega) (by linarith) hseats fun a j hE ham hh => by
      obtain ⟨u, -, hu⟩ := R.head_in_time hE ham (honestAt_of_le
        ((cutTime_le hv (Nat.le_succ i) R.lt_length).trans hTd) hh)
      exact Finset.mem_image.mpr ⟨a, hW ▸ held_top_iff.mpr
        ⟨u, proposalRead_heads (r := r) _ i (hit ▸ hC.ready.1) _ hu, ham⟩, rfl⟩
  refine ⟨hframe, _, fun k hk => ?_, (Finset.card_le_card fun k hk => ?_).trans_lt hcount⟩
  · obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hk
    refine ⟨hp, .inr (.inr ⟨honestAt_of_le (hit.ge.trans hTd) hh, fun a ha hak => ?_⟩)⟩
    obtain ⟨has, u, hu⟩ := held a ha
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt R.lt_length) hu
      (hak ▸ honestAt_of_le hTd hh)
    exact hvotes a j hj has
  · -- an honest participant does not equivocate
    obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_sdiff.mpr ⟨hp, hn⟩
    refine Finset.mem_sdiff.mpr ⟨hp, fun hS => he.not_ge (Finset.card_le_one.mpr
      fun a ha b hb => ?_)⟩
    obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
    obtain ⟨has, u, hu⟩ := held a ha
    obtain ⟨hbs, v, hvb⟩ := held b hb
    exact pool_ballot_unique hv (Nat.succ_le_of_lt R.lt_length) hu hvb (hak.trans hbk.symm)
      (has.trans hbs.symm) (hak ▸ honestAt_of_le hTd (Finset.mem_filter.mp hS).2)

/-- **A block above the proposer's finalized block that an honest validator holds by two delays into
the slot before the proposal is in the proposer's store.** -/
private theorem proposal_store_of_early {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1)
    {w : V} {j : Nat} (hw : r.2.point.HonestAt w (evtTime r j))
    (hj : j < r.2.events.length) (htime : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w (j + 1)).node.fg.tree)
    (hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    B ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree := by
  have hv := hC.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have R := hC.reader hs
  rcases Family.tree_first w hB with h0 | ⟨k, hk, hn, hm⟩
  · exact held_atCut_mono _ (Nat.zero_le i) h0
  have hkj := evtTime_mono hv (show k ≤ j by omega) hj
  obtain ⟨q, e, he, -, -, hf⟩ := proposal_call_logged hC.proposed (by omega)
  rw [hs, proposalRead_fg_eq_atCut] at hf
  rw [← hf] at hAnc ⊢
  refine relayed_mem hv hC.service (honestAt_of_le hkj hw) (Family.new_block hv w hn hm).1 R.honest
    (List.getElem?_eq_some_iff.mp he).1 ((Family.deadline_le R.restarts).trans ?_) hAnc
  have := max_le (max_le (hkj.trans htime) (R.gst_le.trans (by linarith)))
    (show 4 * r.1.ΔAC * s ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
  rw [proposed_time hC.proposed, hs]
  push_cast
  linarith

/-- **A block that an honest validator holds by two delays into the slot before the proposal is in
the proposer's frame**, if it names a node `x` that is compatible with every node confirmed from the
start on and is not at or below the proposer's finalized block. -/
private theorem early_block_in_frame {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1)
    {y : V} {j : Nat} (hy : HonestCut r y (j + 1))
    (htime : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {D : Beacon (Fintype.card V)} (hD : D ∈ (Reads.atCut r y (j + 1)).node.fg.tree) {x : Node}
    (hDr : D.root = x.root) (hDs : D.slot ≤ s) (hstatus : x.status ≠ .pending → D.slot < s)
    (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x)
    (hxF : ¬ RunExtends r x
      ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) :
    (∃ B ∈ (proposerFrame r i C).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
    RunExtends r ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩ x := by
  have hclean := hC.run.clean
  have hic := (hC.reader hs).cut
  obtain ⟨c, hc, hFc⟩ := hC.run.finalized_atCut hic
  have hFx := (CompatibleNodes.below hclean (hP c hc).symm hFc).resolve_left hxF
  have hFm := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)).1).1
  have hDi := proposal_store_of_early hC hs hy.2 hy.1 htime hD (honest_anc_of_runExtends hclean.1
    hclean.2 hFx (honestBlocks_of_cut hclean.1 hic hFm) rfl (honestBlocks_of_cut hclean.1 hy hD)
    hDr)
  refine ⟨⟨eraseBlock D, ?_, (eraseBlock_root D).trans hDr, ?_, fun hn => ?_⟩, hFx⟩
  · rw [proposerFrame_eq hs]
    exact ⟨D, target_frame hclean hic hDi hDr hFx, rfl⟩
  · change D.slot < C.slot; omega
  · change D.slot + 1 < C.slot
    have := hstatus hn
    omega

/-- **The block of the start is in the proposer's frame and covered in its slot-`s` view**, unless
the proposer finalized it: every honest HEAD of the slot extends it. -/
theorem start_cover_of_sleepy {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1)
    (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c s₀.node)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hc : EmittedAt r c jc) (hcs : c.slot = s)
    (hxF : ¬ RunExtends r s₀.node
      ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) :
    ProposerViewCover r i C s₀.node := by
  have hrun := hC.run
  have hv := hrun.clean.1
  have hσ : s₀.slot ≤ s := by have := hC.after; omega
  -- the caster of `c` holds the block, below the target of `c`
  obtain ⟨T, hT, hTr, hTs⟩ := emitted_target_slot_le hv hc
  obtain ⟨Q, hQ, hQc, hhon⟩ := emittedAt_iff.mp hc
  obtain ⟨-, hjt, -, htime⟩ := head_cast_sends hv hQ hQc
  have hcut : HonestCut r (r.2.key c.signer) (jc + 1) :=
    ⟨emittedAt_lt_length hv hc, honestAt_of_le hjt.le hhon⟩
  have hroot := (Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key c.signer) (jc + 1))).1).2.1.1
  have hext := extends_store_of_run_valid hv hrun.clean.2 hcut
    (hrun.start_le_vote hC.service hc (hσ.trans hcs.ge)) ⟨T, hT, hTr⟩
  obtain ⟨D, hD, hDr⟩ := root_of_extends_left ⟨T, hT, hTr⟩ hext
  obtain ⟨T', hT', hT'r, hle⟩ := slot_le_of_extends hroot hext hD hDr
  obtain rfl : T' = T := hroot hT' hT (hT'r.trans hTr.symm)
  rw [hcs] at htime
  exact votes_proposal_cover hC hs
    (fun a k ha has => hrun.start_le_vote hC.service ha (hσ.trans has.ge))
    (early_block_in_frame hC hs hcut (htime.trans (by linarith [r.1.ΔAC_pos])) hD hDr
      (hle.trans (hcs ▸ hTs)) (fun h => absurd rfl h) hP hxF).1

open Family in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- **An earlier confirmation is in the proposer's frame and covered in its slot-`s` view**: by the
honest seats for a label below `s`, by the optimistic supporters for label `s`. A confirmation at or
below the proposer's finalized block (`hxF` fails) is below the proposal directly. -/
theorem olderEvent_cover_of_sleepy {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : SleepyProposal r s₀ i C) (hs : C.slot = s + 1)
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hσ' : s₀.slot ≤ t) (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hP : ∀ c, EventFrom r s₀ i c → CompatibleNodes r c x)
    (hxF : ¬ RunExtends r x
      ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) :
    ProposerViewCover r i C x := by
  have hrun := hC.run
  have hsvc := hC.service
  have hv := hrun.clean.1
  have hΔ := r.1.ΔAC_pos
  have hσ := hσ'.trans ht
  have hjl := hx.event_lt_length
  have hinj := honestBlocks_root_inj hrun.clean
  have hjc : HonestCut r y (j + 1) := ⟨hjl, hy⟩
  obtain ⟨hframe, hF⟩ : _ ∧ _ := by
    have htime : evtTime r j ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
      have hmono {k l : Nat} (h : k ≤ l) : (4 * r.1.ΔAC * k : Time) ≤ 4 * r.1.ΔAC * l :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
      rw [hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hj
      rcases (slottedConfirmation_time hv hx).2 with ho | hr
      · linarith [hmono ht]
      · have hts : t + 1 ≤ s := by
          by_contra! h
          have he : t = s := by omega
          rw [he, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hr
          linarith
        linarith [hmono hts]
    have candidate : ∃ q ∈ Reads.talliesAt r y j, Confirmation.Candidate q.frame t x := by
      obtain ⟨e, he, ℓ, hℓ, h | h⟩ := slottedConfirmation_iff.mp hx
      · obtain ⟨q, hq, -, hqs, hsel⟩ := h
        exact ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, tallyDelta_eq e ▸ hq⟩,
          hqs ▸ (Confirmation.deepest_spec hsel).1.1⟩
      · obtain ⟨hts, U, hu, hsel⟩ := h
        obtain ⟨q, hq, -, -, -, -, hs', -, hc, -⟩ := optimistic_quorum_at_call hv he hℓ hu hsel
        exact ⟨q, hq, (hs'.trans hts.symm) ▸ hc⟩
    obtain ⟨q, hq, B, hB, -, hBr, hstatus⟩ := candidate
    obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv y j hjl q hq).2 hB
    have hDr : D.root = x.root := hBr
    have hDs := hx.block_slot_le hrun hsvc hσ' hy (honestBlocks_of_cut hv hjc hD) hBr
    refine early_block_in_frame hC hs hjc htime hD hDr (hDs.trans ht)
      (fun hn => ?_) hP hxF
    exact (hstatus.resolve_left hn).trans_le ht
  rcases Nat.lt_or_eq_of_le ht with hts | rfl
  · exact votes_proposal_cover hC hs
      (fun a k ha has => hrun.confirmed_le_vote hsvc hy hσ' hx ha (has ▸ hts)) hframe
  have R := hC.reader hs
  let w := r.2.key C.proposer
  let L := proposerRead r i C
  let Φ := proposerFrame r i C
  let A := eraseState L.node.ac
  let W := proposerView r i C
  have hit : evtTime r i = 4 * r.1.ΔAC * t + 4 * r.1.ΔAC := by
    rw [proposed_time hC.proposed, hs]; push_cast; ring
  have hTH := hC.ready.2.1
  have hic : HonestCut r w i := R.cut
  obtain ⟨hW, hpool, hseats⟩ : W = A.headView Φ t ⊤ ∧ _ ∧ W.participants ⊆ _ :=
    proposerView_spec hv hC.proposed hs
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r w i).node) := proposerFrame_eq hs
  have hT0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  have hEarly : evtTime r j < 4 * r.1.ΔAC * t + 2 * r.1.ΔAC := by
    rcases (slottedConfirmation_time hv hx).2 with h | h
    · exact h
    · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
      rw [← proposed_time hC.proposed, hit] at hj
      linarith
  obtain ⟨-, Q, hQ, hk, hQs, hconf⟩ := hx.optimistic hv (by linarith)
  obtain ⟨hcount, hsupp⟩ := optimistic_quorum hk hconf
  let S := (optimisticSupporters Q x).image Ballot.signer
  let D := min (4 * r.1.ΔAC * t + 6 * r.1.ΔAC) r.2.horizon
  let Bad := W.participants.filter fun k => 1 < (W.held.filter fun a => a.signer = k).card
  have hTD : evtTime r i ≤ D := le_min (by linarith) hTH
  have hbad : Bad ⊆ (r.2.sel (.c1 t)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) D := by
    intro k hk
    obtain ⟨hp, htwo⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hseats hp, fun hh => ?_⟩
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
    obtain ⟨has, u, hu⟩ := hpool a ha
    obtain ⟨hbs, v, hvb⟩ := hpool b hb
    exact hne (pool_ballot_unique hv (Nat.succ_le_of_lt R.lt_length) hu hvb (hak.trans hbk.symm)
      (has.trans hbs.symm) (hak ▸ honestAt_of_le hTD hh))
  have hsize := headSeats_card hv t
  have hbudget := sleepy_committee_faults hrun w hσ (by linarith)
  have hequiv := (Nat.mul_le_mul_left 2 (Finset.card_le_card hbad)).trans_lt hbudget
  have hpart := (Finset.card_le_card hseats).trans_eq hsize
  have cover : ∀ k ∈ S, k ∈ W.participants ∧
      (1 < (W.held.filter fun a => a.signer = k).card ∨
        ∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target) := by
    intro k hk'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨ha, hxa⟩ := hsupp a ha
    have hrunxa : RunExtends r x a.target := runExtends_of_tally hv hjl hy hQ hxa
    have hFa := runExtends_trans hF hrunxa
    have inView {b : HeadVote (Fintype.card V)} {u : Time}
        (hb : (b, u) ∈ (Reads.atCut r w i).node.ac.heads) (hbs : b.slot = t) : b ∈ W.held := by
      rw [hW]
      exact held_top_iff.mpr ⟨u, proposalRead_heads (r := r) w i hT0 _ hb, hbs⟩
    obtain ⟨has, ⟨b, c, hbc, hba, hca, hbs, hcs, ⟨u, -, hb⟩, v, -, hc⟩ | ⟨⟨u, -, hu⟩, X, hX, -, hXr,
      hXs, ⟨v, -, hV⟩, hFull⟩⟩ := R.supporter_in_time (by linarith) hjl hy hQ hk hQs ha
        fun T hT hTr => honest_anc_of_runExtends hv hrun.clean.2 hFa (honestBlocks_of_cut hv hic
          (blockCorrespondence_iff.mp (blockCorrespondence_atCut r w i)).2.2.2) rfl hT hTr
    · have hb' := inView hb hbs
      exact ⟨Finset.mem_image.mpr ⟨b, hb', hba⟩, Or.inl (Finset.one_lt_card.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb', hba⟩, c, Finset.mem_filter.mpr ⟨inView hc hcs, hca⟩, hbc⟩)⟩
    have hheld := inView hu has
    have hXΦ : eraseBlock X ∈ Φ.tree := by
      rw [hΦ]
      exact ⟨X, target_frame hrun.clean hic hX hXr hFa, rfl⟩
    have hrec := proposalRead_receipts hv w i hT0
    have hV' : (eraseBlock X, v) ∈ A.blocks :=
      List.mem_map.mpr ⟨(eraseBlock X, v), hrec.1 _ hV, Prod.ext (eraseBlock_idem X) rfl⟩
    have top (z : Time) : Goldilocks.AC.ETime.of z < ⊤ :=
      WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    have hsup : a ∈ W.support := by
      rw [hW] at hheld ⊢
      refine Finset.mem_filter.mpr ⟨hheld, AC.headStamp_lt_iff.mpr ⟨⟨_, hXΦ, hXr, hXs⟩,
        ⟨_, v, hV', hXr, top v⟩, fun hf => ?_⟩⟩
      obtain ⟨E, hE, z, -, hEz⟩ := hFull hf
      exact ⟨E, z, hrec.2 _ hEz, top z, _, v, hV', hXr, hE⟩
    refine ⟨Finset.mem_image.mpr ⟨a, hheld, rfl⟩, Or.inr ⟨a, hheld, rfl, hsup, ?_⟩⟩
    obtain ⟨B, hB, hBr', -⟩ := hframe
    change B ∈ Φ.tree at hB
    rw [hΦ] at hB hXΦ ⊢
    exact extends_frame_of_run hrun.clean hic ⟨B, hB, hBr'⟩ ⟨_, hXΦ, hXr⟩ hrunxa
  have hsub : S ⊆ W.participants := fun k hk => (cover k hk).1
  refine ⟨hframe, S, fun k hk => ⟨(cover k hk).1, (cover k hk).2.imp id Or.inl⟩, ?_⟩
  have hrest : (W.participants.filter fun k => k ∉ S ∨
      1 < (W.held.filter fun a => a.signer = k).card) ⊆ (W.participants \ S) ∪ Bad := by
    intro k hk
    obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hk
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
  have hle := (Finset.card_le_card hrest).trans (Finset.card_union_le ..)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hcount
  change (W.participants.filter fun k => k ∉ S ∨
    1 < (W.held.filter fun a => a.signer = k).card).card < S.card
  omega

end Consensus.EpbsGoldilocks

end
