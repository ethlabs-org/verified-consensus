module
public import ConsensusLeanLayers.Slots.EpbsFinality
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Check.TodayFinalityProof
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsMoves
import ConsensusLeanLayers.Slots.EpbsProposing
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsHealthySlots
import ConsensusLeanLayers.Slots.EpbsSound
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StockStatements
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnBlock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ReceiptFG
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj

public section

/-! # An honest leader puts all votes for finality on its chain

In a healthy run a vote reaches every honest node within `fgDelay` delays. The leader has it when it
proposes, and puts all votes in its block that speak about the height of the parent and are not on
the chain yet (`put_in`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

omit [Nonempty V] [Ordered r] in
open Goldilocks in
/-- **A proposer puts each vote that it has in its block**, if the vote speaks about the height of the parent and is not on the chain of the parent. -/
private theorem put_in {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B) (hpos : 0 < B.slot) : let y := r.2.key B.proposer
    ∃ pp e P, (eventLog r y i)[pp]? = some e ∧ P ∈ (fgBeforeCall r y i pp).tree ∧ B.parent = some P.root ∧
      ∀ a ∈ (fgBeforeCall r y i pp).atts, ((fgBeforeCall r y i pp).σ P.root).validAtt a → a ∈ B.fgPayload ∨ (fgBeforeCall r y i pp).OnChain P a := by
  classical
  obtain ⟨pp, e, -, -, -, P, he, -, -, -, hP, -, hpar, hpay⟩ := proposal_parent_logged hB hpos
  refine ⟨pp, e, P, he, hP, hpar, fun a ha hval => or_iff_not_imp_right.2 fun hon => ?_⟩
  have hnot : ¬ (fgBeforeCall r (r.2.key B.proposer) i pp).OnChain (eraseBlock P) a := by
    by_cases h : eraseBlock P = P
    · rwa [h]
    · exact not_onChain_erase_of_ne hP h
  rw [hpay]
  exact List.mem_filter.2 ⟨ha, decide_eq_true ⟨hval, hnot⟩⟩

omit [Nonempty V] [Ordered r] in
open Goldilocks Family in
/-- **An honest vote for finality reaches everybody** who is awake within `fgDelay` delays, until time `till`. -/
private theorem vote_arrives (hc : Faithful r) {gst till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till) {x y : V} {i j : Nat} {a : FG.Att (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SignAt r x i a) (hy : r.2.point.HonestAt y (evtTime r j)) (hz : evtTime r j ≤ till) (hd : deadline r y j (max (evtTime r i) gst) ((ep.fgDelay : Time) * r.1.ΔAC) ≤ evtTime r j) :
    ∃ k < j, ProcessAttAt r y k a := by
  have hv := hc.exec
  obtain ⟨O, hsend, hO, hm, hau, hb, hwf⟩ := signAt_fgObject hs
  have hτ := evtTime_nonneg hv i
  generalize hτdef : evtTime r i = τ at hx hsend hτ hd
  have hdj : max τ gst + (ep.fgDelay : Time) * r.1.ΔAC - 1 < evtTime r j := by
    have : max τ gst + (ep.fgDelay : Time) * r.1.ΔAC ≤ deadline r y j (max τ gst) ((ep.fgDelay : Time) * r.1.ΔAC) := by
      unfold deadline
      cases lastRestart r y j with
      | none => exact le_refl _
      | some w =>
        simp only [Option.elim]
        linarith [le_max_left (max τ gst) w]
    linarith
  have hdz := hdj.le.trans hz
  have hhon : r.2.point.HonestAt y (max τ gst + (ep.fgDelay : Time) * r.1.ΔAC - 1) := honestAt_of_le hdj.le hy
  have arrives := h.slow x O τ ⟨i, hsend, hO⟩ hx ((Wire.isFGAtt_iff O).mpr (Or.inr ⟨a, hm, hau⟩)) y (max τ gst) (le_max_left _ _)
  beta_reduce at arrives
  rw [max_eq_left (le_max_right τ gst)] at arrives
  obtain ⟨t', ht', hsr, -⟩ := arrives hdz (hdz.trans h.within) hhon fun u hu hu' => h.awake y u
    (max_le ((le_max_right τ gst).trans hu) (hτ.trans ((le_max_left τ gst).trans hu))) (hu'.trans hdz) (honestAt_of_le hu' hhon)
  obtain ⟨k, hkl, htk, hseen⟩ : ∃ k, k < r.2.events.length ∧ evtTime r k ≤ t' ∧ O ∈ (Reads.atCut r y (k + 1)).seen := by
    rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k, hek⟩
    · obtain ⟨htk, hkl⟩ := sendsAt_time hsk
      exact ⟨k, hkl, htk.le, mem_seen_of_release_fg r hsk hOk hm⟩
    · refine ⟨k, (List.getElem?_eq_some_iff.mp hek).1, (evtTime_of_getElem hek).le, ?_⟩
      exact mem_seen_of_deliver hv hek (by rw [Model.Obj.parts_eq]; exact List.mem_cons_self) (.fg hm) (CallLog.not_futureSlot_of_fg hm)
  obtain ⟨k', hk', hcall⟩ := attCallAt_of_seen r y hseen hm hau hb hwf
  have hk't := ((evtTime_mono hv (Nat.lt_succ_iff.mp hk') hkl).trans htk).trans ht'
  exact ⟨k', lt_of_evtTime_lt hv ((Nat.lt_succ_iff.mp hk').trans_lt hkl) (lt_of_le_of_lt hk't hdj), .inl hcall⟩

omit [Nonempty V] [Ordered r] in
/-- Nobody restarts after GST, until time `till`. -/
private theorem restart_early (hc : Faithful r) {gst till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till) {y : V} {t : Time} (he : Event.restart y t ∈ r.2.events) (hz : t ≤ till) : t ≤ max gst 0 := by
  have hv : r.2.ExecutionValid := hc.exec
  by_contra! hgt
  have hy' : r.2.point.HonestAt y (t - 1) := fun hf => hv.honest_only _ he (r.2.faultyAt_mono (Int.sub_le_self _ (by decide)) hf)
  have ha := h.awake y (t - 1) (Int.le_sub_one_of_lt hgt) ((Int.sub_le_self _ (by decide)).trans hz) hy'
  exact Bool.noConfusion (ha.symm.trans (hv.restart_at_wake y t he).2.2)

/-- **A leader's block has all votes** for the height of its parent that were signed `fgDelay` delays before. -/
theorem carried (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) {gst till : Time} (h : Service (epbsAdvert ep) r.2 (lookAhead r) gst till) {s₀ s : Nat} (hg : max gst 0 ≤ time r (4 * s₀)) (hz : time r (4 * (s + 1)) ≤ till) {p : V} {Q : Chain.Proposal V (Spot r)}
    (hQ : (p, Q) ∈ (run r c W η).leaders (s + 1)) {u : V} {t : Nat} (hu : u ∈ honestBy r (4 * (s + 1))) (ht : max t (4 * s₀) + ep.fgDelay ≤ 4 * (s + 1)) {x : Today.FinalityVote (Spot r)} (hx : x ∈ (votes r).sends u t)
    (hh : x.height = (record r).height Q.parent) (he : (record r).Enters Q.parent x.block) : (u, x) ∈ (votes r).votes Q.block := by
  have hv := hc.exec
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, o, it, hev, -, -, hB, hsl, hacc, hprop, rfl⟩ := leader_block hc c W η hQ
  generalize hBe : it.beacon ep.genesisRoot (r.2.hash it) (r.2.ownKey p) = B at *
  have hpos : 0 < B.slot := by omega
  have hp : r.2.key B.proposer = p := by rw [← hBe]; exact r.2.key.apply_symm_apply p
  obtain ⟨pp, e, P, he', hP, hpar, hrows⟩ := put_in hprop hpos
  rw [hp] at he' hP hrows
  rw [proposal_eq hc hB, hpar] at hh he ⊢
  obtain ⟨k, a, hk, hs, rfl⟩ := hx
  have hil := (List.getElem?_eq_some_iff.1 hev).1
  have hit : evtTime r i = time r (4 * (s + 1)) := (evtTime_of_getElem hev).trans (by
    change 4 * r.1.ΔAC * ((s + 1 : Nat) : Time) = ((4 * (s + 1) : Nat) : Time) * r.1.ΔAC
    push_cast
    ring)
  have hkt : evtTime r k = time r t := evtTime_of_getElem hk
  obtain ⟨-, -, -, -, -, hhon⟩ := call_event hv he'
  -- the vote has reached the leader
  have hon : r.2.point.HonestAt u (evtTime r k) := fun hf =>
    hu (r.2.point.faultyAt_mono (hkt.trans_le (time_mono ((le_max_left _ _).trans ((Nat.le_add_right _ _).trans ht)))) hf)
  have hd : deadline r p i (max (evtTime r k) gst) ((ep.fgDelay : Time) * r.1.ΔAC) ≤ evtTime r i := by
    refine (Family.deadline_le (S := max gst 0) fun j hj hR => ?_).trans ?_
    · obtain ⟨w, hw⟩ := Family.restart_event hv hR
      rw [evtTime_of_getElem hw]
      exact restart_early hc h (List.mem_of_getElem? hw) ((evtTime_of_getElem hw).ge.trans ((evtTime_mono hv hj hil).trans (hit.trans_le hz)))
    · have h1 : max (max (evtTime r k) gst) (max gst 0) ≤ time r (max t (4 * s₀)) :=
        max_le (max_le (hkt.trans_le (time_mono (le_max_left _ _))) (((le_max_left _ _).trans hg).trans (time_mono (le_max_right _ _)))) (hg.trans (time_mono (le_max_right _ _)))
      have h2 : time r (max t (4 * s₀) + ep.fgDelay) ≤ time r (4 * (s + 1)) := time_mono ht
      rw [time_add] at h2
      rw [hit]
      linarith
  obtain ⟨q, hqi, hproc⟩ := vote_arrives hc h hon hs hhon (hit.trans_le hz) hd
  -- so it is in the block, or on the chain of the parent
  have S := isStore_before hc hil hhon pp
  rw [before_fg] at S
  have hσ := S.chain_eq (sound hc) hP
  have hone : a.T = (Reading.chain (⟨P.root⟩ : Name r)).Th := by
    obtain ⟨q, he⟩ : ∃ q, (record r).Enters (⟨⟨P.root⟩, q⟩ : Spot r) (named r a.T) := ⟨_, he⟩
    have h1 := ((stepped hc ho).entry readsStates (⟨⟨P.root⟩, q⟩ : Spot r)).1
    have h2 := Today.first_one he.first h1.first (he.2.1.trans h1.2.1.symm) (TodayEpbs.tree (Reading.tree (sound hc)) _ _ _ he.1 h1.1)
    exact congrArg (fun X : Spot r => X.block.root) h2
  have hval : r.2.key a.val = u := by
    have h1 : SignAt r (r.2.key (r.2.ownKey u)) k a := by rw [show r.2.key (r.2.ownKey u) = u from r.2.key.apply_symm_apply u]; exact hs
    rw [signAt_val h1]
    exact r.2.key.apply_symm_apply u
  suffices ha : a ∈ Reading.onChain (⟨B.root⟩ : Name r) from ⟨a, ha, by rw [hval]⟩
  rcases hrows a (mem_atts_of_processed hqi hproc) (.inl ⟨by rw [← hσ]; exact hh, by rw [← hσ]; exact hone⟩) with ha | ⟨Y, hY, hYP, ha⟩
  · exact ⟨⟨B.root⟩, B, .inl rfl, ⟨hB, rfl⟩, ha⟩
  · refine ⟨⟨Y.root⟩, Y, ?_, ⟨S.sub hY, rfl⟩, ha⟩
    exact ((S.le_iff (sound hc) hY hP).2 hYP).trans ((Reading.covBy_iff (sound hc) hB).2 hpar).le

end Consensus.Layers.Slots.EpbsRun
end
