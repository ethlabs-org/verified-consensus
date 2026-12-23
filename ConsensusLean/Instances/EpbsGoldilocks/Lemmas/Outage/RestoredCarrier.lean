module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The predecessor's FULL sources reach the consuming event's starting cut in time to sample,
with a strict stamp even when the consuming HEAD is a timeout. -/
theorem restored_full_ready_at_cut (clean : CleanRun r) {b₁ : Time} (post : PostStopService r b₁)
    {y : V}
    {i p j : Nat} {u v : HeadVote (Fintype.card V)} (cast : HonestHeadAt r y i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * u.slot) (evtTime r i))
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (path : RunExtends r ⟨B.root, .full⟩ u.target) :
    ReadyPayload B (Reads.atCut r y i).node.ac.holds (fun P => ∃ τ < evtTime r i,
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ (Reads.atCut r y i).node.ac.observations) id := by
  have hv := clean.1
  obtain ⟨hi, hy, e, he, -⟩ := honestHeadAt_iff.mp cast
  obtain ⟨q, hq, hu, hhon⟩ := emittedAt_iff.mp prior
  obtain ⟨_, ht, _, htime⟩ := head_cast_sends hv hq hu
  have htrace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hj := emittedAt_lt_length hv prior
  obtain ⟨P, k, hb, hav, hx, hs, _, hkj⟩ := full_source_of_head_tally_run hv clean.2 hq hu
    (ht.symm ▸ hhon) (T := evtTime r j) le_rfl
    (htrace.cutTime_le_horizon (j + 1) (Nat.succ_le_of_lt hj)) hB path
  have hd := restored_cast_prev_deadline hv cast slot awake restore (hkj.trans htime)
  obtain ⟨_, _, l, n, f, hl, hf, hcase, hlt, _⟩ :=
    post.message _ k (.envelope P) hx hs y i p hy (List.getElem?_eq_some_iff.mp he).1 hd
  have hli : l < i := by
    rcases hl with h | ⟨rfl, _⟩
    · exact h
    · exact (not_lt_of_ge hd hlt).elim
  have hm := List.mem_of_getElem? hf
  have hpost : f.acPost.holds P := by
    rcases hcase with ⟨-, ℓ, hc, hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hm hc
      rw [hcall] at hstep
      have h := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState f.acPre) _ (.envelope P))
        (eraseFrame ℓ.frame) _) (eraseFrame ℓ.frame) _ self).1 = f.acPost at h
      let S := AC.receive (params (Reads.atCut r y l)) (eraseState f.acPre) (evtTime r l)
        (.envelope P)
      have hh : S.holds P := by
        simp only [S, AC.receive]
        split
        · rename_i h; exact h.resolve_right (envelope_root_ne_of_sendOrAdmit hv hs)
        · exact ⟨evtTime r l, List.mem_cons_self⟩
      obtain ⟨d, hd⟩ := hh
      refine ⟨d, ?_⟩
      rw [← h, tryHead_envelopes, optimistic_envelopes]
      exact hd
    · exact hhold
    · exact hm.elim
  obtain ⟨d, hP⟩ := hpost
  have hnext := entry_envelopes_cut hv y hm _ hP
  have hstamp : d ≤ evtTime r l := by
    obtain ⟨n, hn, hn'⟩ := envelope_receipt_cut r.2 hv y (j := l + 1) (by omega) hnext
    have ht' : r.2.cutTime n = d := hn'.1
    rw [← ht']
    exact htrace.cutTime_mono n (l + 1) hn (Nat.succ_le_of_lt (hli.trans hi))
  let w := 4 * r.1.ΔAC * (u.slot : Time)
  let a := w + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ w := by dsimp [w]; positivity
  have hwa : w ≤ a := by dsimp [a]; linarith
  have hda : deadline r y i (max (evtTime r k) b₁) r.1.ΔAC ≤ a + r.1.ΔAC := by
    -- Bound the restart separately; the cast may be later than the service window.
    apply (deadline_le (r := r) (y := y) (k := i) (S := w) ?_).trans
    · exact add_le_add_left (max_le (max_le (hkj.trans htime) restore) hwa) _
    · intro n hni hR
      obtain ⟨z, hz⟩ := restart_event hv hR
      have heq : evtTime r n = z := evtTime_of_getElem hz
      have hzi := heq ▸ evtTime_mono hv hni hi
      rw [heq]
      by_contra! hzw
      have hzpred : w ≤ z - 1 := by unfold Time at *; omega
      have hnot := (hv.restart_at_wake y z (List.mem_of_getElem? hz)).2.2
      change r.2.point.env.awake y (z - 1) = false at hnot
      rw [awake (z - 1) hzpred (by unfold Time at *; omega)] at hnot
      cases hnot
  have hda' := (deadline_mono hv hli.le _ _).trans hda
  have hea : d < a + r.1.ΔAC := hstamp.trans_lt (hlt.trans_le hda')
  have htcast := (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  change 4 * r.1.ΔAC * (v.slot : Time) ≤ evtTime r i at htcast
  rw [slot] at htcast
  push_cast at htcast
  have hcall : a + r.1.ΔAC ≤ evtTime r i := by dsimp [a, w]; linarith
  have hfinal := envelope_mono r.2 hv y (i := l + 1) (j := r.2.events.length)
    (by omega) le_rfl hnext
  have ha' : max a w = a := max_eq_left (by dsimp [a]; linarith)
  have hH := hcall.trans (htrace.cutTime_le_horizon (i + 1) (Nat.succ_le_of_lt hi))
  have hav' := (relayed_of_valid clean.1).1.1 _ _ a hav htime
    ((by linarith : a ≤ a + r.1.ΔAC).trans hH)
  obtain ⟨c, hc, hct, Q, ⟨z, hz⟩, hbind, τ, hτ⟩ := full_ready_cut_of_early_envelope
    (relayed_of_valid clean.1).1 hb hav' h0 hfinal (ha'.symm ▸ hea)
    (ha'.symm ▸ hH)
    (ha'.symm ▸ fun hf => hy (r.2.point.faultyAt_mono hcall hf))
    (ha'.symm ▸ fun t hwt ht => awake t hwt (ht.trans hcall))
  rw [ha'] at hct
  have hci : c ≤ i := by
    by_contra! h
    exact (not_lt_of_ge (htrace.cutTime_mono (i + 1) c h hc)) (hct.trans_le hcall)
  refine ⟨Q, ⟨z, envelope_mono r.2 hv y hci hi.le hz⟩, hbind, τ, ?_, samples_mono r.2 y hci hτ⟩
  exact (sample_time_le_cut r.2 hv y hc hτ).trans_lt (hct.trans_le hcall)

end Consensus.EpbsGoldilocks

end
