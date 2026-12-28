module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFullRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FinalizedTwo
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastViableRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp

/-! # The read frame of the regular FULL read

At the regular read `T = ts(b.slot + 2) + 2Δ` of a reader ready there, with the honest ballots of
slots `b.slot + 1` and `b.slot + 2` above `⟨b, FULL⟩` (`nextSlotBallot_above_full`):
the reader's finalized block is below `b` at its cuts up to `T`
(`finalized_anc_candidate_run_two`), the reader holds `b` above its finalized block before its
tick at `T` (`line_stored_before_freeze_call`), and at the read `⟨b, FULL⟩` is in the domain of
the node's frame (`status_domain_at_store`, FullDomain.lean): every honest attestation since the
reset names a block below `b` or above a child of `b` binding its payload
(`releasedTarget_fullSide`, CastViableRun.lean), and `b`'s payload is ready
(`payload_ready_at_read`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The read frame of the regular FULL read.** In a run drained at `σ = b.slot + 1` to the
read `T = ts(b.slot) + 10Δ`, with HeadFaultBound (3) and PromptHeads for `⟨b, FULL⟩` at `σ`, `b`
honest and promptly released, and the horizon-honest seated ballots of slots `σ` and `σ + 1`
above `⟨b, FULL⟩`, a reader ready at `T` has: its finalized block below `b` at its cuts up to
`T`; `b` above its finalized block before its tick at `T`; and at the read, `⟨b, FULL⟩` in the
domain of its frame. -/
theorem readFrame_full (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {b : Beacon (Fintype.card V)}
    (hD : DrainedFrom r g rh aR (b.slot + 1) (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC))
    (hfb : HeadFaultBound ep r (b.slot + 1) 3 r.2.horizon)
    {requireArrival : Bool}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ requireArrival)
    (hbH : b ∈ HonestBlocks r) (hPR : PromptEnvelope ep r b)
    (hNextF : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → b.slot + 1 ≤ a.slot → a.slot ≤ b.slot + 2 →
      RunExtends r ⟨b.root, .full⟩ a.target)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)) :
    (∀ k ≤ r.2.events.length, r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b) ∧
    (∀ jT, r.2.events[jT]? = some (.tick v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)) →
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b) ∧
    (let L := localAt ep r v (4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC)
      let Ψ := Goldilocks.Node.frame L.node
      Ψ.F ∈ Ψ.tree ∧ b ∈ Ψ.tree ∧ Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨b.root, .full⟩ ∧
        AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, .full⟩) := by
  classical
  set T : Time := 4 * r.1.ΔAC * b.slot + 10 * r.1.ΔAC with hTdef
  have : Nonempty V := ⟨v⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hF := committeeHonestHalf_of_healthy_gst hv hD.healthy (g_le_floor g _ h4)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g) (rh := rh)
    (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)
  have hA := attSourcedByLock_high hv hnc
    (highSourceFloor_of hv hnc hD)
  have hgt : g ≤ 4 * r.1.ΔAC * b.slot := by simpa using gst_le_prevSlot_of_drained hD
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * b.slot := by positivity
  have hTH : T ≤ r.2.horizon := hRR.2.1
  have hvT : r.2.point.HonestAt v T := hRR.2.2.1
  have honest_le : ∀ τ, τ ≤ T → r.2.point.HonestAt v τ := fun τ hτ hf =>
    hvT (r.2.point.faultyAt_mono hτ hf)
  have hts1 : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) = 4 * r.1.ΔAC * b.slot + 4 * r.1.ΔAC := by
    push_cast; ring
  have hts3 : 4 * r.1.ΔAC * ((b.slot + 2 + 1 : Nat) : Int) =
      4 * r.1.ΔAC * b.slot + 12 * r.1.ΔAC := by push_cast; ring
  have hH : 4 * r.1.ΔAC * ((b.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ r.2.horizon := by linarith
  -- a seed ballot of slot `σ` above `⟨b, FULL⟩`, its voter holding `b` high
  obtain ⟨c₀, j₀, hc₀, hc₀s, -, hc₀x⟩ := exists_promptBallot hv (by decide : 1 ≤ 3) hfb hPH hH
  have hc₀z := hc₀s ▸ (emittedAt_time hv hc₀).2
  have hc₀z' : r.2.cutTime (j₀ + 1) ≤ T := hc₀z.trans (by linarith)
  have hj₀l : j₀ + 1 ≤ r.2.events.length := emittedAt_lt_length hv hc₀
  obtain ⟨hx₀, hb₀⟩ := voter_holds_candidate hv hnc hbH hc₀ hc₀x
  have hbh {y : V} {k : Nat} (hbk : b ∈ (Reads.atCut r y k).node.fg.tree) :
      rh + 1 ≤ ((Reads.atCut r y k).node.fg.σ b.root).h :=
    hHigh_of_drained_ext hv hnc hD hK hc₀ hc₀z' hc₀s.ge hbH hc₀x le_rfl hbk
  -- the stores up to `T` hold blocks of slot at most `b.slot + 2`, and so are the ballots
  have before {k jc : Nat} (hk : k ≤ r.2.events.length) (hkT : r.2.cutTime k ≤ T) (hjc : jc < k) :
      evtTime r jc < 4 * r.1.ΔAC * ((b.slot + 2 + 1 : Nat) : Int) :=
    ((cutTime_le hv hjc hk).trans hkT).trans_lt (by linarith)
  have slotK (k) (hk : k ≤ r.2.events.length) (hkT : r.2.cutTime k ≤ T) :
      ∀ B ∈ (Reads.atCut r v k).node.fg.tree, B.slot ≤ b.slot + 2 :=
    (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hk (b.slot + 2) fun j hj e he _ _ => by
      rw [← evtTime_of_getElem he]; exact before hk hkT hj)).1
  have hBalN (N) (hN : N ≤ r.2.events.length) (hNT : r.2.cutTime N ≤ T) (d jd) (hjd : jd < N)
      (hd : EmittedAt r d jd) (hdH : r.2.point.HonestAt (r.2.key d.signer) r.2.horizon)
      (hds : b.slot + 1 ≤ d.slot) : RunExtends r ⟨b.root, .full⟩ d.target :=
    hNextF d jd hd hdH (emittedAt_seated hv hd) hds (emittedAt_slot_le hv hd (before hN hNT hjd))
  have hlinesN (N) (hN : N ≤ r.2.events.length) (hNT : r.2.cutTime N ≤ T) (l n) (hn : n ≤ N)
      (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) rh l n) :
      RootsComparable r l.target.root b.root :=
    rootsComparable_high_next hv hnc hD hbH hK
      ⟨c₀, j₀, hc₀, hc₀z', hc₀s.ge, ballotAbove_of_runExtends_honest hv hnc hbH hc₀x⟩ hl
      (hn.trans hN) ((cutTime_le hv hn hN).trans hNT) fun c jc hc hcH hjc hcs T₁ hT₁ hT₁r =>
        Or.inr (honest_anc_of_runExtends hv hnc (hBalN N hN hNT c jc (by omega) hc hcH hcs) hbH rfl
          hT₁ hT₁r)
  -- (a) the finalized block below `b`
  have hfin : ∀ k ≤ r.2.events.length, r.2.point.HonestAt v (r.2.cutTime k) →
      r.2.cutTime k ≤ T → Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v k).node.fg.F b :=
    fun k hk hvk hkT => finalized_anc_candidate_run_two hv hnc hD hA hj₀l hx₀ hb₀ (hbh hb₀) hk hvk
      (hlinesN k hk hkT) (slotK k hk hkT)
  -- restarts are by the GST
  have hrs : ∀ i, RestartAt r v i → evtTime r i ≤ T → evtTime r i ≤ 4 * r.1.ΔAC * b.slot := by
    intro i hrst hiT
    have hre := hD.reset.restart v i (honest_le _ hiT) hrst hiT
    have hg0 : max g 0 ≤ 4 * r.1.ΔAC * b.slot := max_le hgt ht0
    linarith
  -- (b) `b` held above the finalized block before a call at `T`
  have hcall (jT) (hc : IsCall r v jT) (hev : evtTime r jT = T) :
      b ∈ (Reads.atCut r v jT).node.fg.tree ∧
        (Reads.atCut r v jT).node.fg.Anc (Reads.atCut r v jT).node.fg.F b := by
    have hjT1 : r.2.cutTime jT ≤ T := (cutTime_le hv (Nat.le_succ jT) hc.1).trans hev.le
    have hFj := hfin jT hc.1.le (honest_le _ hjT1) hjT1
    obtain ⟨k, hkj, hbk, -⟩ := line_stored_before_freeze_call hv hD.reset.net
      (hev ▸ hvT) hev.le hc (s := b.slot + 1) (by rw [hts1]; linarith)
      (by rw [hev, hts1]; linarith)
      (fun i hi hrst => (hrs i hrst ((evtTime_mono hv hi hc.1).trans hev.le)).trans
        (by rw [hts1]; linarith))
      le_rfl ⟨_, _, hj₀l, hx₀, hb₀, hc₀z⟩ hFj
    have hbj := Family.fg_blocks_mono hv v hkj hbk
    exact ⟨hbj, store_anc_of_held_anc hcoh (hFj.mono honestBlocks_subset_held) hbj⟩
  refine ⟨hfin, fun jT hjT => hcall jT (Family.tick_isCall hv hjT) (evtTime_of_getElem hjT), ?_⟩
  -- (c) the read
  set K := ((epbsSystem ep V).trace r).endCut T with hKdef
  have hKl : K ≤ r.2.events.length := Nat.findGreatest_le _
  have hKT : r.2.cutTime K ≤ T := (hRR.readyCut_endCut hv).1.le
  obtain ⟨kc, hkc, hkct⟩ := ReadyRead.exists_call_at hv hRR
  have hbK : b ∈ (Reads.atCut r v K).node.fg.tree :=
    Family.fg_blocks_mono hv v (event_lt_endCut hkc.1 hkct.le).le (hcall kc hkc hkct).1
  have hFbK : (Reads.atCut r v K).node.fg.Anc (Reads.atCut r v K).node.fg.F b :=
    store_anc_of_held_anc hcoh ((hfin K hKl (honest_le _ hKT) hKT).mono honestBlocks_subset_held)
      hbK
  -- `b`'s payload is ready at the read
  have hc := twelve_le_cDur (r := r)
  have hmax := max_self (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC : Time)
  have hR : ReadyPayload b (Reads.atCut r v K).node.ac.holds (Reads.atCut r v K).node.ac.sampled
      id :=
    payload_ready_at_read hv hD.reset.net hPR (by linarith) (y := v) (k := kc)
      (hkct ▸ hvT) hkc hkct.le
      (fun j hj hrst => (hrs j hrst ((evtTime_mono hv hj hkc.1).trans hkct.le)).trans (by linarith))
      (by rw [hkct]; linarith) (w := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) (by linarith)
      (by rw [hmax]; linarith) (by rw [hmax]; exact honest_le _ (by linarith))
      (by
        rw [hmax]
        exact fun d hd₀ hd₁ =>
          hRR.2.2.2 d (max_le (by linarith) (by linarith)) (by linarith))
      (by rw [hmax]; linarith)
  have hdom := status_domain_at_store hv hD ⟨hKl, honest_le _ hKT⟩ (st₀ := .full)
    (fun j hj w t o hs ho hw a hm hH X hX hXr =>
      releasedTarget_fullSide hv hnc hD hF hbH (hBalN K hKl hKT) (hlinesN K hKl hKT) hj hs ho hw
        hm hH hX hXr hbK) hbK hFbK (hbh hbK) (fun _ => hR)
  obtain ⟨hr, hBound, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v K)
  have hbΨ : b ∈ (Goldilocks.Node.frame (Reads.atCut r v K).node).tree := ⟨hbK, hFbK⟩
  exact ⟨⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩, hbΨ,
    anchored_of_bound (fun X hX => anc_toFrame hX.2)
      (boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hBound C hC.1 B hB.1) ⟨b, hbΨ, rfl⟩,
    hdom⟩

end Consensus.EpbsGoldilocks

end
