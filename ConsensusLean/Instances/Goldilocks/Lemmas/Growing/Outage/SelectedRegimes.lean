module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutageDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage majorities and receiver service

Retention preserves the original honest-block universe. Committee membership,
actual selected tick calls and receiver service suffice without stock FG replay.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- Actual selected ticks turn the all-votes extension theorem into a charged majority. The
restored-vote conclusion is an intermediate input, not a new premise field. -/
theorem extending_majority_after_r_at_with
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {q : Nat} (hrq : D.r < q) {d : Time} (hd₁ : sp.ts q + sp.Δ ≤ d)
    (hd₂ : d ≤ sp.ts q + 6 * sp.Δ) (hBK : CommitteeBoundsFrom tr H D.K 0 d) :
    ExtendingMajorityAt tr H D.K D.P q d := by
  rw [extendingMajorityAt_iff]
  have hO : D.K.committee q ∩ OpponentsAt tr H D.P q d ⊆ D.K.committee q ∩ (H d)ᶜ := by
    rintro x ⟨hxK, hx⟩
    rcases opponentsAt_iff.mp hx with hx | ⟨_, k, e, hv, hs, hne⟩
    · exact ⟨hxK, hx⟩
    · exact absurd (hall x k e hv (hs ▸ hrq)) hne
  refine (Set.ncard_le_ncard hO).trans_lt ((hBK.slotK q d (Nat.zero_le _) hd₁ le_rfl hd₂).trans_le
    (Set.ncard_le_ncard ?_))
  rintro x ⟨hxK, hx, hw, hj⟩
  obtain ⟨k, e, hv, hs, _⟩ := vote_of_awake_joined_at_with D (D.hrun.antitone hd₁ hx) hxK hw hj
  exact extendingCastersAt_iff.mpr ⟨hx, k, e, hv, hs, hall x k e hv (hs ▸ hrq)⟩

/-- Receiver service restricts to honest validators at the horizon, retaining `U`. -/
theorem receiverService_upTo_with {g d : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    (hy : y ∈ H d) :
    ReceiverServiceAfter (H d) (tr.HonestBlocksAt H) g y (tr.projAC.upTo d) := by
  have hm : Monotone tr.projAC.time := D.hrun.time_mono
  refine ⟨fun x hx i m hm' j ℓ hc hdl => ?_, fun x hx i B hB j ℓ hc hdl hF => ?_⟩
  · obtain ⟨hid, hm'⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hm'
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdl
    obtain ⟨k, hkj, hik, hp, hkdl⟩ := hS.message x i m (D.hrun.antitone hid hx) hm' j ℓ
      (D.hrun.antitone hjd hy) hc hdl
    have hkd := (hm hkj).trans hjd
    exact ⟨k, hkj, hik, ACTrace.upTo_processAt.mpr ⟨hkd, hp⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkdl⟩
  · obtain ⟨hid, hB⟩ := ACTrace.upTo_acceptAt.mp hB
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdl
    obtain ⟨k, hkj, hk, hkdl⟩ := hS.relay x i B (D.hrun.antitone hid hx) hB j ℓ
      (D.hrun.antitone hjd hy) hc hdl hF
    have hkd := (hm hkj).trans hjd
    exact ⟨k, hkj, ACTrace.upTo_acceptAt.mpr ⟨hkd, hk⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkdl⟩

omit D in
private theorem deadline_le_two {y : Fin sp.n} {c : Nat} {t g : Time}
    (h : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ t) (hg : g ≤ t + sp.Δ)
    {τ : Time} (hτ : τ ≤ t + sp.Δ) :
    tr.projAC.deadline y c (max τ g) ≤ t + 2 * sp.Δ := by
  have h₁ := ac_deadline_le_of_restarts h (max τ g)
  have hΔ := sp.toParams.hΔ
  linarith [max_le (max_le hτ hg) (show t ≤ t + sp.Δ by linarith)]

/-- Every actual honest vote's head has native acceptance provenance and early resolution. -/
theorem vote_held_before_early_at_with
    {g : Time} {y : Fin sp.n} {q c : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ tr.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts q)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hx : x ∈ H (tr.time c)) (hes : e.msg.slot = q) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHdU : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e.msg.head)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    e.msg ∈ (tr.projAC.state y c).pool q ∧ Hd ∈ ℓ.frame.tree ∧
      AC.resolutionTime (tr.projAC.state y c) ℓ.frame e.msg <
        AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hm := D.hrun.time_mono
  obtain ⟨hxj, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv
  have hslot := (SleepyKernel.castAt_spec_at D.hrun D.acRun hxj ⟨hcv, hev⟩).2.1
  obtain ⟨⟨Hd₀, hHd₀, hHd₀r, -⟩, htj⟩ :=
    SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hxj ⟨hcv, hev⟩
  obtain rfl : Hd₀ = Hd := D.coherent.1
    ((SleepyKernel.frameIn_at D.hrun D.acRun hxj hcv).2 hHd₀) hHdU (hHd₀r.trans hHdr.symm)
  rw [hes] at htj
  obtain ⟨hΦ, -⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hy hc
  have hr := D.acRun.upTo (D.hrun.time_nonneg c)
  have hc' : (tr.projAC.upTo (tr.time c)).CallAt y c ℓ := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  -- service pools the vote
  have hpool := vote_pooled_before_early hr hy (receiverService_upTo_with D hS hy) hc' hct hg
    (fun k hk hrk => hres k hk (ACTrace.upTo_restartAt.mp hrk).2) hx
    (AC.upTo_voteAt.mpr ⟨show tr.time j ≤ tr.time c by linarith, ℓv, hcv, hev⟩) hes
  rw [Trace.upTo_state tr.projAC y (fun k hk => hm hk.le)] at hpool
  -- the voter accepted the head by its cast, and service relays it to the receiver
  obtain ⟨hHdt, hacc⟩ : Hd₀ ∈ ℓ.frame.tree ∧
      AC.AcceptedBefore tr.projAC y Hd₀ (sp.ts q + 2 * sp.Δ) := by
    rcases SleepyKernel.frame_anc_accepted_at D.hrun D.acRun hxj hcv hHd₀ .refl with
      hgen | ⟨k, hk, hak⟩
    · refine ⟨?_, Or.inl hgen⟩
      obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr.localRun hy c ℓ hc'
      obtain rfl : Hd₀ = G := D.coherent.1 hHdU hGU (hgen.trans hGr.symm)
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hF with h | ⟨Q, _, hQ⟩
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hQ.2.2.symm.trans hGp) (Option.some_ne_none _)
    · have hdl := fun k' (hk' : k' ≤ c) =>
        deadline_le_two (fun a ha => hres a (ha.trans hk')) hg ((hm hk).trans htj)
      obtain ⟨ky, hky, hay, hkyt⟩ := hS.relay x k Hd₀ (D.hrun.antitone (hm hk) hxj) hak c ℓ hy hc
        ((hdl c le_rfl).trans hct) hF
      exact ⟨SleepyKernel.mem_tree_of_acceptAt_at D.hrun D.acRun hy hay hky hc hF,
        Or.inr ⟨ky, hay, hkyt.trans_le (hdl ky hky)⟩⟩
  have hst := SleepyKernel.blockStamp_lt_of_acceptedBefore_at D.hrun D.acRun hy hc hHdt hacc
    (fun k hk hrk => (hres k hk hrk).trans_lt (by linarith)) hct
  exact ⟨hpool.1, hHdt, (AC.resolutionTime_lt_iff hΦ).mpr ⟨⟨Hd₀, hHdt, hHdr,
    (SleepyKernel.frame_slot_le_at D.hrun D.acRun hxj hcv _ hHd₀).trans hslot.ge⟩, hpool.2,
      hHdr ▸ hst⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
