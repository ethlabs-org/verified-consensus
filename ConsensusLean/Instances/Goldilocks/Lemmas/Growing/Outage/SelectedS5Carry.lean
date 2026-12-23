module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSupport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Restored carry over the retained selected AC execution -/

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

omit D in
/-- With every restart by `t`, a deadline for a source time and a service start by `t + Δ` is by
`t + 2Δ`. -/
private theorem deadline_le {y : Fin sp.n} {i : Nat} {t g τ : Time}
    (hrs : ∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ t) (hg : g ≤ t + sp.Δ)
    (hτ : τ ≤ t + sp.Δ) : ∀ c ≤ i, tr.projAC.deadline y c (max τ g) ≤ t + 2 * sp.Δ := by
  intro c hc
  have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC)
    (fun k hk hr => hrs k (hk.trans hc) hr) (max τ g)
  have hΔ := sp.toParams.hΔ
  linarith [max_le (max_le hτ hg) (show t ≤ t + sp.Δ by linarith)]

/-- Receiver service relays an earlier honest head before the restored freeze. -/
theorem honest_head_accepted_after_at_with
    {g : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {q : Nat} (hg : g ≤ sp.ts q + sp.Δ) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = q + 1) {x : Fin sp.n} {k : Nat}
    {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ q)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e'.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts q + 3 * sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨hxk, ℓ', hcx, hex⟩ := hVoteAt_iff.mp hv
  obtain ⟨⟨Hd', hHd't, hHd'r, _⟩, hkt⟩ :=
    SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hxk ⟨hcx, hex⟩
  obtain rfl : Hd' = Hd := D.coherent.1
    ((SleepyKernel.frameIn_at D.hrun D.acRun hxk hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  obtain ⟨hrs, hti⟩ := SleepyKernel.honest_vote_restarts_at D.acRun hy hc hs
  rcases SleepyKernel.frame_anc_accepted_at D.hrun D.acRun hxk hcx hHd't .refl with
    hgen | ⟨m, hmk, hacc⟩
  · exact Or.inl hgen
  have hmt : tr.time m ≤ sp.ts q + sp.Δ := by
    linarith [D.hrun.time_mono hmk, ts_le_ts (sp := sp) hs']
  have hdl := deadline_le hrs hg hmt
  obtain ⟨k', hk'i, hAy, hk't⟩ := hS.relay x m Hd' (D.hrun.antitone (D.hrun.time_mono hmk) hxk)
    hacc i ℓ hy hc.1 ((hdl i le_rfl).trans (by change _ ≤ tr.time i; linarith)) hFHd
  exact Or.inr ⟨k', hAy, (hk't.trans_le (hdl k' hk'i)).trans_le (by linarith)⟩

/-- Service carries honest slot votes and their heads into the restored read point. -/
theorem carryAt_after_at_with
    {g : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {s : Nat} (hg : g ≤ sp.ts s + sp.Δ) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hCV : ∀ v ∈ CV, ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg = v ∧ v.slot = s ∧
      ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ℓ.frame.F Hv) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hΔ := sp.toParams.hΔ
  have hm := D.hrun.time_mono
  have hr := D.acRun.upTo (D.hrun.time_nonneg i)
  obtain ⟨hrs, hti⟩ := SleepyKernel.honest_vote_restarts_at D.acRun hy hc hs
  have hcarry := SleepyKernel.carryAt_of_delivered hr.localRun hr.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs (CV := CV) fun v hv => by
    obtain ⟨x, k, e', hv', rfl, hvs, Hv, hHv, hHvr, hFHv⟩ := hCV v hv
    obtain ⟨hxk, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv'
    have hk2 := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hxk ⟨hcv, hev⟩).2
    have hk1 := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) e'.msg.slot).mpr
      (by rw [(SleepyKernel.castAt_spec_at D.hrun D.acRun hxk ⟨hcv, hev⟩).2.1])
    rw [hvs] at hk1 hk2
    obtain ⟨k', hk'i, hkk', hp, hk'dl⟩ := hS.message x k e'.msg hxk
      ⟨ℓv, hcv, Or.inl ⟨e', hev, rfl⟩⟩ i ℓ hy hc.1
      ((deadline_le hrs hg hk2 i le_rfl).trans (by change _ ≤ tr.time i; linarith))
    -- a vote processed before the service start is fresh from its processing time
    refine ⟨hvs, ⟨min (max (tr.time k) g) (tr.time k'),
      le_min (hk1.trans (le_max_left _ _)) (hk1.trans hkk'),
      (min_le_left _ _).trans_lt (max_lt (by linarith) (by linarith)), fun _ =>
        (AC.upTo_messageServedBefore hm le_rfl).mpr ((AC.messageServedBefore_iff _ _ _ _).mpr
          (Or.inl ⟨k', hk'i, min_le_right _ _, hp, ?_⟩))⟩,
      Hv, hHvr, Or.inr ?_⟩
    · rcases min_choice (max (tr.time k) g) (tr.time k') with h | h <;> rw [h]
      · exact hk'dl
      · rw [projAC_deadline]
        exact (lt_add_of_pos_right _ hΔ).trans_le (tr.self_add_le_deadline y k' _ _)
    · exact (honest_head_accepted_after_at_with D hS hg hy hc hs hv' hvs.le hHv hHvr
        hFHv).imp_right fun ⟨ky, hky, ht⟩ => ⟨ky, ACTrace.upTo_acceptAt.mpr
          ⟨ht.le.trans (by change _ ≤ tr.time i; linarith), hky⟩, ht⟩
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  exact ⟨Hv, hHv, hHvr, fun X hX => (hacc X hX).imp_right
    fun ⟨k, hk, hkt⟩ => ⟨k, (ACTrace.upTo_acceptAt.mp hk).2, hkt⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
