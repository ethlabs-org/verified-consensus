module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen-tree facts in the original historical universe -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n}

theorem honest_vote_restarts_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {s : Nat} {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  obtain ⟨h1, h2⟩ := honest_vote_restarts
    (hac.upTo (hac.localRun.time_nonneg i)).localRun hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs
  exact ⟨fun c hci hr => h1 c hci
    ((ACTrace.upTo_restartAt (tr := _)).mpr ⟨hac.localRun.time_mono hci, hr⟩), h2⟩

theorem accepted_voter_tree_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hΔ := sp.toParams.hΔ
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    linarith [(honest_vote_restarts_at hac hy hc hs).2]
  exact accepted_voter_tree (hac.upTo (hac.localRun.time_nonneg i)).localRun hac.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs hBU
    (hacc.imp_right fun ⟨k, hk, hkt⟩ =>
      ⟨k, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkt.le.trans hT, hk⟩, hkt⟩) hFB

/-- The head of an honest vote of a slot at most `s` is accepted by a slot-`(s+1)` voter, whose
`Σ.F` it extends, before `t_s + 3Δ`: its voter accepted it by `t_s + Δ`, and the service relays
it. -/
private theorem honest_head_accepted_at
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {ΔF b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHd : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e'.msg.head)
    (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts s + 3 * sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ', hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hkt⟩ := cast_head_fcRoot_at run hac hx ⟨hcx, hex⟩
  obtain rfl : Hd' = Hd := hac.localRun.coherent.1
    ((frameIn_at run hac hx hcx).2 hHd't) hHd (hHd'r.trans hHdr.symm)
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at hac hy hc hs
  refine (frame_anc_accepted_at run hac hx hcx hHd't .refl).imp_right fun ⟨q, hqk, hA⟩ => ?_
  have hqt : tr.time q ≤ sp.ts s + sp.Δ :=
    ((run.time_mono hqk).trans hkt).trans (add_le_add_left ((AC.ts_le_iff sp).2 (by omega)) _)
  have hdl : ∀ c ≤ i, tr.projAC.deadline y c (tr.time q) ≤ sp.ts s + 2 * sp.Δ := fun c hci => by
    linarith [ac_deadline_le_of_restarts (T := tr.projAC) (fun k hk => hrs k (hk.trans hci))
      (tr.time q), max_le hqt (le_add_of_nonneg_right hΔ.le)]
  have hdi := hdl i le_rfl
  obtain ⟨m, hmi, hAy, hmt⟩ := hsync.acRelay x q Hd' (run.antitone (run.time_mono hqk) hx) hA
    (run.time_nonneg q) y i ℓ hy hc.1 (by linarith) (by linarith) hFHd
  exact ⟨m, hAy, hmt.trans_le ((hdl m hmi).trans (by linarith))⟩

set_option linter.unusedVariables false in
theorem honest_head_frozen_at
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (pairing : EventPairing labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {ΔF b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z)
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W := by
  obtain ⟨Hd, hHd, hHdr, hZHd⟩ := hZ
  have hFHd := hFZ.trans hZHd
  exact ⟨Hd, accepted_voter_tree_at hac hy hc hs hHd
    (honest_head_accepted_at run hac hsync hy hc hs hib hv hs' hHd hHdr hFHd) hFHd, hZHd⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
