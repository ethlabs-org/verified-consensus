module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Origin support from native execution and finite service -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n}

theorem honest_supporter_at
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {ini}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b) :
    ∃ x j e, HVoteAt tr H x j e ∧ tr.time j ≤ b ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨X, r, CV, hX, hrb, hO⟩ := originWithin_iff.1 hC
  obtain ⟨p, h⟩ := AC.Growing.confirmation_of_origin hac ⟨hsync.message, hsync.acRelay⟩ ha hKB.hP
    (hKB.hsize s) hX hO hrb
  obtain ⟨q, hq, e, he, hH, -, hes, hext⟩ := h.supporter hac hKB.hP (fun e =>
    hKB.hsize s ▸ hBK.twoK s _ hs (h.optimistic e).1 hrb (h.optimistic e).2.le) fun P hP => by
    obtain rfl := Option.mem_def.1 hP
    have ht : tr.time r = _ := h.regular P rfl
    have hΔ := sp.toParams.hΔ
    have hsr : sp.ts s + sp.Δ ≤ tr.time r := by linarith
    refine (faults_lt_voters run calendar hac hKB hBK hs hsr hrb ht.le).trans_le
      (Set.ncard_le_ncard fun y hy => ?_)
    obtain ⟨hy, k, e, hv, hes⟩ := votersAt_iff.1 hy
    obtain ⟨hyk, hv⟩ := hVoteAt_iff.1 hv
    exact ⟨h.voter hac hyk hv hes (hes ▸ (cast_head_fcRoot_at run hac hyk hv.choose_spec).2), hy⟩
  exact ⟨_, q, e, hVoteAt_iff.mpr ⟨run.antitone (run.time_mono hq) hH, he⟩,
    (run.time_mono hq).trans hrb, hes, hext⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
