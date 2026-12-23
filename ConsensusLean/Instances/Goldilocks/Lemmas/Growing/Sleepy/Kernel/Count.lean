module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Participants
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.ServicePrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Origin support from native execution and finite service -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n}

/-- Retaining the execution does not replace its historical block universe. -/
theorem result_supporter_at {ini}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {r s : Nat} {b : Time}
    (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ b)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hparts : 2 * ((H (tr.time r))ᶜ ∩ AC.voters {v | v ∈ (tr.projAC.state x r).pool s}).ncard ≤
      (AC.voters {v | v ∈ (tr.projAC.state x r).pool s}).ncard) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ b ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hm := hac.localRun.time_mono
  have hres' := (AC.upTo_resultAt hm).mpr ⟨le_rfl, hres⟩
  obtain ⟨z, hz, q, hqr, e, hv, _, hes, hVB⟩ := AC.result_honest_supporter_of_participants
    sp (hac.upTo (hac.localRun.time_nonneg r)) hx hres' hBC (by
      rw [Trace.upTo_state tr.projAC x (fun _ h => hm h.le)]
      exact hparts)
  exact ⟨z, q, e, hac.localRun.antitone (hm hqr.le) hz,
    (hm hqr.le).trans hrb, (AC.upTo_voteAt.mp hv).2, hes, hVB⟩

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
  have hΔ := sp.toParams.hΔ
  obtain ⟨X, r, CV, hX, hrb, hR | hO⟩ := originWithin_iff.1 hC
  · obtain ⟨ell, hu, -, -⟩ := id hR
    have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
    have hsr : sp.ts s + sp.Δ ≤ tr.time r := by linarith
    have hcount := faults_lt_voters run calendar hac hKB hBK hs hsr hrb ht.le
    set W := AC.voters {v | v ∈ (tr.projAC.state X r).pool s} with hW
    -- the slot's voters still honest at the update are in the writer's pool
    have hJW : VotersAt tr H s (tr.time r) ⊆ W := fun y hyv => by
      obtain ⟨hy, k, e, hv, hes⟩ := votersAt_iff.1 hyv
      obtain ⟨hyk, ℓ, hc⟩ := hVoteAt_iff.1 hv
      have hk := (cast_head_fcRoot_at run hac hyk hc).2
      rw [hes] at hk
      have hp := participant_of_vote (hac.upTo (run.time_nonneg r)).localRun
        (AC.Growing.ServiceWindowBefore.retain hac.localRun ⟨hsync.message, hsync.acRelay⟩) ha hX
        ((AC.upTo_updateAt run.time_mono).mpr ⟨le_rfl, hu⟩) hrb hy
        (AC.upTo_voteAt.mpr ⟨hk.trans hsr, ℓ, hc⟩) hes hk
      rwa [Trace.upTo_state tr.projAC X (fun _ h => run.time_mono h.le)] at hp
    have hFW : (H (tr.time r))ᶜ ∩ W ⊆ K.committee s ∩ (H (tr.time r))ᶜ := by
      rintro _ ⟨hy, v, hv, rfl⟩
      exact ⟨hKB.hP.1 _ X hX r (fun _ h => run.time_mono h.le) s v hv, hy⟩
    have hsub := Set.ncard_le_ncard (Set.union_subset hJW
      (Set.inter_subset_right : (H (tr.time r))ᶜ ∩ W ⊆ W))
    rw [Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hy hf => hf.1 (votersAt_iff.1 hy).1)]
      at hsub
    have := Set.ncard_le_ncard hFW
    obtain ⟨z, q, e, hz, hqb, hv, hes, hext⟩ :=
      result_supporter_at hac hX hrb hR .refl (by rw [← hW]; omega)
    exact ⟨z, q, e, hVoteAt_iff.mpr ⟨hz, hv⟩, hqb, hes, hext⟩
  · obtain ⟨ell, A, -, hsl, hsel, -⟩ := id hO
    change sp.slot (tr.time r) = s at hsl
    have hf := hBK.twoK s (tr.time r) hs
      ((AC.ts_le_iff_le_slot sp (run.time_nonneg r) _).mpr (by rw [hsl])) hrb
      (hsl ▸ (AC.optimisticSelect_time_lt hsel).le)
    rw [hKB.hsize s] at hf
    obtain ⟨z, q, e, hz, hqb, hv, hes, hext⟩ :=
      optimistic_supporter_at hac hKB.hP (by omega) hX hrb hf hO
    exact ⟨z, q, e, hVoteAt_iff.mpr ⟨hz, hv⟩, hqb, hes, hext⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
