module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FamilyMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count

public section

/-! # Origin-frontier extension over selected execution facts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload Vote)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}

theorem compatible_of_voteExtends (coherent : Coherent (tr.HonestBlocksAt H)) {v : Vote sp.n}
    {C C' : (goldilocksNode sp).Blk} (h : AC.VoteExtends (tr.HonestBlocksAt H) v C)
    (h' : AC.VoteExtends (tr.HonestBlocksAt H) v C') :
    Compatible (tr.HonestBlocksAt H) C C' :=
  AC.Growing.compatible_of_voteExtends coherent h h'

theorem origins_below_succ_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs : σ₀ ≤ s)
    (ha : a ≤ sp.ts s)
    (hP : HealedOriginsBelow tr H g rL rO s b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedOriginsBelow tr H g rL rO (s + 1) b := by
  rw [healedOriginsBelow_iff] at hP ⊢
  have hnew : ∀ C C' j, j < s → HealedOrigin tr H g rL rO C s b →
      HealedOrigin tr H g rL rO C' j b → Compatible (tr.HonestBlocksAt H) C C' := by
    intro C C' j hj hC hC'
    obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨x, i, e, hv, hib, hes, Hd, hHd, hHdr, hOH⟩ :=
      honest_supporter_at run calendar hac hKB hsync hBK hs ha hO
    exact compatible_of_voteExtends coherent ⟨Hd, hHd, hHdr, hCO.trans hOH⟩
      (healedVotesBelow_iff.1 hV C' j hC' x i e hv hib (by omega) (by omega))
  intro C j C' j' hj hj' hC hC'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hP C j C' j' hj hj' hC hC'
  · exact Or.symm (hnew C' C j hj hC' hC)
  · exact hnew C C' j' hj' hC hC'
  · obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨O', hO', hC'O'⟩ := healed_below_origin_at run hac hC'
    obtain ⟨x, i, _, hx, hi, hO⟩ := originWithin_iff.1 hO
    obtain ⟨y, k, _, hy, hk, hO'⟩ := originWithin_iff.1 hO'
    rcases AC.Growing.origins_compatible hac ⟨hsync.message, hsync.acRelay⟩ ha hKB.hP (hKB.hsize _)
      (fun d h0 h1 h2 => hKB.hsize _ ▸ hBK.twoK _ d hs h0 h1 h2) hx hy hO hO' hi hk with h | h
    · exact Anc.total coherent (hCO.trans h) hC'O'
    · exact Anc.total coherent hCO (hC'O'.trans h)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
