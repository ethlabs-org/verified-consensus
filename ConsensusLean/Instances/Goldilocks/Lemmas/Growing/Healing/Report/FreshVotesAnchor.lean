module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ProposalStartPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.CurrentLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count

public section

/-! # Causal read-lock and anchor bounds for primed warm votes -/

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Current-slot residue is bounded using only casts strictly before the receiving cast. -/
theorem read_locks_below_of_earlier_heads_at
    {g b : Time} {s₀ p M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts p + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀)
    (hslow : gbar g ≤ sp.ts ((s₀ : Int) - sp.k)) (hsp : s₀ ≤ p) (hp0 : 0 < p)
    (hpb : sp.ts p + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts p + sp.Δ)) (hdes : z = proposer p)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = p)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = p)
    (hmargin : s₀ + sp.k ≤ p)
    (hIH : ∀ x j ev, j < i → x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j ev →
      ev.msg.slot = p → ev.msg.head = P.root)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hlive : p ≤ l.slot + sp.k)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ell.frame.tree)
    (hBr : B.root = l.block) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) B P := by
  obtain ⟨_, hdom, hpass⟩ := KernelProof.current_lock_passage_of_regular_base_primed_at'
    hframe hrun hnc hsvc hawake hf hcatch hnr hm hslow hsp hp0 hpb hz hdes hP hPs hy hc hes
    hmargin hl hlive hB hBr hK
  rcases hpass with h | ⟨hs, _⟩
  · exact h
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hΔ := sp.toParams.hΔ
  have hsub := (Compose.Growing.frameIn_at hrun hnc hy hc.1).2
  have hhi := (Compose.Growing.cast_time_at hrun hnc hy hc).2
  rw [hes] at hhi
  have hsp' : sp.ts s₀ ≤ sp.ts p := (AC.ts_le_iff sp).2 (by exact_mod_cast hsp)
  have hcs := hK.cs2 p (by linarith) (by linarith) _ (hrun.time_nonneg i) (hhi.trans hpb)
  refine AC.current_read_lock_below_of_earlier_heads (hac.upTo (hrun.time_nonneg i)) hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hl (hs.trans hes.symm) K
    (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _) (by rw [hes]; omega)
    (hsub hdom.1.1) (fun x hx j hji ev hv hs' => ?_) (hsub hB) hBr
  obtain ⟨hjd, hv⟩ := AC.upTo_voteAt.mp hv
  exact hIH x j ev hji (hrun.antitone hjd hx) hv (hs'.trans hes)

/-- The deepest live read-lock image, or the F-root, lies below the primed warm proposal. -/
theorem vote_anchor_below_of_earlier_heads_at
    {g b : Time} {s₀ p M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts p + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀)
    (hslow : gbar g ≤ sp.ts ((s₀ : Int) - sp.k)) (hsp : s₀ ≤ p) (hp0 : 0 < p)
    (hpb : sp.ts p + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts p + sp.Δ)) (hdes : z = proposer p)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = p)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = p)
    (hmargin : s₀ + sp.k ≤ p)
    (hIH : ∀ x j ev, j < i → x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j ev →
      ev.msg.slot = p → ev.msg.head = P.root) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) P := by
  have hr := ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg i)).localRun
  have hPhi := Compose.Growing.frameIn_at hrun hnc hy hc.1
  have hPv := (KernelProof.proposal_viable_at_cast_primed_at' hframe hrun hnc hsvc hf hnr
    (by linarith [sp.toParams.hΔ]) hsp hp0 hpb hz hdes hP hPs hy hc hes).1
  have hfP : Anc (tr.HonestBlocksAt H) ell.frame.F P :=
    Anc.mono hPhi.2 (hPhi.1.rooted.2 P (hPhi.1.viableHeads_subset hPv))
  have hlk : ∀ B ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame (tr.time i),
      Anc (tr.HonestBlocksAt H) B P := by
    intro B hB
    obtain ⟨l, hl, B₀, hB₀, hB₀r, hlive, rfl⟩ := AC.mem_liveLockBlocks_of_wf hPhi.1
      (AC.castAt_readPoint_locksWF hr hrun.vstart hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)) hB
    have hslot := (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1
    have hB₀P := read_locks_below_of_earlier_heads_at hframe hrun hnc hsvc hawake hf hcatch
      hnr hm hslow hsp hp0 hpb hz hdes hP hPs hy hc hes hmargin hIH hl
      (by rw [← hes, hslot]; exact hlive) hB₀ hB₀r hK
    exact (Anc.mono hPhi.2 (AC.viableAncestor_anc hPhi.1 hB₀).2).trans hB₀P
  rcases AC.getAnchor_mem_union (Φ := ell.frame) e.readPoint (tr.time i) with h | h
  · exact hlk _ h
  · exact (Set.mem_singleton_iff.1 h) ▸ hfP

end Consensus.Goldilocks.Healing.Growing.Shadow

end
