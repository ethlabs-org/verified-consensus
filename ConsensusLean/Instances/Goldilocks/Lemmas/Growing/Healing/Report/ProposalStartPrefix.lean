module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesFinality
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.LockLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count

public section

/-! # The warm proposal start is a prefix of every primed vote head -/

namespace Consensus.Goldilocks.Healing.Growing.Shadow

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-- A warm live lock is below the root, followed by votes, or from a current optimistic write. -/
private theorem proposal_lock_prefix_cases_window_at
    {g ΔF b : Time} {s₀ s M : Nat} {isTop : Prop}
    {J X B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts (s + 1 : Nat) + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀)
    (hmb : sp.ts (s + 1 : Nat) + sp.Δ ≤ b)
    {z : Fin sp.n} {i : Nat} (hz : z ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt z i ell)
    (hti : tr.time i = sp.ts (s + 1 : Nat))
    {l : AC.Lock} (hl : l ∈ AC.liveLocks sp (tr.projAC.state z i).locks ell.frame (tr.time i))
    (hwarm : s₀ + sp.k ≤ l.slot) (hpos : 0 < l.slot)
    (hpred : s₀ ≤ l.slot - 1) (hold : l.slot < s + 1)
    (hB : B ∈ ell.frame.tree) (hBr : B.root = l.block) (hXB : ell.frame.Anc X B)
    (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) X ell.frame.F ∨
      (∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → e.msg.slot = s →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∨
      ∃ a < i, ∃ D CV, z ∈ H (tr.time a) ∧ AC.OptimisticLockAt tr.projAC z a s D CV ∧
        Anc (tr.HonestBlocksAt H) X D := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨-, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hz hc
  obtain ⟨a, hai, ellw, D, hza, ha, hD, hBA, ho⟩ :=
    KernelProof.live_lock_selection_origin_at hrun hnc hz hc hl hB hBr
  have hXA := (Anc.mono hsub hXB).trans hBA
  obtain ⟨hW, hWU⟩ := Compose.Growing.frameIn_at hrun hnc hza ha
  have hAD := Anc.mono hWU (AC.viableAncestor_anc hW hD).2
  have hregular (ho : (∃ CV, AC.FastUpdateAt tr.projAC z a l.slot D CV) ∨
      AC.SlowLockAt tr.projAC z a l.slot D) :
      ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → e.msg.slot = s →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
    have ht : tr.time a = sp.ts l.slot + 6 * sp.Δ := by
      rcases ho with ⟨_, _, _, hu, -⟩ | ⟨_, _, hu, -⟩ <;> exact hu.2.2.1
    have hgap : l.slot + 2 ≤ s + 1 :=
      Compose.ts_add_two_le (sp := sp) (by linarith [hrun.time_mono hai.le])
    intro y j e hy hv hs
    obtain ⟨R, hR, hRr, hDR⟩ := (Healing.PU.regular_later_heads_at hframe hrun hnc hsvc hawake hf
      hcatch hnr hwarm hpos hpred hm hgap hmb hza ho hK s (by omega) (by omega)).1 y j e hy hv hs
    exact ⟨R, hR, hRr, (hXA.trans hAD).trans hDR⟩
  rcases ho with hfast | hslow | ⟨CV, hop⟩
  · exact Or.inr (Or.inl (hregular (Or.inl hfast)))
  · exact Or.inr (Or.inl (hregular (Or.inr hslow)))
  by_cases hs : l.slot = s
  · exact Or.inr (Or.inr ⟨a, hai, D, CV, hza, hs ▸ hop, hXA.trans hAD⟩)
  have hts : sp.ts s₀ ≤ sp.ts l.slot := (AC.ts_le_iff sp).2 (by omega)
  obtain ⟨hlo, hhi⟩ := Compose.Growing.optimistic_time_at hrun hop
  rcases Frame.ancestorCandidate_iff.mp
    (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hW hD)).2.1 with hbelow | hAv
  · exact Or.inl (KernelProof.unlocked_image_below_write_root_at hrun hnc hz hai.le ha hc
      hXB hBA hbelow)
  obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
  refine Or.inr (Or.inl fun y j e hy hv hes => ?_)
  obtain ⟨R, hR, hRr, hAR⟩ :=
    (Consensus.Goldilocks.Shadow.PU.Growing.optimistic_later_heads_of_early_witness_at
      hrun hnc hsvc hawake hf hcatch hnr (by linarith) hmb (hframe.mono hts le_rfl) hza hop hAD hza
      hlo hhi ha hQ hvQ (Anc.mono hWU hAQ) hK s (by omega) (by omega)).1 y j e hy hv hes
  exact ⟨R, hR, hRr, hXA.trans hAR⟩

/-- Primed finality and the actual proposal's live lock put its start below the cast head. -/
theorem proposal_start_prefix_at {s₀ s M : Nat}
    {isTop : Prop} {J P : AC.Blk sp.n (List (FG.Att sp.n))} {g ΔF b : Time}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts (s + 1 : Nat) + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hk : 0 < sp.k)
    (hmargin : s₀ + 2 * sp.k ≤ s + 1)
    (hmb : sp.ts (s + 1 : Nat) + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts (s + 1 : Nat) + sp.Δ))
    (hdes : z = proposer (s + 1)) {ip : Nat}
    {ellp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hcp : tr.projAC.CallAt z ip ellp) (hcall : ellp.call = .proposal)
    (hti : tr.time ip = sp.ts (s + 1 : Nat))
    (hpay : (AC.acProposal sp (tr.projAC.state z ip) ellp.frame (tr.time ip)).2 = some (d, pay))
    (hparent : P.parent = some d.head.root)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hPv : P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (hvP : P ∈ ell.frame.viableHeads)
    (haS : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) d.start)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ell.frame.Anc d.start (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
  have hΔ := sp.toParams.hΔ
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have hz' : z ∈ H (tr.time ip) := hrun.antitone (by linarith) hz
  obtain ⟨hPhi, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc.1
  obtain ⟨hPhip, hsubp⟩ := Compose.Growing.frameIn_at hrun hnc hz' hcp
  obtain ⟨hst, _, hw⟩ := Healing.Growing.proposal_walk_end_at hrun hnc hz' hcp hpay
  have hSQ := hw.anc (fun X hX => hX.1) hst
  have hQt : d.head ∈ ellp.frame.tree := Healing.mem_of_anc_right hSQ hst
  have hSv := hes ▸ Healing.Growing.frozen_viable_of_anchor_path_at hrun hnc hy hc (hes ▸ hPv)
    (Anc.mono hsub haS) ((Anc.mono hsubp hSQ).tail ⟨hsubp hQt, hsub hPv.1.1, hparent⟩)
  obtain ⟨hlo, hhi⟩ := Compose.Growing.cast_time_at hrun hnc hy hc
  rw [hes] at hlo hhi
  have hts : sp.ts s₀ ≤ sp.ts s := (AC.ts_le_iff sp).2 (by omega)
  have hstep := AC.ts_succ (sp := sp) s
  have hplo : sp.ts s₀ ≤ tr.time ip := by linarith
  have hphi : tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ := by linarith
  have hroot (hSr : Anc (tr.HonestBlocksAt H) d.start ellp.frame.F) := by
    have hSE := hSr.trans (fcRoot_anc_head_at_cast_at hframe hrun hnc hz' hy hf
      (hphi.trans hmb) (hhi.trans hmb) hplo hphi (by linarith) hhi hcp hc (hes ▸ hPv.1) hvP
      ((Anc.mono hsub haS).trans hSr))
    rw [hes, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hSE
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hsub hSv.1.1 hSE
      (AC.getHead_mem hPhi (fun X hX => hX.1.1) _ _ _ _)
  subst hdes
  rcases actual_proposal_start_live_origin_at hrun hnc (by linarith) (hphi.trans hmb) (by omega)
    (by omega : s₀ + sp.k ≤ s + 1) hz' hcp hcall hti hpay hK with
    he | ⟨l, hl, _, hold, B, hB, hBr, hSB⟩
  · exact hroot (he ▸ .refl)
  have hlive : s + 1 ≤ l.slot + sp.k := by
    have hwf := AC.locksWF_state
      (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg ip)).localRun hrun.vstart hz' ip
    rw [Compose.Growing.projAC_upTo_state hrun le_rfl] at hwf
    exact AC.proposal_slot (tr := tr.projAC) hti ▸ hwf.slot_le_of_live hl
  rcases proposal_lock_prefix_cases_window_at hframe hrun hnc hsvc hawake hf hcatch
    hnr hm hmb hz' hcp hti hl (by omega) (by omega) (by omega) hold hB hBr hSB
    hK with hbelow | hheads | ⟨a, _, D, CV, hza, hop, hSD⟩
  · exact hroot hbelow
  · exact Core.honest_prefix_of_finality_before_at hrun hnc hsvc hawake hcatch hnr
      (hm.trans hts) hmb hheads hy hc hes hSv haS hK
  · exact KernelProof.optimistic_prefix_before_at hrun hnc hsvc hawake hcatch (by linarith)
      hza hy hop hSD hc hes (hhi.trans hmb)
      ((Anc.mono hsub (hPhi.rooted.2 d.start hSv.1.1)).trans hSD) hSv haS hK

end Consensus.Goldilocks.Healing.Growing.Shadow

end
