module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameWitness
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen witnesses at a bounded held observation

The source supplier refers to actual held rows and their named entries in the
historical block universe. The native execution derives it from signed rows.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical

open AC (ACParams Payload)

theorem held_frozen_witnesses_of_rows
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (GoodRow : FG.Att sp.n → Prop)
    (cacheRows : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, GoodRow a ∧ a.T = X.root)
    {G : (goldilocksNode sp).Blk → Prop}
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        GoodRow a ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      GoodRow a →
      ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D, G D ∧ Anc (tr.HonestBlocksAt H) E D)
    {B : (goldilocksNode sp).Blk}
    (gen : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hGB : ∀ D, G D → Compatible (tr.HonestBlocksAt H) D B)
    {T : Set (goldilocksNode sp).Blk} (hT : T ⊆ (Node.frame (tr.state y i)).tree)
    (hTa : ∀ W ∈ T, ∀ X, (Node.frame (tr.state y i)).Anc X W → X ∈ T)
    (hGW : ∀ D, G D → Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F D →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) D W)
    (hw : Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F B →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) B W) :
    B ∈ (Node.frame (tr.state y i)).viableTree T ∨
      Anc (tr.HonestBlocksAt H) B (Node.frame (tr.state y i)).F := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have cache := facts.store.cache y i t ht htb hi hy
  have chain := facts.store.chain y i t ht htb hi hy
  have height := facts.store.height y i t ht htb hi hy
  have lift := facts.store.lift_anc y i t ht htb hi hy
  have total : ∀ {E D}, G D → Anc (tr.HonestBlocksAt H) E D →
      Compatible (tr.HonestBlocksAt H) E B := fun hD hED =>
    (hGB _ hD).elim (fun h => Or.inl (hED.trans h)) (Anc.total facts.coherent hED)
  have jsource : ¬ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J B →
      ∃ D, G D ∧ Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J D := by
    intro hn
    rcases cacheRows (tr.state y i).fg.J (by simp) with hg | ⟨Z, hZ, a, ha, hs, haT⟩
    · exact absurd (facts.coherent.1 (sub cache.2.1)
        (sub (facts.store.genesis y i t ht htb hi hy).1) hg ▸ gen) hn
    · exact sources Z hZ a ha hs _ cache.2.1 haT.symm
  refine viable_of_frozen_witnesses facts.coherent _
    (facts.store.frameOK y i t ht htb hi hy) sub (fun _ _ h => (height _ _ h).1)
    lift cache.2.1 cache.2.2.1 (facts.store.hj_lt_hmax y i t ht htb hi hy) ?_
    (fun _ => jsource) ?_ ?_ hT hTa hGW hw
  · by_cases hJ : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J B
    · exact Or.inl hJ
    · obtain ⟨D, hD, hJD⟩ := jsource hJ
      exact total hD hJD
  · intro htop
    rcases facts.store.J_self_entry y i t ht htb hi hy with ⟨_, hz⟩ | ⟨hh, _⟩
    · exact Or.inl (by have := (chain _ cache.2.1).1; omega)
    · exact Or.inr ⟨by omega, Or.inr .refl⟩
  · intro hBt
    refine or_iff_not_imp_left.2 fun hle => ?_
    obtain ⟨W, hW, hWh⟩ := cache.2.2.2.2.2.1
    obtain ⟨E, hE, hEW, hEh, hET⟩ := facts.store.entry_at_height y i t ht htb hi hy W hW
      ((tr.state y i).fg.hmax - 1) (by have := (chain B hBt).1; omega) (by omega)
    obtain ⟨Z, hZ, a, ha, hav, haT⟩ := rows E hE W hW hEW (by omega)
    obtain ⟨D, hD, hED⟩ := sources Z hZ a ha hav E hE (haT.trans hET).symm
    refine ⟨D, E, hD, hE, lift _ _ ((total hD hED).resolve_left fun h => ?_) hE, hEh, hED⟩
    have := (height E B (lift E B h hBt)).1
    omega

theorem vote_frame_of_rows
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b ΔF : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hsync : SleepyServiceBefore tr H ΔF b) (hBK : CommitteeBoundsFrom tr H K 0 b)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    (GoodRow : FG.Att sp.n → Prop)
    (cacheRows : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set _),
      X.root = sp.genesisRoot ∨ ∃ Z ∈ (tr.state y i).fg.tree,
        ∃ a ∈ Z.fgPayload, GoodRow a ∧ a.T = X.root)
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        GoodRow a ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      GoodRow a →
      ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) E D ∧
        (D.root = sp.genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C))
    {B : (goldilocksNode sp).Blk}
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have ht := facts.run.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ h => facts.run.time_mono h.le
  have hfr := frame_of_projAC_at facts.run hy hc.1
  have hG := genesis_anc_at facts.store ht hib hi hy (facts.store.cache y i _ ht hib hi hy).1
  -- the witness of a block that an honest vote of a slot at most `s` extends
  have frozen : ∀ {x k e' Z}, HVoteAt tr H x k e' → e'.msg.slot ≤ s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z →
      Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F Z →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint (Node.frame (tr.state y i)) (s + 1),
        Anc (tr.HonestBlocksAt H) Z W := fun hv hs' hZ hF => hfr ▸
    honest_head_frozen_at facts.run facts.pairing facts.acRun facts.coherent hsync hy hc hs hib hv
      hs' hZ (hfr.symm ▸ hF)
  obtain ⟨x, k, e', hv, hes, hext⟩ := hw
  have hTa := AC.voterBlockTree_anc (facts.acRun.upTo ht).localRun
    facts.acRun.vstart hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
  rw [hs, hfr] at hTa
  rw [hfr]
  have gen : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B := by
    obtain ⟨hx, ℓ', hc'⟩ := hVoteAt_iff.1 hv
    obtain ⟨⟨Hd, hHd, hHdr, _⟩, hkt⟩ := cast_head_fcRoot_at facts.run facts.acRun hx hc'
    obtain ⟨Hd', hHd', hHdr', hBHd⟩ := hext
    obtain rfl : Hd' = Hd := facts.coherent.1 hHd'
      ((frameIn_at facts.run facts.acRun hx hc'.1).2 hHd) (hHdr'.trans hHdr.symm)
    have hkb : tr.time k ≤ b := by
      rw [hes] at hkt
      linarith [(honest_vote_restarts_at facts.acRun hy hc hs).2, sp.toParams.hΔ]
    have hk := facts.run.time_nonneg k
    have hk' : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => facts.run.time_mono hq.le
    rw [frame_of_projAC_at facts.run hx hc'.1] at hHd
    have hanc := facts.store.lift_anc x k _ hk hkb hk' hx B Hd' hBHd hHd.1
    refine (genesis_anc_at facts.store hk hkb hk' hx ?_).2
    by_cases he : B = Hd'
    · exact he ▸ hHd.1
    · exact (Anc.mem hanc he).1
  refine held_frozen_witnesses_of_rows facts ht hib hi hy GoodRow cacheRows rows
    (G := fun D => D = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∨
      ∃ C j, OriginWithin tr H C j b ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C) ?_ gen ?_
    (fun _ h => h.1) hTa ?_ (frozen hv hes.le hext)
  · intro Z hZ a ha hav E hE hr
    obtain ⟨D, hDU, hED, hD⟩ := sources Z hZ a ha hav E hE hr
    exact ⟨D, hD.imp (facts.coherent.1 hDU hG.1) fun ⟨C, j, hC, hj, hDC⟩ =>
      ⟨C, j, hC.within (fun q hq => (hi q hq).trans hib), hj, hDC⟩, hED⟩
  · rintro D (rfl | ⟨C, j, hC, hj, hDC⟩)
    · exact Or.inl gen
    · exact (hBc C j hC hj).elim (Anc.total facts.coherent hDC) fun h => Or.inl (hDC.trans h)
  · rintro D (rfl | ⟨C, j, hC, hj, hDC⟩) hFD
    · obtain ⟨W, hW, hBW⟩ := frozen hv hes.le hext (hFD.trans gen)
      exact ⟨W, hW, gen.trans hBW⟩
    · obtain ⟨z, q, ev, hv', _, hs', W, hW, hr, hCW⟩ := honest_supporter_at facts.run
        facts.calendar facts.acRun hKB (hsync.toFrom_with facts.run) hBK (Nat.zero_le _)
        (by have := sp.toParams.hΔ; simp only [ACParams.ts]; positivity) hC
      exact frozen hv' (hs'.trans_le hj) ⟨W, hW, hr, hDC.trans hCW⟩ hFD

end Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical
end
