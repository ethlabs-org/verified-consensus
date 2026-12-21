import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Later
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
/-!
# Prototype 3, measured: one real run-level chain in both trees

"A later update adopts the proposal", stock `later_update_adopts_gt_at` and the later-slot case of
ePBS `update_adopts`, both from `AdoptStep.adopts`, with the repository's own lemmas as input.
-/
open Relation Consensus
open scoped Classical

/-! ## Stock -/
namespace Proto.StockRun
open Consensus.Goldilocks Consensus.Goldilocks.Compose.Growing Proto.Kernel
open Consensus.Goldilocks.AC (ACParams Vote Payload)
open Consensus.Goldilocks.Compose (NoCollRun)
variable {sp : ACParams} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

def tree (h : Coherent (tr.HonestBlocksAt H)) : Kernel.Tree (AC.Blk sp.n (List (FG.Att sp.n))) where
  edge := ParentIn (tr.HonestBlocksAt H)
  uniq := fun ⟨ha, _, h1⟩ ⟨hb, _, h2⟩ => h.1 ha hb (Option.some.inj (h1.symm.trans h2))
  rank := fun B => B.slot
  rank_lt := fun ⟨ha, hb, e⟩ => h.2 _ ha _ hb e

/-- The stock step, from the lemmas that stock already has. -/
theorem step {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hinv : SleepyInvariantUpTo tr H b) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) (hB2 : ∀ d, 0 ≤ d → d ≤ b → 2 * (H d)ᶜ.ncard < sp.n) :
    AdoptStep (tree (honestBlocksAt_coherent hrun hnc)) (Fin sp.n)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload)
      (fun m x => ∃ v j e, HVoteAt tr H v j e ∧ tr.time j ≤ b ∧ e.msg.slot = m ∧
        x ∈ tr.HonestBlocksAt H ∧ x.root = e.msg.head)
      (fun s c => OriginWithin tr H c s b)
      (fun y k m => y ∈ H (tr.time k) ∧ tr.time k ≤ b ∧ ∃ ℓ, AC.UpdateAt tr.projAC y k m ℓ)
      (fun y k => (tr.state y k).fg.F) (fun _ _ => ∅)
      (fun y k P => ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E)
      (fun P => P ∈ tr.HonestBlocksAt H) := by
  have facts := SleepyKernel.stock_facts hrun hnc hB2
  have hU := facts.coherent
  have hΔ := sp.toParams.hΔ
  have pre : ∀ k, ∀ j < k, tr.time j ≤ tr.time k := fun k j h => hrun.time_mono h.le
  have orig : ∀ s c, OriginWithin tr H c s b → c ∈ tr.HonestBlocksAt H ∧
      Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) c := by
    intro s c hc
    refine ⟨SleepyKernel.originWithin_mem hrun hc, ?_⟩
    obtain ⟨x, k, CV, hx, hk, ho⟩ := originWithin_iff.mp hc
    have hf : ∃ ℓ, tr.projAC.CallAt x k ℓ ∧ c ∈ ℓ.frame.tree := by
      rcases ho with ⟨ℓ, hu, hc, -⟩ | ⟨ℓ, A, hc, -, he, -⟩
      · exact ⟨ℓ, hu.1, (AC.deepest_mem hc).1.1⟩
      · exact ⟨ℓ, hc.1, AC.optimisticSelect_mem_tree he⟩
    obtain ⟨ℓ, hc, hPt⟩ := hf
    exact (SleepyKernel.genesis_anc_at facts.store (hrun.time_nonneg k) hk (pre k) hx
      ((SleepyKernel.frame_of_projAC_at hrun hx hc ▸ hPt).1)).2
  refine ⟨?_, ?_, fun _ _ _ _ _ h => h.elim, fun s c hc => (orig s c hc).2,
    fun s c t d hc hd => hinv.origins_compatible c s d t hc hd, ?_⟩
  · rintro y k m P ⟨hy, hb, ℓ, hu⟩ hP hF hx
    obtain ⟨D, hC, hPD⟩ := SleepyKernel.update_confirms_extended_from facts.run facts.calendar
      facts.acRun hU facts.store (hsync.toFrom hrun) hKB hBK hy hu hb (Nat.zero_le _)
      (ts_natCast_nonneg _) (by rw [zero_add]; exact add_nonneg (ts_natCast_nonneg _) (by linarith))
      hF (fun x j e hv hs => by
        obtain ⟨hxj, ℓx, hc, he⟩ := hVoteAt_iff.mp hv
        obtain ⟨⟨Hd, hHd, hr, _⟩, ht⟩ := cast_head_fcRoot_at hrun hnc hxj ⟨hc, he⟩
        have hHU := (frameIn_at hrun hnc hxj hc).2 hHd
        have hut : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
        rw [hs] at ht
        exact ⟨Hd, hHU, hr, hx Hd ⟨x, j, e, hv, by linarith, hs, hHU, hr⟩⟩)
    refine ⟨D, originWithin_iff.2 ⟨y, k, _, hy, hb, Or.inl ⟨ℓ, hu, by
      rw [projAC_state_at hrun hy]; exact hC, rfl⟩⟩, hPD, fun _ => ?_⟩
    obtain ⟨E, hE, hr, hPE⟩ := SleepyKernel.update_adopts_confirmation_at facts.run hy hu hC
      (result_not_vetoed_at hrun hnc hb0 hinv hy hu hb hC) hPD
    exact ⟨E, (frameIn_at hrun hnc hy hu.1).2 hE, hr, hPE⟩
  · rintro y k m ⟨hy, hb, _⟩
    rcases hinv.caches y k _ (hrun.time_nonneg k) (pre k) hb hy with ⟨hr | ⟨C, s, hC, hF⟩, _⟩
    · have hFm := (facts.store.frameOK y k _ (hrun.time_nonneg k) hb (pre k) hy).rooted.1.1
      have hg := SleepyKernel.genesis_anc_at facts.store (hrun.time_nonneg k) hb (pre k) hy hFm
      exact Or.inl (hU.1 ⟨y, k, _, hrun.time_nonneg k, pre k, hy, hFm⟩ hg.1 hr ▸ .refl)
    · exact Or.inr ⟨s, C, hC, hF⟩
  · rintro s c m x hc ⟨v, j, e, hv, hj, hs, hx, hr⟩ hlt
    obtain ⟨Hd, hHd, hr', hA⟩ := hinv.vote_extends c s hc v j e hv hj (hs ▸ hlt)
    exact hU.1 hHd hx (hr'.trans hr.symm) ▸ hA

/-- Stock's `later_update_adopts_gt_at` for an origin `P`. -/
theorem later {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hinv : SleepyInvariantUpTo tr H b) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) (hB2 : ∀ d, 0 ≤ d → d ≤ b → 2 * (H d)ᶜ.ncard < sp.n)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hPo : OriginWithin tr H P s b)
    {y : Fin sp.n} {k m : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k))
    (hsm : s < m) (hu : AC.UpdateAt tr.projAC y k m ℓ) (hb : tr.time k ≤ b) :
    Anc (tr.HonestBlocksAt H) P (tr.state y k).fg.F ∨
      ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E :=
  (step hrun hnc hb0 hsync hinv hKB hBK hB2).adopts (SleepyKernel.originWithin_mem hrun hPo)
    hPo .refl ⟨hy, hb, ℓ, hu⟩ (Or.inl hsm)
end Proto.StockRun

/-! ## ePBS -/
namespace Proto.EpbsRun
open Consensus.EpbsGoldilocks Proto.Kernel
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

def hframe (r : (epbsSystem ep V).Run) (B₀ : Beacon (Fintype.card V)) : Frame (Fintype.card V) :=
  ⟨HonestBlocks r, B₀, ∅⟩

theorem inj (hc : CleanRun r) (B₀ : Beacon (Fintype.card V)) : Proto.Epbs.Inj (hframe r B₀) :=
  fun _ hB _ hC h => honestBlocks_root_inj hc hB hC h

theorem le_iff (hc : CleanRun r) {B₀ : Beacon (Fintype.card V)} (h₀ : B₀ ∈ HonestBlocks r)
    {x y : Node} : (Proto.Epbs.tree (inj hc B₀)).le x y ↔ RunExtends r x y :=
  ⟨fun h => ⟨B₀, h₀, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem step (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    (hline : ∀ (y : V) (i p s : Nat) (x : Node), r.2.point.HonestAt y (evtTime r i) →
      SlottedConfirmation r y i p s x → ∀ a j, EmittedAt r a j → s < a.slot → RunExtends r x a.target)
    {B₀ : Beacon (Fintype.card V)} (h₀ : B₀ ∈ HonestBlocks r) :
    AdoptStep (Proto.Epbs.tree (inj hrun.1 B₀)) V ⟨ep.genesisRoot, .pending⟩
      (fun m x => ∃ a j, EmittedAt r a j ∧ a.slot = m ∧ a.target = x)
      (fun s c => OriginBy r r.2.horizon s c)
      (fun y k m => r.2.events[k]? = some (.tick y (updateTime r m)) ∧
        AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (updateTime r m) ∧
        ∃ u, ReadyRead ep r y u ∧ updateTime r m ≤ u ∧ u < updateTime r m + 4 * r.1.ΔAC)
      (fun y k => ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩)
      (fun y k => {x | ∃ l ∈ (Reads.atCut r y k).node.ac.locks, l.target = x})
      (fun y k b => RunExtends r b (Reads.atCut r y (k + 1)).node.ac.latestConfirmed)
      (fun b => b.status = .pending) := by
  have hv := hrun.1.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have time {y : V} {k : Nat} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
      evtTime r k = d := by simp only [evtTime, Model.Run.cutTime, hk]; rfl
  have cut {y : V} {k m : Nat} {u : Time} (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
      (hy : ReadyRead ep r y u) (hd : updateTime r m ≤ u) :
      HonestCut r y k ∧ r.2.point.HonestAt y (evtTime r k) := by
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    have hh : r.2.point.HonestAt y (evtTime r k) := by
      rw [time hk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hd hf)
    exact ⟨⟨hkl.le, fun hf => hh (r.2.faultyAt_mono
      (hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl) hf)⟩, hh⟩
  have ev {i : Nat} {x : Node} (hi : i ≤ r.2.events.length) (h : EventWithin r i x) :
      ∃ s, OriginBy r r.2.horizon s x := by
    obtain ⟨y, j, p, hj, hy, hc⟩ := h
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp hc
    exact ⟨s, originBy_iff.2 ⟨y, j, p, hj.trans_le hi, hl.cutTime_le_horizon (j + 1) (Nat.succ_le_of_lt (hj.trans_le hi)),
      hy, hs⟩⟩
  have we {s : Nat} {x : Node} (h : OriginBy r r.2.horizon s x) :
      EventWithin r r.2.events.length x := by
    obtain ⟨y, i, p, hi, _, hy, hc⟩ := originBy_iff.1 h
    exact ⟨y, i, p, hi, hy, confirmedEvent_iff_exists_slot.mpr ⟨s, hc⟩⟩
  have anch {i : Nat} {x : Node} (hi : i ≤ r.2.events.length) (h : Anchored r i x) :
      (Proto.Epbs.tree (inj hrun.1 B₀)).le x ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s c, OriginBy r r.2.horizon s c ∧ (Proto.Epbs.tree (inj hrun.1 B₀)).le x c := by
    rcases h with rfl | ⟨c, hc, hx⟩
    · exact Or.inl .refl
    · obtain ⟨s, hs⟩ := ev hi hc; exact Or.inr ⟨s, c, hs, (le_iff hrun.1 h₀).2 hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y k m b ⟨hk, hj, u, hy, hdu, hud⟩ hb hF hheads
    obtain ⟨hcut, hyk⟩ := cut hk hy hdu
    obtain ⟨hT, hR, -, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
    obtain ⟨x, S, hx, hbx, hVotes, hMaj⟩ := reader_batch hrun hsvc hk hy hdu hud hj hb
      ((le_iff hrun.1 h₀).1 hF) fun a ha ham => by
        obtain ⟨j, hE⟩ := honestHead_iff.mp ha
        exact (le_iff hrun.1 h₀).1 (hheads _ ⟨a, j, hE, ham, rfl⟩)
    obtain ⟨c, hc, hxc⟩ := AC.regular_result_above hT hR hx S hVotes hMaj
    obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r hv hk hj hc
    have hhon := frame_honest hv hcut
    have hroot : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        X.root = x.root := by obtain ⟨X, hX, -, hXr, -⟩ := hx; exact ⟨X, hX, hXr⟩
    have hbc : RunExtends r b c := hbx.trans (by
      obtain ⟨X, hX, _⟩ := hroot
      exact ⟨X, hhon X hX, extends_mono (Ψ := ⟨HonestBlocks r, X, ∅⟩) hhon hxc⟩)
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨c, originBy_iff.2 ⟨y, k, p, hkl, hl.cutTime_le_horizon (k + 1) hkl, hyk, hp⟩,
      (le_iff hrun.1 h₀).2 hbc, fun hlock => hbc.trans (hrec fun hveto => ?_)⟩
    have hcΦ := root_of_extends hroot hxc
    exact (AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
      (A := eraseState (Reads.atCut r y k).node.ac) (t := updateTime r m) (hanch c hcΦ)
      fun l hl => AC.live_comparable hR (fun l' hl' _ hr' => (hlock _ ⟨l', hl', rfl⟩).symm.imp
        (fun h => extends_frame_of_run hrun.1 hcut hcΦ hr' ((le_iff hrun.1 h₀).1 h))
        (fun h => extends_frame_of_run hrun.1 hcut hr' hcΦ ((le_iff hrun.1 h₀).1 h))) hl).elim
      hveto.1 hveto.2
  · rintro y k m ⟨hk, _, u, hy, hdu, _⟩
    exact anch (cut hk hy hdu).1.1 (hfr y k (cut hk hy hdu).1).1
  · rintro y k m ⟨hk, _, u, hy, hdu, _⟩ _ ⟨l, hl, rfl⟩
    exact anch (cut hk hy hdu).1.1 (locksAnchored r hrun hsvc hfr y k (cut hk hy hdu).1 l hl)
  · exact fun s c hc => (le_iff hrun.1 h₀).2 (hc.genesis_le hrun hsvc)
  · exact fun s c t d hc hd => (hsafe _ c d le_rfl (we hc) (we hd)).imp
      (le_iff hrun.1 h₀).2 (le_iff hrun.1 h₀).2
  · rintro s c m x hc ⟨a, j, hE, rfl, rfl⟩ hlt
    obtain ⟨y, i, p, _, _, hy, hs⟩ := originBy_iff.1 hc
    exact (le_iff hrun.1 h₀).2 (hline y i p s c hy hs a j hE hlt)
end Proto.EpbsRun
#print axioms Proto.StockRun.later
#print axioms Proto.EpbsRun.step
