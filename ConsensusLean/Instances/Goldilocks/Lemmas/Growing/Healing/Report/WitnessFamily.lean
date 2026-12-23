module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry

public section

/-! # Early witnesses across a frame window

A retained viable head `Q` above `X` supplies viability for propagating `X` through later votes
and proposal heads. The height and top-window justification clauses belong to `Q`, not to `X`.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {hold : Time}

/-- Stock frame-block provenance does not require a no-collision hypothesis. -/
theorem early_frame_source_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt w a ell)
    {t : Time} (ha : tr.time a < t) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ ell.frame.tree) :
    Q.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q Q ∧ tr.time q < t := by
  rcases frame_block_acceptance_at hrun hw hc hQ with hg | ⟨k, hka, hwk, hk⟩
  · exact Or.inl (congrArg Block.root hg)
  obtain ⟨ℓ, hcb, hb, ht⟩ :=
    Consensus.Goldilocks.Growing.LocalRun.accept_next hrun.toLocalRun hwk hk
  have hkt : tr.time (k + 1) < t := ht.trans_lt ((hrun.time_mono hka.le).trans_lt ha)
  exact Or.inr ⟨w, k + 1, ht.symm ▸ hwk, ⟨ℓ, Compose.projAC_callAt.mpr hcb, hb⟩, hkt⟩

end Consensus.Goldilocks.Healing.Growing

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **A window's witness places every honest finalized tip in it below an independently held
descendant** (`FrameWindow.finalized_below_descendant_at` over the shadow run, with the witness
clause on `X` in place of `floor ≤ σ(X).h` and `kindJ → J ⪯ X`). -/
theorem _root_.Consensus.Goldilocks.Generic.FrameWindow.finalized_below_descendant_at
    {lo hi : Time} {M : Nat}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y x z : Fin sp.n} {j i c : Nat}
    (hy : y ∈ H (tr.time j)) (hx : x ∈ H (tr.time i)) (hz : z ∈ H (tr.time c))
    {b : Time} (hf : CertsAgree tr H b) (hjb : tr.time j ≤ b) (hib : tr.time i ≤ b)
    (hjlo : lo ≤ tr.time j) (hjhi : tr.time j ≤ hi)
    {X W : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state z c).fg.tree)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ X.root).h ∧
      (isTop → ((tr.state z c).fg.σ X.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J X))
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F W := by
  have hjt := hrun.time_nonneg j
  have hbefore (a : Nat) : ∀ q < a, tr.time q ≤ tr.time a := fun _ hq => hrun.time_mono hq.le
  have hM := hframe.M_eq y j hy hjlo hjhi
  have htop := hframe.top_iff y j hy hjlo hjhi
  have hr := Compose.Growing.reachable_at hrun hjt hy (hbefore j)
  have hjm := Healing.Store.hj_lt_hmax_of_reachable hr
  by_cases hcase : isTop ∧ ((tr.state z c).fg.σ X.root).h = M - 1
  · obtain ⟨ht, he⟩ := hcase
    have hFJ := (Store.cache_invariants _ _ _ _ hr).2.2.1
    rw [hframe.root_eq y j hy hjlo hjhi ht] at hFJ
    exact (hFJ.mono (Compose.Growing.tree_held_at hjt hy (hbefore j))).trans
      ((hwit.2 ht he).trans hXW)
  -- otherwise `X`, so `W`, is strictly above the justified height of the reading state
  have hit := hrun.time_nonneg i
  have hXt := Growing.mem_of_honest_anc_at hrun hnc hit (hbefore i) hx hXW hW
  have hle := Healing.h_le_of_store_anc (Growing.fg_reachable_at hrun hit (hbefore i) hx)
    (Growing.store_anc_of_honest_anc_at hrun hnc hit (hbefore i) hx hXW hW)
  rw [← Growing.σ_eq_honest_at hrun hnc (hrun.time_nonneg c) (hbefore c) hz hit (hbefore i) hx
    hX hXt] at hle
  refine hf.F_anc_of_hj_lt hrun.toLocalRun (Compose.Growing.honestBlocksAt_coherent hrun hnc)
    hjt hjb (hbefore j) hy hit hib (hbefore i) hx hW (lt_of_lt_of_le ?_ hle)
  have hXM := hwit.1
  by_cases ht : isTop
  · have := htop.2 ht
    have : ((tr.state z c).fg.σ X.root).h ≠ M - 1 := fun h => hcase ⟨ht, h⟩
    omega
  · have := mt htop.1 ht
    omega

/-- **The frame geometry of a held witness at a reader's cut**: for a reader honest at its call
holding a descendant `Q` of `X` with `F ⪯ Q` and `Q` P-U viable in its store, either `X` is below
its finalized tip, or `X` and `Q` are in its frame above `F` with `Q` a P-U viable head. -/
theorem witness_frame_of_held
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQy : Q ∈ (tr.state y i).fg.tree)
    (hFQ : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hv : (tr.state y i).fg.IsViable Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q) :
    Anc (tr.HonestBlocksAt H) X ell.frame.F ∨
      (Anc (tr.HonestBlocksAt H) ell.frame.F X ∧ X ∈ ell.frame.tree ∧
        ell.frame.Anc ell.frame.F X ∧ Q ∈ ell.frame.tree ∧ Q ∈ ell.frame.viableHeads ∧
        ell.frame.Anc X Q) := by
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
  have hframe := Compose.Growing.frame_of_projAC_at hrun hy hc
  have hFs := Growing.store_anc_of_honest_anc_at hrun hnc (hrun.time_nonneg i)
    (fun _ hq => hrun.time_mono hq.le) hy hFQ hQy
  have hQt : Q ∈ ell.frame.tree := by
    rw [hframe, Node.frame_eq, Store.toFrame_tree]
    exact ⟨hQy, hFs⟩
  have hvQ : Q ∈ ell.frame.viableHeads := by
    rw [hframe, Node.frame_eq, Store.toFrame_viableHeads]
    exact ⟨hQy, hFs, hv⟩
  have hFQ' : Anc (tr.HonestBlocksAt H) ell.frame.F Q := by
    simpa only [hframe, Node.frame_eq, Store.toFrame_F] using hFQ
  refine (AC.anc_total hU hXQ hFQ').imp_right fun hFX => ?_
  have hXt := AC.frame_mem_of_between sp hU hΦ hsub hQt hXQ hFX
  exact ⟨hFX, hXt, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hΦ.rooted.1 hFX hXt, hQt,
    hvQ, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hXt hXQ hQt⟩

/-- **A witness of a window**: every honest reader of the window holding `Q` has `F ⪯ Q` and `Q`
P-U viable in its store. Supplied by the P-U window (`windowWitness_of_frameWindow`); the
early-witness family reads only this. -/
structure WindowWitness (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (lo hi : Time) (Q : AC.Blk sp.n (List (FG.Att sp.n))) : Prop where
  held : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
    Q ∈ (tr.state y j).fg.tree →
    Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F Q ∧ (tr.state y j).fg.IsViable Q

/-- Restricting the interval keeps a window witness. -/
theorem WindowWitness.mono {lo hi lo' hi' : Time} {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : WindowWitness tr H lo hi Q) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    WindowWitness tr H lo' hi' Q :=
  ⟨fun y j hy h₁ h₂ => h.held y j hy (hl.trans h₁) (h₂.trans hh)⟩

/-- The P-U witness clause of a held block is a witness of a `Generic.FrameWindow`. -/
theorem windowWitness_of_frameWindow
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))} (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    {b : Time} (hf : CertsAgree tr H b) (hhb : hi ≤ b)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c)) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ (tr.state z c).fg.tree)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ Q.root).h ∧
      (isTop → ((tr.state z c).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q)) :
    WindowWitness tr H lo hi Q := by
  refine ⟨fun y j hy hlo hhi hQy => ?_⟩
  have hwy : M - 1 ≤ ((tr.state y j).fg.σ Q.root).h ∧
      (isTop → ((tr.state y j).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q) := by
    rwa [← Growing.σ_eq_honest_at hrun hnc (hrun.time_nonneg c)
      (fun _ hq => hrun.time_mono hq.le) hz (hrun.time_nonneg j)
      (fun _ hq => hrun.time_mono hq.le) hy hQ hQy]
  refine ⟨hframe.finalized_below_descendant_at hrun hnc hy hy hy hf (hhi.trans hhb)
    (hhi.trans hhb) hlo hhi hQy hwy hQy .refl, (Store.isViable_iff _ _).2 ?_⟩
  have hM := hframe.M_eq y j hy hlo hhi
  have htop := hframe.top_iff y j hy hlo hhi
  have hjm := Healing.Store.hj_lt_hmax_of_reachable (Compose.Growing.reachable_at hrun
    (hrun.time_nonneg j) hy fun _ hq => hrun.time_mono hq.le)
  by_cases hge : M ≤ ((tr.state y j).fg.σ Q.root).h
  · exact Or.inl (by omega)
  have he : ((tr.state y j).fg.σ Q.root).h = M - 1 := by have := hwy.1; omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases ht : isTop
  · rw [hframe.root_eq y j hy hlo hhi ht]
    exact Or.inr (Growing.store_anc_of_honest_anc_at hrun hnc (hrun.time_nonneg j)
      (fun _ hq => hrun.time_mono hq.le) hy (hwy.2 ht he) hQy)
  · have := mt htop.1 ht
    exact Or.inl (by omega)

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {hold : Time}

/-- A window witness propagates its prefix to next-slot votes, with the lock-specific transfer
supplied by the caller. -/
theorem next_votes_of_windowWitness_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (_hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ))
    {s : Nat} {hi : Time} (hm : gbar g ≤ sp.ts s)
    (hnext : sp.ts (s + 1 : Nat) + sp.Δ ≤ hi)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a)) (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hQw : Q ∈ ellw.frame.tree)
    (hW : Healing.WindowWitness tr H (sp.ts s) hi Q)
    (hfin : ∀ y i, y ∈ H (tr.time i) → sp.ts s ≤ tr.time i → tr.time i ≤ hi →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F X →
      AC.ViableAtVote ell e (s + 1) X →
      (∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
        ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg X) →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = s + 1 →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
  intro y i e hy ⟨ell, hc⟩ hs
  have hhi := (Compose.Growing.cast_time_at hrun hnc hy hc).2
  rw [hs] at hhi
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  refine UnanimousStep.next_votes_extend_of_viable_atWith (b := hi) hac ?_ ?_ y i e hy ⟨ell, hc⟩
    (hhi.trans hnext) hs
  · intro y i ell e hy hc hs hhi _
    obtain ⟨hrs, hti⟩ := Compose.Growing.SleepyKernel.honest_vote_restarts_at hac hy hc hs
    have hlo : sp.ts s ≤ tr.time i := by linarith only [hti, sp.toParams.hΔ]
    have hfr := Compose.Growing.frame_of_projAC_at hrun hy hc.1
    have hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q := by
      rw [hfr, Node.frame_eq, Store.toFrame_F]
      exact hfin y i hy hlo hhi
    -- the reader holds `Q` before the freeze, so in its voter tree
    have hQU := (Compose.Growing.frameIn_at hrun hnc hw hcw).2 hQw
    obtain ⟨hQt, hQa⟩ := UnanimousStep.relay_before_freeze_at hrun hnc hsvc hcatch hm hy hc.1
      ((AC.ts_succ s).trans_le hti) hrs hQU
      ((Compose.Growing.frame_anc_accepted_at hrun hnc hw hcw hQw .refl).imp_right
        fun ⟨k, hk, ha⟩ => ⟨w, k, hrun.antitone (hrun.time_mono hk) hw, ha,
          (hrun.time_mono hk).trans_lt hat⟩) hFQ
    have hdom := Compose.Growing.SleepyKernel.accepted_voter_tree_at hac hy hc hs hQU
      (hQa.imp_right fun ⟨k, _, hk⟩ => ⟨k, hk⟩) hFQ
    rw [hfr, Node.frame_eq, Store.toFrame_tree] at hQt
    obtain ⟨hFQy, hvy⟩ := hW.held y i hy hlo hhi hQt.1
    refine (Healing.witness_frame_of_held hrun hnc hy hc.1 hQt.1 hFQy hvy hXQ).imp_right ?_
    rintro ⟨hFX, -, hroot, -, hvQ, hXQf⟩
    have hdomA := AC.voterBlockTree_anc (hac.upTo (hrun.time_nonneg i)).localRun hrun.vstart hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
    rw [hs] at hdomA
    exact ⟨hFX, Or.inl (Frame.mem_viableTree_iff.mpr
      ⟨hdomA Q hdom X hXQf, hroot, Q, hdom, hvQ, hXQf⟩)⟩
  · intro y i ell e hy hc hs hhi hFX hV hearlier
    rw [Compose.Growing.frame_of_projAC_at hrun hy hc.1] at hFX
    exact htransfer y i ell e hy hc hs hhi hFX hV
      fun z k ev hki hz hv hes => hearlier z k hki hz ev hv hes

/-- **The honest batch at a proposal**: when every slot-`m` vote extends a block `X` of the
viable tree of a slot-`(m+1)` proposal call, the proposal's head extends `X`. -/
private theorem proposal_extends_of_votes_at {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {m : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts m) {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (m + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hX : X ∈ ell.frame.viableTree ell.frame.tree) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) X d.head := by
  have hΔ := sp.toParams.hΔ
  have hts := hti.trans (AC.ts_succ m)
  have hgm : gbar g ≤ sp.ts m := by linarith
  have ht0 := hrun.time_nonneg i
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch ht0 hib
  have hac := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo ht0
  have hU := hac.localRun.coherent
  have hcp := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  have hst : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hrun.time_mono hk.le
  have hdp : (AC.acProposal sp ((tr.projAC.upTo (tr.time i)).state y i) ell.frame
      ((tr.projAC.upTo (tr.time i)).time i)).2 = some (d, pay) := by rw [hst]; exact hd
  have hG' : ∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := fun x hx j e hv hs =>
    let ⟨hj, hv⟩ := AC.upTo_voteAt.mp hv
    hG x j e (hrun.antitone hj hx) hv hs
  have hrestart : ∀ x ∈ H (tr.time i), ∀ r,
      ACTrace.RestartAt (tr.projAC.upTo (tr.time i)) x r → tr.time r ≤ gbar g := fun x hx r hr =>
    let ⟨hrd, hr⟩ := ACTrace.upTo_restartAt.mp hr
    hnr x r (hrun.antitone hrd hx) (Compose.projAC_restartAt.mp hr)
  have hhalf := AC.honest_voters_half_before hS hm (show _ ≤ tr.time i by linarith)
    fun x hx r _ hr => by rw [AC.ts_sub_one]; exact (hrestart x hx r hr).trans (by linarith)
  have hhalf' := hhalf.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard
    (t := {x | x ∈ H (tr.time i) ∧ ∃ j e, AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧
      e.msg.slot = m}) fun x ⟨hx, j, e, hv, hs, _⟩ => ⟨hx, j, e, hv, hs⟩))
  refine AC.batch_proposal hac (hS.cs2 m hgm (by linarith)) hhalf' hG' hy hcp
    (fun v hv => hS.hP.1 y hy i m v hv) (AC.proposal_slot hti) hdp
    ⟨Frame.viableTree_subset hX, Or.inl hX⟩ ?_ ?_
  · -- the honest votes of slot `m` reach the proposer
    intro x hx j e hv hs
    obtain ⟨B, hB, hBr, -, hp, -, hb⟩ := AC.late_vote_held_of_frame_before hS hy hcp hm
      (show _ ≤ tr.time i by linarith) le_rfl
      (fun k _ t _ => Compose.ac_deadline_le_of_restarts (a := sp.ts m)
        (fun r _ hr => (hrestart y hy r hr).trans hgm) t)
      (fun r _ hr => (hrestart y hy r hr).trans_lt (by linarith)) hx hv hs
      fun B hB hBr => by
        obtain ⟨W, hW, hWr, hXW⟩ := hG' x hx j e hv hs
        have hBU := RunTrace.honestBlocks_upTo_subset hrun.time_mono (H := H) ht0 hB
        obtain rfl : B = W := hU.1 hBU hW (hBr.trans hWr.symm)
        obtain ⟨hΦ, hsub⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
        exact RunTrace.anc_upTo_of_right hrun.toLocalRun hnc ht0 hB
          (((Frame.mem_viableTree_iff.mp hX).2.1.mono hsub).trans hXW)
    exact AC.heldAtProposal_iff.mpr ⟨Or.inl hp, B, hB, hBr, hBr ▸ hb.trans
      (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))⟩
  · -- a stored lock of slot at least `m` is below an optimistic lock of slot `m`
    refine AC.highLocksCompatible_iff.mpr fun l hl _ hml L hL hLr => ?_
    have hslot := Compose.proposal_locks_slot_of (hrun.upTo ht0) (hnc.upTo _) hy (s := m + 1)
      (i := i) (K := K) (ℓp := ell) (d := d) (pay := pay)
    rw [RunTrace.upTo_projAC] at hslot
    have hlm := hslot hcp hcall hdp hti hS.hP (hS.cs2 (m + 1) (by linarith) hti.ge) l (by
      rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl,
        ← Compose.Growing.projAC_state_at hrun hy, ← hst])
    obtain ⟨O, hLO, a, CV, hopt⟩ := AC.proposal_high_lock hac.localRun hac.vstart hy hti hl hml
      hL hLr
    rw [show l.slot = m by omega] at hopt
    rcases AC.optimisticLock_compatible hac K hS.hP hy hopt (hS.cs2 m hgm (by linarith)) hG'
      with hOX | hXO
    · exact Or.inl (hLO.trans hOX)
    · exact AC.anc_total hU hLO hXO

/-- An early window witness propagates its prefix to later honest calls, from a window witness
and the finalized tips below the witness. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.later_heads_of_windowWitness_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s N : Nat} (hm : gbar g ≤ sp.ts s) (hmb : sp.ts N + sp.Δ ≤ b)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a)) (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hQw : Q ∈ ellw.frame.tree)
    (hW : Healing.WindowWitness tr H (sp.ts s) (sp.ts N + sp.Δ) Q)
    (hfin : ∀ y i, y ∈ H (tr.time i) → sp.ts s ≤ tr.time i → tr.time i ≤ sp.ts N + sp.Δ →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) X d.head) := by
  have hΔ := sp.toParams.hΔ
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hstep := AC.ts_succ s (sp := sp)
  have hwarm {m : Nat} (hsm : s + 1 ≤ m) : gbar g + 4 * sp.Δ ≤ sp.ts m := by
    linarith only [hm, hts hsm, hstep]
  have hvotes : ∀ r, s + 1 ≤ r → r ≤ N → ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ m hsm ih =>
      intro hmN
      have hprior := ih (by omega)
      have hmb' : sp.ts (m + 1 : Nat) + sp.Δ ≤ sp.ts N + sp.Δ := by linarith only [hts hmN]
      have hsm' := hts (show s ≤ m by omega)
      have hgm : gbar g ≤ sp.ts m := hm.trans hsm'
      refine next_votes_of_windowWitness_at hrun hnc hsvc hawake hcatch hgm le_rfl hw
        (by linarith only [hat, hsm']) hcw hQw (hW.mono hsm' hmb')
        (fun y i hy hlo hhi => hfin y i hy (hsm'.trans hlo) (hhi.trans hmb')) hXQ ?_
      -- the honest batch of slot `m` transfers `X` to each slot-`(m+1)` vote
      intro y i ell e hy hc hs hhi hFX hV hearlier
      have h0 := hrun.time_nonneg i
      have hib := hhi.trans (hmb'.trans hmb)
      have hlo := (Compose.Growing.cast_time_at hrun hnc hy hc).1
      have hslot := (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1.symm.trans hs
      rw [hs, AC.ts_succ] at hlo
      rw [← Compose.Growing.frame_of_projAC_at hrun hy hc.1] at hFX
      refine UnanimousStep.next_vote_of_batch_atWith
        (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
        (KernelProof.service_syncACAt hrun hsvc le_rfl)
        (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
          KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
        (fun x j e hx hv _ => hprior x j e hx hv) hgm hK.facts.hP
        (hK.facts.committeeTAt hrun hnc) hK.facts.hsize hy hc hs hib ?_
        (KernelProof.faultBoundK_of_service_at hK hrun hawake hnr hgm (by linarith) h0
          (by rw [hslot]; simpa using hgm) hib)
        (hK.cs2 (m + 1) (by linarith [AC.ts_succ (sp := sp) m])
          (by linarith [AC.ts_succ (sp := sp) m]) _ h0 hib) hFX hV
        (fun z k hki hz ev hv hes => hearlier z k ev hki hz hv hes)
      intro x ⟨hxK, hx⟩
      obtain ⟨j, e', hv, hj, htj⟩ := AC.honest_votes_in_slot_before
        (hK.healthy_base_before_at hrun hnc hsvc hawake hcatch h0 hib) (hwarm hsm) (by linarith)
        (fun z hz r _ hr => by
          obtain ⟨hrd, hr⟩ := ACTrace.upTo_restartAt.mp hr
          rw [AC.ts_sub_one]
          exact (hnr z r (hrun.antitone hrd hz) (Compose.projAC_restartAt.mp hr)).trans
            (by linarith only [hwarm hsm])) x hx hxK
      exact ⟨j, e', (AC.upTo_voteAt.mp hv).2, hj, htj⟩
  refine fun r hr hrN => ⟨hvotes r hr hrN, fun hsr y i ell hy hc hcall hti d pay hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hsm := hts (show s + 1 ≤ m by omega)
  have htm := hti.trans (AC.ts_succ m)
  have hlo : sp.ts s ≤ tr.time i := by linarith
  have hhi : tr.time i ≤ sp.ts N + sp.Δ := by linarith [hts hrN]
  have hfr := Compose.Growing.frame_of_projAC_at hrun hy hc
  -- the proposer holds the witness, so `X` is in its viable tree or below its finalized block
  have hQt := frame_relay_before_at hrun hnc hsvc hcatch hw hy
    (fun r hr => hnr _ r (hrun.antitone (hrun.time_mono hr) hy)) hcw hc hQw (by linarith)
    (by linarith) (by rw [hfr, Node.frame_eq, Store.toFrame_F]; exact hfin y i hy hlo hhi)
  rw [hfr, Node.frame_eq, Store.toFrame_tree] at hQt
  obtain ⟨hFQ, hvQ⟩ := hW.held y i hy hlo hhi hQt.1
  rcases Healing.witness_frame_of_held hrun hnc hy hc hQt.1 hFQ hvQ hXQ with
    hXF | ⟨-, hXt, hroot, hQ, hvQ, hXQf⟩
  · exact hXF.trans (UnanimousStep.proposal_extends_finalized_at hrun hnc hy hc hd)
  · exact proposal_extends_of_votes_at hrun hnc hsvc hawake hcatch hnr (hwarm (by omega))
      (hvotes m (by omega) (by omega)) hy (hhi.trans hmb) hc hcall hti hd
      (Frame.mem_viableTree_iff.mpr ⟨hXt, hroot, Q, hQ, hvQ, hXQf⟩) hK

end Consensus.Goldilocks.Healing.Growing

end
