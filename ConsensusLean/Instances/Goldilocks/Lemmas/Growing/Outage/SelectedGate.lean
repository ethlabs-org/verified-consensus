module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedRegimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage gate results

Receiver service delivers the extending majority before the update's early
cutoff. The native AC confirmation rule then returns an extending result.
-/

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

/-- The validators of slot-`s` committee votes, each cast by its validator if honest at `d`, are
extending casters or opponents of the committee. -/
private theorem voters_cover {P : Set (Vote sp.n)} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {s : Nat} {d : Time} (hP : ∀ v ∈ P, v.val ∈ D.K.committee s ∧
      (v.val ∈ H d → v.slot = s ∧ ∃ j e, HVoteAt tr H v.val j e ∧ e.msg = v)) :
    AC.voters P ⊆ ExtendingCastersAt tr H B s d ∪
      (D.K.committee s ∩ OpponentsAt tr H B s d) := by
  rintro w ⟨v, hv, rfl⟩
  obtain ⟨hvK, hcast⟩ := hP v hv
  by_cases hw : v.val ∈ H d
  · obtain ⟨hs, j, e, hve, rfl⟩ := hcast hw
    by_cases hext : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B
    · exact Or.inl (extendingCastersAt_iff.mpr ⟨hw, j, e, hve, hs, hext⟩)
    · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inr ⟨hw, j, e, hve, hs, hext⟩)⟩
  · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inl hw)⟩

/-- A restored update with an extending majority returns only extending results. -/
theorem gate_result_extends_at_with
    {g : Time} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hg : g ≤ sp.ts s + sp.Δ) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hmaj : ExtendingMajorityAt tr H D.K B s (tr.time c))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    (∃ C CV, AC.ResultAt tr.projAC y c s C CV) ∧
      ∀ C CV, AC.ResultAt tr.projAC y c s C CV → Anc (tr.HonestBlocksAt H) B C := by
  have hm := D.hrun.time_mono
  have hc0 := D.hrun.time_nonneg c
  have hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s := fun k hk hrk =>
    Compose.update_restarts (D.acRun.upTo hc0).localRun hy ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩)
      k hk (ACTrace.upTo_restartAt.mpr ⟨hm hk, hrk⟩)
  have hct : sp.ts s + 2 * sp.Δ ≤ tr.time c := by
    linarith [sp.toParams.hΔ, show tr.time c = sp.ts s + 6 * sp.Δ from hu.2.2.1]
  obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hy hu.1
  set A := tr.projAC.state y c
  -- every extending vote is pooled and resolved early at the update
  have hdel : ∀ x ∈ ExtendingCastersAt tr H B s (tr.time c), ∃ v ∈ A.pool s, v.val = x ∧
      v.slot = s ∧ AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ) ∧
      ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head ∧ Anc (tr.HonestBlocksAt H) B Hd := by
    intro x hxE
    obtain ⟨hx, k, e, hv, hes, Hd, hHd, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
    obtain ⟨hvp, hHdt, hrs⟩ := vote_held_before_early_at_with D hy hS hu.1 hct hg hres hv hx hes
      hHd hHdr (hFB.trans hBHd)
    obtain ⟨hxk, ℓv, hc⟩ := hVoteAt_iff.mp hv
    exact ⟨e.msg, hvp, (SleepyKernel.castAt_spec_at D.hrun D.acRun hxk hc).1, hes, hrs,
      Hd, hHdt, hHdr, hBHd⟩
  have hBt : B ∈ ℓ.frame.tree := by
    obtain ⟨x, hxE⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.zero_lt_of_lt (extendingMajorityAt_iff.mp hmaj)).ne'
    obtain ⟨v, -, -, -, -, Hd, hHdt, -, hBHd⟩ := hdel x hxE
    exact AC.frame_mem_of_between sp D.coherent hΦ hΦU hHdt hBHd hFB
  have hsupp : ExtendingCastersAt tr H B s (tr.time c) ⊆ AC.supporters ℓ.frame
      ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
        AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩ s B := by
    intro x hxE
    obtain ⟨v, hvp, hval, hvs, hrs, Hd, hHdt, hHdr, hBHd⟩ := hdel x hxE
    exact ⟨honest_pool_not_equivocator_of_acRun D.acRun hc0 hy (fun _ hk => hm hk.le) s
        (extendingCastersAt_iff.mp hxE).1, v, ⟨hvp, hrs⟩, hval, by exact_mod_cast hvs,
      Hd, hHdt, hHdr, ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt hBHd hHdt⟩
  have hvot := voters_cover D (P := {v | v ∈ A.pool s}) (B := B) (d := tr.time c) fun v hv =>
    ⟨D.facts.hP.1 _ y hy c (fun k hk => hm hk.le) s v hv, fun hw => by
      obtain ⟨j, -, h⟩ := SleepyKernel.pool_vote_at D.hrun D.acRun hy hv hw
      exact ⟨SleepyKernel.state_pool_slot_at D.hrun D.acRun hy s _ hv, j, h⟩⟩
  obtain ⟨C, hC, hBC, _⟩ := getConfirmation_extends_of_majority hΦ hBt (hΦ.rooted.2 B hBt)
    (majority_of_voter_cover hvot hsupp (extendingMajorityAt_iff.mp hmaj))
  refine ⟨⟨C, _, ℓ, hu, hC, rfl⟩, ?_⟩
  rintro X CV ⟨ℓ', hu', hX, _⟩
  obtain rfl : ℓ' = ℓ := Option.some.inj (hu'.1.2.symm.trans hu.1.2)
  obtain rfl : X = C := Option.some.inj (hX.symm.trans hC)
  exact hBC.mono hΦU

/-- Delivered extending votes form a strict majority in the selected reader's latest view. -/
theorem read_majority_of_extending_at_with
    {w : Fin sp.n} {i : Nat} {d : Time} (hd : 0 ≤ d) (hdh : d ≤ horizon) (hw : w ∈ H d)
    (hi : ∀ k < i, tr.time k ≤ d) {t : Time} {B : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs : (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 = s)
    (hmaj : ExtendingMajorityAt tr H D.K B s d) (hBt : B ∈ (Node.frame (tr.state w i)).tree)
    (hdeliv : ∀ x k e, HVoteAt tr H x k e → x ∈ H d → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B →
      e.msg ∈ (tr.state w i).ac.pool s ∧
      ∃ Hd ∈ (Node.frame (tr.state w i)).tree, Hd.root = e.msg.head ∧
        (tr.state w i).ac.blockStamp Hd.root < ⊤) :
    (AC.voters (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1.votes).ncard <
      2 * (AC.supporters (Node.frame (tr.state w i))
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 B).ncard := by
  have hr := D.acRun.upTo hd
  have hst := selected_ac_state_by D hd hi hw
  have hst' : tr.projAC.state w i = (tr.state w i).ac :=
    (Trace.upTo_state tr.projAC w hi).symm.trans hst
  have hΦ := D.geometry.frameOK w i d hd hdh hi hw
  have hΦU : (Node.frame (tr.state w i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨w, i, d, hd, hi, hw, hX.1⟩
  set A := (tr.state w i).ac
  set Φ := Node.frame (tr.state w i)
  set LV := AC.latestView sp A Φ t
  have hL : (s : Int) = LV.2 := hs.symm
  have hpool : ∀ u ∈ LV.1.votes, u ∈ A.pool s := fun u hu => ((latestView_mem hL u).1.1 hu).1
  have hsupp : ExtendingCastersAt tr H B s d ⊆ AC.supporters Φ LV.1 LV.2 B := by
    intro x hxE
    obtain ⟨hx, k, e, hv, hes, Hd, hHdU, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
    obtain ⟨hvp, Hd', hHd't, hHd'r, hbst⟩ := hdeliv x k e hv hx hes ⟨Hd, hHdU, hHdr, hBHd⟩
    obtain rfl : Hd' = Hd := D.coherent.1 (hΦU hHd't) hHdU (hHd'r.trans hHdr.symm)
    obtain ⟨hxk, ℓv, hc⟩ := hVoteAt_iff.mp hv
    obtain ⟨Hd₂, hHd₂, hHd₂r, hHd₂s⟩ := AC.honest_head
      (D.acRun.upTo (D.hrun.time_nonneg k)) hxk (AC.upTo_voteAt.mpr ⟨le_rfl, ℓv, hc⟩)
    obtain rfl : Hd₂ = Hd' := D.coherent.1 hHd₂ hHdU (hHd₂r.trans hHdr.symm)
    have hvst : A.voteStamp e.msg < ⊤ := by
      have h : e.msg ∈ ((tr.projAC.upTo d).state w i).pool e.msg.slot := by rwa [hst, hes]
      rcases AC.pool_origin hr.localRun hr.vstart hw i e.msg h with
        ⟨k', _, _, hstamp, _⟩ | ⟨k', _, _, _, _, hstamp, _⟩ <;>
        rw [hst] at hstamp <;> rw [hstamp] <;>
        exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    have hres : AC.resolutionTime A Φ e.msg < ⊤ :=
      (AC.resolutionTime_lt_iff hΦ).mpr ⟨⟨Hd₂, hHd't, hHdr, hHd₂s⟩, hvst, hHdr ▸ hbst⟩
    refine ⟨?_, e.msg, (latestView_mem hL e.msg).2.mpr ⟨⟨hvp, hvst⟩, hres⟩,
      (SleepyKernel.castAt_spec_at D.hrun D.acRun hxk hc).1, by rw [← hL, hes], Hd₂, hHd't, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt hBHd hHd't⟩
    rintro ⟨a, ha, b, hb, h⟩
    exact honest_pool_not_equivocator_of_acRun D.acRun hd hw hi s hx
      (hst' ▸ ⟨a, hpool a ha, b, hpool b hb, h⟩)
  have hvot := voters_cover D (P := LV.1.votes) (B := B) (d := d) fun v hv => by
    refine ⟨D.facts.hP.1 d w hw i hi s v (hst' ▸ hpool v hv), fun hu => ?_⟩
    have hvp : v ∈ ((tr.projAC.upTo d).state w i).pool s := hst ▸ hpool v hv
    obtain ⟨j, hj, e, he, hev⟩ := hr.honest.pool_vote w hw i s v hvp hu
    obtain ⟨hjd, he⟩ := AC.upTo_voteAt.mp he
    exact ⟨AC.state_pool_slot sp hr.localRun hr.vstart hw i s v hvp, j, e,
      hVoteAt_iff.mpr ⟨D.hrun.antitone hjd hu, he⟩, hev⟩
  exact majority_of_voter_cover hvot hsupp (extendingMajorityAt_iff.mp hmaj)

end Consensus.Goldilocks.Compose.Growing

end
