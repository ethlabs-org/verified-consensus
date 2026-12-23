module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReaderGate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedGate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Served
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)
open Obligations

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

omit D in
/-- Compatibility of two blocks of a frame comes down from a coherent universe into it. -/
private theorem compatible_tree {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    (hΦ : FrameOK Φ) (hU : Coherent (tr.HonestBlocksAt H))
    (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H) {X Y}
    (hX : X ∈ Φ.tree) (hY : Y ∈ Φ.tree)
    (h : Compatible (tr.HonestBlocksAt H) X Y) : Compatible Φ.tree X Y :=
  h.imp (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hX h hY)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hY h hX)

/-- The selected reader bridge consumes the invariant and restored-vote result
as intermediate conclusions, without adding primitive outage premises. -/
theorem outage_reader_bridge_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i)
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {y : Fin sp.n} {j : Nat} {t : Time} (hy : y ∈ H t) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (G : OutageReaderGate tr H D.b₁ y j t)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) := by
  have hU := D.coherent
  have hΔ := sp.toParams.hΔ
  set st := tr.state y j
  have hjt : ∀ k < j, tr.time k ≤ t := G.read.1.1
  have hΦ := D.geometry.frameOK y j t ht0 hth hjt hy
  have hΦU : (Node.frame st).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, j, t, ht0, hjt, hy, hX.1⟩
  have lift := D.geometry.lift_anc y j t ht0 hth hjt hy
  have hbefore : ∀ c, tr.time c ≤ t → c < j := fun c hc => lt_of_not_ge fun h =>
    (G.read.2.trans_le ((D.hrun.time_mono h).trans hc)).false
  have hGt : tr.time G.cut = sp.ts G.slot + 6 * sp.Δ := G.update.2.2.1
  have hGtt : tr.time G.cut ≤ t := hGt ▸ G.gate_le
  have hyG := D.hrun.antitone hGtt hy
  have hrs := D.hr.2 G.slot G.restored
  have hFG := SleepyKernel.frame_of_projAC_at D.hrun hyG G.update.1
  obtain ⟨hfc, hviab⟩ := reader_frame_by_with D hinv ht0 hth hjt hy t hB
  refine (exposed_prefix_preserved_of_record_head hU hΦ hΦU).2 ?_
  by_cases hA : Anc (tr.HonestBlocksAt H) B st.fg.F
  · refine ⟨?_, anc_acHead_of_current_certificate hΦ hΦU (Or.inl hA)⟩
    have hR : (AC.lookup (Node.frame st) st.ac.latestConfirmed).getD (Node.frame st).F ∈
        (Node.frame st).tree := by
      cases he : AC.lookup (Node.frame st) st.ac.latestConfirmed with
      | none => exact hΦ.rooted.1
      | some E => exact (AC.lookup_eq_some he).1
    exact hA.trans ((hΦ.rooted.2 _ hR).mono hΦU)
  have hFt := hfc.resolve_right hA
  -- the gate's frame floor is below `B`
  have hFGB : Anc (tr.HonestBlocksAt H) G.label.frame.F B := by
    rw [hFG]
    exact (D.geometry.F_mono y j t ht0 hth hjt hy G.cut G.cut_lt.le).trans hFt
  constructor
  · by_cases hE : ∃ c ell, AC.UpdateAt tr.projAC y c D.r ell
    · obtain ⟨c, ell, hu⟩ := hE
      have hct : tr.time c ≤ t := by
        linarith [G.gate_le, ts_le_ts (sp := sp) hrs,
          show tr.time c = sp.ts D.r + 6 * sp.Δ from hu.2.2.1]
      exact hB.trans (record_above_of_update_r_by_with D hS hinv
        (D.hrun.antitone hct hy) hu (hbefore c hct) ht0 hth hjt hy)
    have hrs := lt_of_le_of_ne hrs fun h => hE ⟨G.cut, G.label, h ▸ G.update⟩
    obtain ⟨⟨C, CV, hR⟩, hresult⟩ := gate_result_extends_at_with D hyG (hS y)
      G.update G.restored (extending_majority_after_r_at_with D hall hrs
        (by rw [hGt]; linarith) hGt.le (hBK _ hGtt)) (hFGB.trans hB)
    exact hB.trans (record_above_from_at_with D hinv G.update hR hrs.le
      (hresult C CV hR) (hbefore G.cut hGtt) ht0 hth hjt hy)
  · have hts := AC.ts_succ (sp := sp) G.slot
    have hmaj := (extending_majority_after_r_at_with D hall (Nat.lt_succ_of_le hrs) (d := t)
      (by linarith [G.gate_le]) (by linarith [G.lt_next]) (hBK _ le_rfl)).anti hB
    have hGj := G.cut_lt.le
    have hres : ∀ k ≤ G.cut, tr.projAC.RestartAt y k →
        tr.time k ≤ sp.ts (G.slot + 1 : Nat) := fun k hk hrk => by
      linarith [G.restarts k hrk ((D.hrun.time_mono hk).trans hGtt)]
    have hr := (D.acRun.upTo ht0).localRun
    have hstp : ∀ m ≤ j, (tr.projAC.upTo t).state y m = tr.projAC.state y m :=
      fun m hm => Trace.upTo_state _ y fun k hk => hjt k (by omega)
    have hstj : tr.projAC.state y j = st.ac :=
      Generic.selected_ac_state_at D.hrun.toLocalRun ht0 hjt hy
    have hnr : ∀ k, G.cut ≤ k → k < j → ¬ ACTrace.RestartAt (tr.projAC.upTo t) y k :=
      fun k hk hkj hrk => by
        linarith [G.restarts k (ACTrace.upTo_restartAt.mp hrk).2 (hjt k hkj),
          D.hrun.time_mono hk]
    have hdeliv : ∀ x k e, HVoteAt tr H x k e → x ∈ H t → e.msg.slot = G.slot + 1 →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B →
        e.msg ∈ st.ac.pool (G.slot + 1) ∧ ∃ Hd ∈ (Node.frame st).tree,
          Hd.root = e.msg.head ∧ st.ac.blockStamp Hd.root < ⊤ := by
      rintro x k e hv hxt hes ⟨Hd, hHdU, hHdr, hBHd⟩
      obtain ⟨hpool, hHdt, hrt⟩ := vote_held_before_early_at_with D hyG (hS y)
        G.update.1 (by linarith) (by linarith [G.restored]) hres hv (D.hrun.antitone hGtt hxt) hes
        hHdU hHdr (hFGB.trans hBHd)
      have hbst : (tr.projAC.state y G.cut).blockStamp Hd.root < ⊤ := by
        rw [hHdr]
        exact (AC.resolutionTime_elim hrt).2.2.2.trans
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      rw [← hstj, ← hstp j le_rfl]
      rw [← hstp G.cut hGj] at hpool hbst
      rw [hFG] at hHdt
      have hheld := D.geometry.tree_mono y j t ht0 hth hjt hy G.cut hGj hHdt.1
      exact ⟨AC.pool_mono hr hy hGj hnr _ hpool, Hd, ⟨hheld, lift _ Hd (hFt.trans hBHd) hheld⟩,
        hHdr, Compose.blockStamp_finite hr hy hGj hnr hbst⟩
    have hBtree : B ∈ (Node.frame st).tree := by
      obtain ⟨x, hxE⟩ := Set.nonempty_of_ncard_ne_zero
        (Nat.zero_lt_of_lt (extendingMajorityAt_iff.mp hmaj)).ne'
      obtain ⟨hx, k, e, hv, hes, hext⟩ := extendingCastersAt_iff.mp hxE
      obtain ⟨_, Hd', hHd't, hHd'r, _⟩ := hdeliv x k e hv hx hes hext
      obtain ⟨Hd, hHdU, hHdr, hBHd⟩ := hext
      obtain rfl : Hd' = Hd := hU.1 (hΦU hHd't) hHdU (hHd'r.trans hHdr.symm)
      exact AC.frame_mem_of_between sp hU hΦ hΦU hHd't hBHd hFt
    have hanchor : Compatible (Node.frame st).tree (AC.getAnchor sp st.ac (Node.frame st) t) B :=
      Compose.anchor_compatible_of_live_candidates hΦ fun X hX => by
        rcases hX with hX | rfl
        · exact compatible_tree hΦ hU hΦU hX.1 hBtree
            ((hinv j).liveLockBlocks_compatible_with le_rfl ht0 hth hjt hy t hB X hX)
        · exact compatible_tree hΦ hU hΦU hΦ.rooted.1 hBtree hfc
    exact anc_acHead_of_current_certificate hΦ hΦU (Or.inr ⟨hBtree, hanchor,
      (hviab hBtree).imp_right fun h =>
        ⟨h, read_majority_of_extending_at_with D ht0 hth hy hjt G.view hmaj hBtree hdeliv⟩⟩)

/-- Protection at a bounded strict read, conditional on the separate induction
and restored-vote conclusions that the outage proof discharges. -/
theorem outage_lock_protected_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i)
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {b c t : Time} (hc : Regimes.catchUp sp ≤ c) (hrec : D.b₁ + 9 * sp.Δ ≤ t)
    {y : Fin sp.n} {j : Nat} (hR : Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) (hth : t ≤ horizon)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) := by
  obtain ⟨G⟩ := outage_reader_gate_at_with D hc hrec hR hstrict
  exact outage_reader_bridge_at_with D hS hinv hall hB hR.1.1 hR.1.2.2.1 hth G hBK

end Consensus.Goldilocks.Compose.Growing

end
