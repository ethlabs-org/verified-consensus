module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.ServicePrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposer agreement with honesty through the consuming vote -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}

/-- `Sync[a, b]` with time-indexed honesty gives `Sync[a, b]` on the prefix up to `d` for the
validators honest at `d`. -/
private theorem syncAC_upTo
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini}
    (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini) {a b d : Time}
    (hsync : SyncACAt (goldilocksAC sp FGP) H U a b tr) :
    SyncAC (goldilocksAC sp FGP) (H d) U a b (tr.upTo d) := by
  refine ⟨?_, ?_⟩
  · intro x hx k v hsend ha hb y hy c ℓ hcc hdl
    obtain ⟨hkd, hsend⟩ := (ACTrace.upTo_sendOrAdmit hr.time_mono).mp hsend
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr).mp hcc
    rw [ACTrace.upTo_deadline hr.time_mono hcd] at hdl
    obtain ⟨r, hrc, hkr, hproc, ht⟩ := hsync.1 x k v (hr.antitone hkd hx) hsend ha hb
      y c ℓ (hr.antitone hcd hy) hcc hdl
    have hrd := (hr.time_mono hrc).trans hcd
    exact ⟨r, hrc, hkr, (ACTrace.upTo_processAt (A := goldilocksAC sp FGP)).mpr ⟨hrd, hproc⟩,
      by rwa [ACTrace.upTo_deadline hr.time_mono hrd]⟩
  · intro x hx k B hacc ha hb y hy c ℓ hcc hdl hanc
    obtain ⟨hkd, hacc⟩ := (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mp hacc
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr).mp hcc
    rw [ACTrace.upTo_deadline hr.time_mono hcd] at hdl
    obtain ⟨r, hrc, hacc, ht⟩ := hsync.2 x k B (hr.antitone hkd hx) hacc ha hb
      y c ℓ (hr.antitone hcd hy) hcc hdl hanc
    have hrd := (hr.time_mono hrc).trans hcd
    exact ⟨r, hrc, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr ⟨hrd, hacc⟩,
      by rwa [ACTrace.upTo_deadline hr.time_mono hrd]⟩

/-- The proposal of slot `s + 1` at `t_{s+1}`, in the frame of an honest node's slot-`(s+1)` vote,
is at or before the vote, so a proposal of the prefix up to it. -/
private theorem proposal_upTo
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini}
    (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {s : Nat} {p y : Fin sp.n} {i j : Nat} {ℓp ℓy : ACLabel (goldilocksAC sp FGP)}
    {pay : Payload sp.n} (hy : y ∈ H (tr.time j)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : tr.CallAt y j ℓy)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay) :
    ProposalAt (tr.upTo (tr.time j)) p i ℓp pay := by
  have hd := hr.time_nonneg j
  have hjt : tr.time i ≤ tr.time j := by
    obtain ⟨P, hP, hPs, _⟩ := hP
    have hslot := frame_slot_le sp (hr.upTo hd) hy ((Trace.upTo_callAt tr).mpr ⟨le_rfl, hc⟩) P hP
    rw [hPs] at hslot
    rw [hti]
    exact (ts_le_iff_le_slot sp hd (s + 1 : Nat)).mpr (by exact_mod_cast hslot)
  obtain ⟨hcp, hcall, d, hpay⟩ := hprop
  refine ⟨(Trace.upTo_callAt tr).mpr ⟨hjt, hcp⟩, hcall, d, ?_⟩
  rw [Trace.upTo_state tr p fun _ hk => (hr.time_mono hk.le).trans hjt]
  exact hpay

/-- Proposer honesty covers both frame-reading cuts. -/
theorem proposer_voters_agree_of_honest_max
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} (hrun : ACRun proposer tr H U)
    {s : Nat} {p y : Fin sp.n} {i j : Nat} {ℓp ℓy : ACLabel (goldilocksAC sp FGP)}
    {pay : Payload sp.n} {e : Em sp FGP}
    (hpmax : p ∈ H (max (tr.time i) (tr.time j))) (hy : y ∈ H (tr.time j))
    (hpp : p = proposer (s + 1)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e)
    (hs : e.msg.slot = s + 1)
    (hPy : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr)
    (heq : {X | X ∈ ℓp.frame.tree ∧ X.slot ≤ s} = {X | X ∈ ℓy.frame.tree ∧ X.slot ≤ s}) :
    (∀ B ∈ ℓp.frame.tree, B.slot ≤ s →
      opponents sp ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s B ⊆
        opponents sp ℓp.frame (View.ofLists pay) s B) ∧
    (tr.time j < sp.ts (s + 1 : Nat) + sp.Δ →
      ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay ∧ e.msg.head = P.root) ∧
    (tr.time j = sp.ts (s + 1 : Nat) + sp.Δ →
      ∀ B ∈ ℓp.frame.tree, B.slot ≤ s →
        opponents sp ℓp.frame (View.ofLists pay) s B =
          opponents sp ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s B) := by
  have hr := hrun.localRun
  have hp := hr.antitone (le_max_right _ _) hpmax
  -- everything below is on the prefix up to the vote
  have hrunj := hrun.upTo (hr.time_nonneg j)
  have hrj := hrunj.localRun
  have hprop' := proposal_upTo hr hy hprop hti hc.1 hPy
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hsync' := syncAC_upTo (d := tr.time j) hr hsync
  set T : GTrace sp FGP := tr.upTo (tr.time j)
  have hti' : T.time i = sp.ts (s + 1 : Nat) := hti
  obtain ⟨hcp, hcall, d, hpay⟩ := id hprop'
  obtain ⟨hΦp, hΦpU⟩ := frameIn_of_call hrj hp hcp
  obtain ⟨hΦy, hΦyU⟩ := frameIn_of_call hrj hy hc'.1
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts := ts_succ (sp := sp) s
  have hcast : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  have hsi : sp.slot (T.time i) = s + 1 := by
    rw [hti']; exact slot_of_mem sp (s + 1) le_rfl ((ts_lt_iff sp).2 (by push_cast; omega))
  obtain ⟨hjp, hpay', -⟩ := proposal_payload hpay
  rw [hsi, hcast] at hpay'
  subst hpay'
  have hrsp : ∀ k ≤ i, T.RestartAt p k → T.time k ≤ sp.ts s := by
    have he := hrj.exec i ℓp hcp.2 (hcp.1 ▸ hp)
    rw [hcp.1, hcall] at he
    have hpost : T.post i = T.state p i :=
      (congrArg Prod.fst he).symm.trans (acProposal_state sp _ _ _)
    intro k hk hrk
    have h := (AC.joined_awake sp FGP _ U _ hrj p hp i ℓp hcp (hpost ▸ hjp)).2 k hk hrk
    rwa [hsi, hcast] at h
  obtain ⟨P, hP, hPs, hPpay⟩ := id hPy
  have hPv : declaredHeadVotes P = (voteViewList (T.state p i) ℓp.frame (s : Int) ⊤).1 := by
    simp only [declaredHeadVotes, hPpay]
  have hPsup : declaredSupportVotes P = (voteViewList (T.state p i) ℓp.frame (s : Int) ⊤).2 := by
    simp only [declaredSupportVotes, hPpay]
  have huniq : ∀ X ∈ ℓy.frame.tree, X.slot = s + 1 → X = P := fun X hX hXs =>
    frameBlock_unique hrunj (by omega) (hpp ▸ hp) ⟨y, hy, j, ℓy, hc'.1, hX⟩
      ⟨y, hy, j, ℓy, hc'.1, hP⟩ hXs hPs
  have hpool : ∀ w ∈ (T.state p i).pool s, (T.state p i).voteStamp w < ⊤ := by
    intro w hw
    have hws := state_pool_slot sp hrj hrunj.vstart hp i s w hw
    obtain ⟨k, -, -, h, -⟩ := pool_origin_sent hrj hrunj.vstart hp i w (hws ▸ hw)
    exact h ▸ etime_of_lt_top _
  have hstar : ∀ x ∈ e.readPoint.pool s, e.readPoint.voteStamp x < ETime.of (sp.ts s + 3 * sp.Δ) →
      x ∈ (T.state p i).pool s ∨ x.val ∈ equivocators {w | w ∈ (T.state p i).pool s} := by
    intro x hx hxt
    obtain ⟨hx1, hx2⟩ := readPoint_pool hrj hy hc' hx
    have hxs := state_pool_slot sp hrj hrunj.vstart hy (j + 1) s x hx1
    obtain ⟨k, -, hsend, hst, hsl⟩ := pool_origin_sent hrj hrunj.vstart hy (j + 1) x (hxs ▸ hx1)
    rw [hx2 hxs] at hst
    have htk : T.time k < sp.ts s + 3 * sp.Δ := etime_of_lt_of.1 (hst ▸ hxt)
    have hsk : sp.ts s ≤ T.time k :=
      (ts_le_iff_le_slot sp (hrj.time_nonneg k) s).2 (by rw [← hxs]; exact_mod_cast hsl)
    have h := AC.sync_forward hrj hsync' hy hsend hsk (by linarith) hp hcp
      (fun k' hk' hr' => (hrsp k' hk' hr').trans hsk) (by linarith) fun t h₁ h₂ => by
        rw [slot_of_mem sp s (hsk.trans h₁) (by linarith), hxs]
        omega
    rwa [hxs] at h
  -- the proposer has stamped the blocks of its tree
  have hbs : ∀ Hd ∈ ℓp.frame.tree, (T.state p i).blockStamp Hd.root ≠ ⊤ := by
    intro Hd hHd
    refine ((blockStamp_lt_of_acceptedBefore sp hrj hrunj.vstart hp hcp hHd (T := T.time i + 1)
      ?_ (fun k hk hrk => by linarith [hrsp k hk hrk]) (Or.inr (by rw [hcall]; simp))).trans
        (etime_of_lt_top _)).ne
    exact (frame_accepted hrj hp i hcp Hd hHd).imp_right fun ⟨k, hk, h⟩ =>
      ⟨k, h, (hrj.time_mono hk).trans_lt (lt_add_one _)⟩
  have hres := fun x hx Hd hHd hHdr hHds =>
    resolutionTime_ne_top hΦp hHd hHdr hHds (hpool x hx).ne (hHdr ▸ hbs Hd hHd)
  refine ⟨fun B _ hBs => opponents_subset_of_merged hΦp hΦy heq hPv hPsup huniq hpool hres hstar
    hBs, fun hearly => ?_, fun hdeadline B _ hBs => ?_⟩
  · obtain ⟨Q, hQ, hQs, hQroot⟩ := cast_proposal hrj hy hc' (by rwa [hs])
    exact ⟨P, hP, hPs, hPpay, huniq Q hQ (hQs.trans hs) ▸ hQroot⟩
  · exact opponents_eq_of_merged hΦp hΦy heq hP hPs hPv hPsup huniq hpool hres hstar
      (count_declared_of_sync hrj hrunj.vstart hp hy hprop' hti hc' hs hPy hdeadline hsync') hBs

theorem view_agree
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} {ini} (hrun : ACRun proposer tr H U ini)
    {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (goldilocksAC sp FGP)} {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H (max (tr.time i) (tr.time j))) (hy : y ∈ H (tr.time j))
    (hpp : p = proposer (s + 1)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr)
    (hyp : ∀ Hd ∈ ℓy.frame.tree, Hd.slot ≤ s →
      e.readPoint.blockStamp Hd.root < ETime.of (freeze sp (s + 1)) → Anc U ℓp.frame.F Hd →
        Hd ∈ ℓp.frame.tree)
    (hpy : ∀ x ∈ pay.2, ∀ Hd ∈ ℓp.frame.tree, Hd.root = x.head → Anc U ℓy.frame.F Hd →
      Hd ∈ ℓy.frame.tree) :
    equivocators (View.ofLists pay).votes =
        equivocators (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      voters (View.ofLists pay).votes =
        voters (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      ∀ X ∈ ℓp.frame.tree, X ∈ ℓy.frame.tree →
        supporters ℓp.frame (View.ofLists pay) s X =
          supporters ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s X := by
  have hr := hrun.localRun
  exact AC.view_agree (hrun.upTo (hr.time_nonneg j)) (hr.antitone (le_max_right _ _) hp) hy hpp
    (proposal_upTo hr hy hprop hti hc.1 hP) hti (upTo_castAt.mpr ⟨le_rfl, hc⟩) hes hP hdeadline
    (syncAC_upTo hr hsync) hyp hpy

end Consensus.Goldilocks.AC.Growing

end
