module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FastLockRenewal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.CandidateReport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowReportOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposal report follow over the shadow run

`proposal_report_follow_delayed_at` gives report and later proposal heads over a growing run and
a P-U frame window. The fresh report uses the adjacent update and signing calls, with the
unanimous vote heads of the P-U window. -/

namespace Consensus.Goldilocks.Shadow.PU.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-- **A later honest proposal head extends an actual report above a slot-`u` block**
(`FrameWindow.toFG_later_proposal_head_after_at` over the shadow run). -/
theorem toFG_later_proposal_head_after_at
    {g ΔF b : Time} {s₀ u N M : Nat} {isTop : Prop}
    {J P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hmb : sp.ts N + sp.Δ ≤ b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hto : AC.ToFGAt tr.projAC y i ell R)
    (hPs : P.slot = u) (hPR : Anc (tr.HonestBlocksAt H) P R)
    {r : Nat} (ht : tr.time i < sp.ts r) (hrN : r ≤ N)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z c ellp)
    (hcall : ellp.call = .proposal) (hti : tr.time c = sp.ts r)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ellp.frame (tr.time c)).2 =
      some (d, pay)) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) R d.head := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hrN' := hts hrN
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hslot {a q : Nat} (hq : q ≤ sp.slot (tr.time a)) : sp.ts q ≤ tr.time a :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) q).2 (by exact_mod_cast hq)
  -- every finalized tip read in the window before the proposal is below the proposal's head
  have hfin {a : Nat} {ella : ACLabel (goldilocksNode sp)} (hya : y ∈ H (tr.time a))
      (hca : tr.projAC.CallAt y a ella) (hlo : sp.ts s₀ ≤ tr.time a) (hai : a ≤ i) :
      Anc (tr.HonestBlocksAt H) ella.frame.F d.head := by
    have hai := hrun.time_mono hai
    have hv := Healing.Growing.proposal_parent_viable_full_frame_at hrun hnc hz hf (by linarith)
      hcp hcall (by rwa [sp.slotTime_eq]) hd
    have hwit := Healing.Growing.early_witness_viable hrun hframe hz (by linarith) (by linarith)
      hcp hv
    rw [Compose.Growing.frame_of_projAC_at hrun hz hcp, Node.frame_eq,
      Store.toFrame_viableHeads] at hv
    rw [Compose.Growing.frame_of_projAC_at hrun hya hca, Node.frame_eq, Store.toFrame_F]
    exact hframe.finalized_below_descendant_at hrun hnc hya hz hz hf (by linarith) (by linarith)
      hlo (by linarith) hv.1 hwit hv.1 .refl
  -- the block locked by an update of slot `j` is below the heads from slot `j + 2` on
  have hupdate {a j : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))} (hya : y ∈ H (tr.time a))
      (hai : a < i) (hj : u ≤ j + sp.k)
      (ho : (∃ CV, AC.FastUpdateAt tr.projAC y a j D CV) ∨ AC.SlowLockAt tr.projAC y a j D) :
      Anc (tr.HonestBlocksAt H) D d.head := by
    have hta : tr.time a = sp.ts j + 6 * sp.Δ := by
      rcases ho with ⟨_, _, _, hu, _⟩ | ⟨_, _, hu, _⟩ <;> exact hu.2.2.1
    have hjr : j + 2 ≤ r := by
      by_contra hn
      linarith [hts (show r ≤ j + 1 by omega), AC.ts_succ j (sp := sp), hrun.time_mono hai.le]
    exact (Healing.PU.regular_later_heads_at hframe hrun hnc hsvc hawake hf hcatch hnr
      (by omega) (by omega) (by omega) hm (by omega) hmb hya ho hK r (by omega) hrN).2 hjr
      z c ellp hz hcp hcall hti d pay hd
  obtain ⟨a, hai, j, ellw, D, CV, hya, ha, hD, hfast, hRA⟩ | hRF |
      ⟨a, hai, j, D, hya, hslow, hij, hRD⟩ :=
    Healing.Growing.toFG_write_or_finalized_origin_atWith hac hy hto
  · have hΦ := Compose.Growing.frameIn_at hrun hnc hya ha
    have hAD := (AC.viableAncestor_anc hΦ.1 hD).2.mono hΦ.2
    have hPD := (Anc.slot_le hac.localRun.coherent (hPR.trans (hRA.trans hAD))).1
    have hDa := Compose.Growing.frame_slot_le_at hrun hnc hya ha D hD
    rcases hfast with hreg | hopt
    · have ⟨_, _, hu, _⟩ := hreg
      rw [show tr.time a = sp.ts j + 6 * sp.Δ from hu.2.2.1, AC.update_slot] at hDa
      exact hRA.trans (hAD.trans (hupdate hya hai (by omega) (.inl ⟨CV, hreg⟩)))
    have ⟨_, _, _, (hj : sp.slot (tr.time a) = j), _⟩ := hopt
    have hja := hslot hj.ge
    have hjr : j < r := by
      exact_mod_cast (AC.ts_lt_iff sp).1 (hja.trans_lt ((hrun.time_mono hai.le).trans_lt ht))
    have hat := (AC.optimisticLockAt_spec (hac.upTo (hrun.time_nonneg a)) hya
      ((AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hopt⟩) (AC.CommitteeDict.full sp.n)
      fun _ _ _ => AC.mem_full _ _).1
    have hs₀j := hts (show s₀ ≤ j by omega)
    refine hRA.trans ?_
    rcases Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hΦ.1 hD)).2.1 with hAF | hAv
    · exact (hAF.mono hΦ.2).trans (hfin hya ha (hs₀j.trans hja) hai.le)
    · obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
      exact (optimistic_later_heads_of_early_witness_at hrun hnc hsvc hawake hf hcatch hnr
        (by linarith) hmb (hframe.mono hs₀j le_rfl) hya hopt hAD hya hja hat ha hQ hvQ
        (hAQ.mono hΦ.2) hK r hjr hrN).2 z c ellp hz hcp hcall hti d pay hd
  all_goals
    have hPi := (Anc.slot_le hac.localRun.coherent hPR).1.trans
      (Compose.Growing.frame_slot_le_at hrun hnc hy hto.1 R (AC.toFG_mem_frame hto.2.2))
  · exact hRF.trans (hfin hy hto.1 (hslot (by omega)) le_rfl)
  · exact hRD.trans (hupdate hya hai (by omega) (.inr hslow))

/-- The report and subsequent proposal heads under a bounded signing gap. -/
theorem proposal_report_follow_delayed_at
    {g ΔF b t₀ : Time} {s₀ u N M G : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀)
      (max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
      M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hN : u + 1 ≤ N)
    (hmb : max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ) ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {sign : Fin sp.n → Time → Bool} (hcal : tr.SignCalendarAt proposer dg H sign)
    (hgap : SignGapAt sp.toParams sign G t₀) (ht₀ : t₀ ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ i ell R, y ∈ H (tr.time i) ∧ AC.ToFGAt tr.projAC y i ell R ∧
      sp.ts u ≤ tr.time i ∧ tr.time i ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ ∧
      Anc (tr.HonestBlocksAt H) P R ∧
      ∀ x, u + 3 + (G + 3) / 4 ≤ x → x ≤ N → ∀ w c ellp, w ∈ H (tr.time c) →
        tr.projAC.CallAt w c ellp → ellp.call = .proposal → tr.time c = sp.ts x →
        ∀ d pay, (AC.acProposal sp (tr.projAC.state w c) ellp.frame (tr.time c)).2 =
          some (d, pay) → Anc (tr.HonestBlocksAt H) R d.head := by
  obtain ⟨t', htl, htr, hpub, hs⟩ := hgap.of_public (y := y) ht₀
    ⟨4 * (u : Int) + 6, by rw [AC.ts_succ]; simp only [ACParams.ts]; ring⟩
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hstep : sp.ts (u + 1 : Nat) = sp.ts u + 4 * sp.Δ := AC.ts_succ u
  have hsu := hts (show s₀ ≤ u by omega)
  have huN := hts hN
  obtain ⟨hNb, hGb⟩ := max_le_iff.mp hmb
  have hyt := hrun.antitone htr hy
  have hun := Healing.Growing.Shadow.honest_vote_heads_eq_at
    (hframe.mono le_rfl (le_max_of_le_left (by linarith)))
    hrun hnc hsvc hawake hf hcatch hnr hm hwarm (by linarith) hz hdes hP hPs hK
  -- a joined report call at the signing time has a candidate above `P`
  obtain ⟨i, ell, hc, hcall, hti, B, hB, hPB⟩ : ∃ i ell,
      tr.projAC.CallAt y i ell ∧ ell.call = .toFG ∧ tr.time i = t' ∧
      ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
        Anc (tr.HonestBlocksAt H) P B := by
    rcases htl.eq_or_lt with rfl | hlt
    · have hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u := by linarith
      have hTb : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ b := by linarith
      have hshort := hframe.mono hsu (le_max_of_le_left (add_le_add_left huN (2 * sp.Δ)))
      have hj := fun w hw => Healing.Growing.joined_voteTime_of_warm_frame_at hrun hnr hm
        (by omega : s₀ + 1 ≤ u) (y := w) hw
      obtain ⟨k, ell, ell', hu, hc, hto, ht, hframes⟩ :=
        Healing.Growing.update_toFG_calls_of_awake_at hrun hnc hawake hnr hmargin hTb hcal hyt hs
      have hyk : y ∈ H (tr.time k) := hrun.antitone (ht ▸ hrun.time_mono k.le_succ) hyt
      obtain ⟨hvi, hconf, hfast, hva⟩ :=
        Healing.Growing.Shadow.unanimous_update_selection_primed_at'
          hshort hrun hnc hsvc hawake hf hcatch hnr hmargin hj hTb hz hdes hP hPs hun hK hyk hu
      have hnv := Healing.Growing.Shadow.unanimous_update_no_veto_primed_at' hshort hrun hnc
        hsvc hawake hf hcatch hnr hmargin hj hTb hz hdes hP hPs hun hK hyk hu
      obtain ⟨e, he, hl⟩ := Healing.Growing.fresh_fast_lock_of_selection_at hrun hnc hyk hu
        hvi.1 hconf hnv hfast hva
      rw [← Trace.state_succ_of_call tr.projAC hu.1] at hl
      exact ⟨k + 1, ell', hc, hto, ht, P,
        Healing.fresh_lock_toFG_candidate (hframes ▸ hvi) (hframes ▸ hva) hl he ht, .refl⟩
    · have hg := AC.gbar_nonneg g
      obtain ⟨j, x, hj⟩ := Healing.Growing.signTickAt_of_calendar_at hrun hcal hyt (by linarith)
        hpub (hawake y t' hyt (by linarith) (htr.trans hGb)) hs
      obtain ⟨k, ell, hc, hcall, rfl⟩ := Healing.toFG_call_of_signing_tick hj
      exact ⟨j + k, ell, hc, hcall, rfl,
        Healing.Growing.toFG_candidate_pre_within_primed_at' hframe hrun hnc hsvc hawake hf
          hcatch hnr hm hwarm hmb hz hdes hP hPs hun hK hyt hc hlt (le_max_of_le_right htr)⟩
  subst hti
  have hjoin := Healing.Growing.joined_of_restart_le_at hrun hnc hyt (u := u) (by linarith)
    (fun q _ hyq hq => (hnr y q hyq hq).trans (by linarith)) rfl
  -- `B` is not genesis: its slot is at least `u > 0`
  have hBg : B.root ≠ sp.genesisRoot := fun hg => by
    have hr := (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg i)).localRun
    have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
    obtain ⟨G, hG, hGr, hG0⟩ := AC.genesis_mem hr hyt i hc'
    have hBG := hr.coherent.1 ((AC.frameIn_of_callAt hr hyt hc').2 hB.1.1) hG (hg.trans hGr.symm)
    have := (Anc.slot_le (Compose.Growing.honestBlocksAt_coherent hrun hnc) hPB).1
    rw [hBG] at this
    omega
  obtain ⟨r, ellr, R, hR, hrt, hBR⟩ :=
    Healing.Growing.report_of_compatible_candidate_of_run_at hrun hnc hyt hc hcall hjoin hBg hB
      (Healing.Growing.toFG_candidates_compatible_at_call_at hrun hnc hyt hc hB)
  have hyr := hrun.antitone hrt hyt
  have hPR := hPB.trans hBR
  refine ⟨r, ellr, R, hyr, hR,
    Healing.Growing.toFG_time_ge_of_ancestor_slot_at hrun hnc hyr hR hPs hPR, hrt.trans htr, hPR,
    fun x hx hxN w c ellp hw hcp hcallp htc d pay hd => ?_⟩
  -- the reporting gap of `G` steps ends before slot `x`
  have hrx : tr.time r < sp.ts x := by
    have hGx : (G : Time) + 4 * u + 12 ≤ 4 * x := by
      exact_mod_cast (by omega : G + 4 * u + 12 ≤ 4 * x)
    have := mul_le_mul_of_nonneg_right hGx hΔ.le
    simp only [ACParams.ts] at htr ⊢
    push_cast at htr ⊢
    linarith
  exact toFG_later_proposal_head_after_at (hframe.mono le_rfl (le_max_of_le_left (by linarith)))
    hrun hnc hsvc hawake hf hcatch hnr hm hwarm (by linarith) hyr hR hPs hPR hrx hxN hw hcp hcallp
    htc hd hK

end Consensus.Goldilocks.Shadow.PU.Growing

end
