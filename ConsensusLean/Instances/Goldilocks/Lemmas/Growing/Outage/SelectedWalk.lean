module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSupport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family

public section

/-! # Recursive selected-certificate source support

The finalized fallback follows a retained honest cache row to an earlier report.
Each reporter is honest at its own later signing, not at one fixed reading horizon. Lock
support is a separate intermediate obligation, not a primitive run assumption.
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

omit D in
/-- An honest vote of a slot up to `q` extends `S`. -/
private def Supported (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (q : Nat)
    (S : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ x k e, HVoteAt tr H x k e ∧ e.msg.slot ≤ q ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg S

omit D in
private theorem Supported.of_anc {q : Nat} {S L : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : Supported tr H q L) (hSL : Anc (tr.HonestBlocksAt H) S L) : Supported tr H q S := by
  obtain ⟨x, k, e, hv, hs, hext⟩ := h
  exact ⟨x, k, e, hv, hs, voteExtends_of_anc hext hSL⟩

/-- A row signed while honest names the entry of an earlier source call of its signer, held at
the signing cut, even when that call is far earlier than the read. -/
private theorem signed_row_source {v : Fin sp.n} {k : Nat} (hkh : tr.time k ≤ horizon)
    (hv : v ∈ H (tr.time k)) {a : FG.Att sp.n} (hsg : tr.SignAt v k a) :
    ∃ j < k, ∃ ℓ S, AC.ToFGAt tr.projAC v j ℓ S ∧ S ∈ (tr.state v k).fg.tree ∧
      ((tr.state v k).fg.σ S.root).Th = a.T := by
  obtain ⟨S, hc⟩ := hsg
  have hk0 := D.hrun.time_nonneg k
  obtain ⟨j, rfl, ℓ, hj, hcl, _, hC, hfg⟩ := attest_sourceWith (D.signingSources _ hk0) hv
    ((Trace.upTo_callAt tr).mpr ⟨le_rfl, hc⟩)
  have hst : ∀ m ≤ j + 1, (tr.upTo (tr.time (j + 1))).state v m = tr.state v m :=
    fun m hm => Trace.upTo_state tr v fun q hq => D.hrun.time_mono (by omega)
  rw [hst j (Nat.le_succ j)] at hC hfg
  rw [hst _ le_rfl] at hfg
  obtain ⟨hjt, hj⟩ := (Trace.upTo_callAt tr).mp hj
  have hjc := projAC_callAt.mpr hj
  have hvj := D.hrun.antitone hjt hv
  have hSt : S ∈ (tr.state v (j + 1)).fg.tree := by
    have h := (AC.toFG_source (SleepyKernel.frameIn_at D.hrun D.acRun hvj hjc).1 hC).1.1
    rw [SleepyKernel.frame_of_projAC_at D.hrun hvj hjc] at h
    exact hfg ▸ h.1
  obtain ⟨⟨E, _, hEr, _, _, hET⟩, _⟩ := D.geometry.entry v (j + 1) _ hk0 hkh
    (fun q hq => D.hrun.time_mono hq.le) hv S hSt
  have hT := createAtt_T (D.hrun.cutLaw v (j + 1) _ hc hv).1
  rw [← hEr, hET] at hT
  exact ⟨j, by omega, ℓ, S, ⟨hjc, hcl, by rwa [SleepyKernel.projAC_state_at D.hrun hvj]⟩,
    hSt, hT.symm⟩

/-- Reports of signers up to `bound` have extending supporters once their live locks do. The
finalized branch needs only `cacheSigned`, not a quorum intersection. Each reporter
is honest at its own later signing, not at one fixed reading horizon. -/
private theorem reports_supported {bound q : Nat} (hbound : tr.time bound ≤ horizon)
    (hlocks : ∀ c z d, c < d → d ≤ bound → z ∈ H (tr.time d) → ∀ a, tr.SignAt z d a →
      ∀ l ∈ (tr.state z c).ac.locks,
        ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Supported tr H q L) :
    ∀ c z d, c < d → d ≤ bound → z ∈ H (tr.time d) → ∀ a, tr.SignAt z d a →
      ∀ ℓ S, AC.ToFGAt tr.projAC z c ℓ S → Supported tr H q S := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro z d hcd hdb hz a hsign ℓ S hrep
    have hU := D.coherent
    have hm := D.hrun.time_mono
    have hzc := D.hrun.antitone (hm hcd.le) hz
    have hcache := D.cacheSigned z c _ (D.hrun.time_nonneg c)
      ((hm (hcd.le.trans hdb)).trans hbound) (fun k hk => hm hk.le) hzc _ (Or.inr rfl)
    have hF := (D.geometry.cache z c _ (D.hrun.time_nonneg c)
      ((hm (hcd.le.trans hdb)).trans hbound) (fun k hk => hm hk.le) hzc).1
    have hfr := SleepyKernel.frame_of_projAC_at D.hrun hzc hrep.1
    obtain ⟨hΦ, hΦU⟩ := SleepyKernel.frameIn_at D.hrun D.acRun hzc hrep.1
    have hsource := hrep.2.2
    rw [SleepyKernel.projAC_state_at D.hrun hzc] at hsource
    obtain ⟨_, ⟨X, hX, hSX⟩ | ⟨_, dep, _, hdeep⟩⟩ :=
      AC.toFG_source_below_lock_or_finalized hΦ hsource
    · obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ hX
      obtain ⟨L, hLU, hLr, hsup⟩ := hlocks c z d hcd hdb hz a hsign l hl
      obtain rfl : L = B := hU.1 hLU (hΦU hB) (hLr.trans hBr.symm)
      have hSL : ℓ.frame.Anc S L := hSX.trans (AC.viableAncestor_anc hΦ hB).2
      exact hsup.of_anc (hSL.mono hΦU)
    · rcases hcache with hg | ⟨Z, hZ, row, hrow, hrowF, k, hkc, hsignk, hv⟩
      · have hroot := congrArg (·.root)
          (Anc.antisymm hΦ.coherent hdeep.2.1 (hΦ.rooted.2 S hdeep.1.1))
        exact (hdeep.2.2.1 (hroot.trans (by rw [hfr]; exact hg))).elim
      have hkh := (hm (show k ≤ bound by omega)).trans hbound
      obtain ⟨c', hc'k, ℓ', S', hrep', hS', hT⟩ := signed_row_source D hkh hv hsignk
      obtain ⟨⟨E, hE, hEr, hES, _, _⟩, _⟩ := D.geometry.entry row.val k _
        (D.hrun.time_nonneg k) hkh (fun p hp => hm hp.le) hv S' hS'
      have hsub : (tr.state row.val k).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun X hX => SleepyKernel.mem_honestBlocksAt D.hrun hv hX
      have hSF : Anc (tr.HonestBlocksAt H) S (tr.state z c).fg.F := by
        have h := hdeep.2.1.mono hΦU
        rwa [hfr] at h
      have heq : (tr.state z c).fg.F = E :=
        hU.1 (SleepyKernel.mem_honestBlocksAt D.hrun hzc hF) (hsub hE)
          (hrowF.symm.trans (hEr.trans hT).symm)
      exact (ih c' (hc'k.trans hkc) row.val k hc'k (by omega) hv row hsignk ℓ' S' hrep').of_anc
        (hSF.trans (heq ▸ hES.mono hsub))

private theorem optimistic_before_signed_row_excluded
    {i m bound : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m W)
    (hmi : m < i) (hbm : bound < m)
    {z : Fin sp.n} {d r : Nat} (hzd : z ∈ H (tr.time d))
    (hdb : d ≤ bound) {a : FG.Att sp.n} (hsign : tr.SignAt z d a) (hrd : r < d)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} :
    ¬ AC.OptimisticLockAt tr.projAC z r e.msg.slot B CV := by
  intro hopt
  have hm := D.hrun.time_mono
  have hdi : d < i := by omega
  obtain ⟨jt, x, due, hg, hnomsg, hpre⟩ := D.eventLaws.signing z d a hzd hsign
  obtain ⟨c, hpublic⟩ := D.hrun.tick_public z jt (tr.time d) hzd ⟨x, due, hg.1⟩
  have hkt := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hy hc).2
  have hrt := fastLockAt_ts_le_with D (Or.inr hopt)
  have hΔ : (0 : Time) < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts e.msg.slot = sp.Δ * (4 * (e.msg.slot : Int)) := by
    simp only [AC.ACParams.ts]; ring
  have h₁ := hm hrd.le
  have h₂ := hm (show d ≤ m by omega)
  have h₃ := hm hmi.le
  have hc₁ : 4 * (e.msg.slot : Int) ≤ c :=
    le_of_mul_le_mul_left (show sp.Δ * (4 * (e.msg.slot : Int)) ≤ sp.Δ * c by
      linarith only [hrt, hpublic, hts, h₁]) hΔ
  have hc₂ : c ≤ 4 * (e.msg.slot : Int) + 1 :=
    le_of_mul_le_mul_left (show sp.Δ * c ≤ sp.Δ * (4 * (e.msg.slot : Int) + 1) by
      rw [mul_add, mul_one]; linarith only [hkt, hpublic, hts, h₂, h₃]) hΔ
  have hcases : c = 4 * (e.msg.slot : Int) ∨ c = 4 * (e.msg.slot : Int) + 1 := by omega
  rcases hcases with hzero | hone
  · have hdt : tr.time d = sp.ts e.msg.slot := by rw [hpublic, hzero, hts]
    exact Generic.selected_slot_start_row_exclusion D.hrun.toLocalRun D.acRun D.facts
      hzd hy hc hdi hdt hrd hnomsg
      (fun q hq ell hc ht => hpre q hq ell hc (ht.trans hdt.symm)) hopt
  · have hdt : tr.time d = sp.ts e.msg.slot + sp.Δ := by
      rw [hpublic, hone, hts]; ring
    exact Healing.Growing.KernelProof.selected_vote_before_late_delivery
      D.hrun.toLocalRun D.acRun D.calendar D.eventLaws hy hc hA hmi
      (le_antisymm (by linarith only [hkt, h₃]) (by linarith only [h₂, hdt]))

/-- A lock stored by a later signer of a row the voter accepted before its vote has a supporter
of an earlier slot. -/
private theorem lock_supported_before_row
    {i m bound q : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = q + 1)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hA : tr.AcceptAt y m W)
    (hmi : m < i) (hbm : bound < m) {c d : Nat} {z : Fin sp.n} (hcd : c < d) (hdb : d ≤ bound)
    (hzd : z ∈ H (tr.time d)) {a : FG.Att sp.n} (hsign : tr.SignAt z d a)
    {l : AC.Lock} (hl : l ∈ (tr.state z c).ac.locks) :
    ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Supported tr H q L := by
  have hm := D.hrun.time_mono
  have hzc := D.hrun.antitone (hm hcd.le) hzd
  have hΔ := sp.toParams.hΔ
  have hti := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hy hc).2
  rw [hs, AC.ts_succ] at hti
  cases hlf : l.fast
  · obtain ⟨L, hLU, hLr, r, hrc, hrt, w, k, ew, hvw, hws, hext⟩ :=
      slowLock_extending_vote_at_with D hzc hl hlf
    refine ⟨L, hLU, hLr, w, k, ew, hvw, hws.trans (le_of_not_gt fun hlt => ?_), hext⟩
    linarith only [hrt, hm (show r ≤ i by omega), ts_le_ts (sp := sp) hlt.le, hti, hΔ]
  · obtain ⟨r, hrc, B, CV, hfl, hzr, L, hLU, hLr, hLB⟩ :=
      fastLock_provenance_at_with D (D.hrun.time_nonneg c) (fun k hk => hm hk.le) hzc hl hlf
    obtain ⟨w, k, ew, hvw, hws, hext⟩ := fastLock_extending_vote_at_with D hzr hfl
    refine ⟨L, hLU, hLr, w, k, ew, hvw, hws.trans_le (le_of_not_gt fun hlt => ?_),
      voteExtends_of_anc hext hLB⟩
    have hri := hm (show r ≤ i by omega)
    rcases Nat.eq_or_lt_of_le hlt with heq | hlt
    · rcases hfl with ⟨_, _, hu, _⟩ | hopt
      · have hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
        rw [← heq, AC.ts_succ] at hrt
        linarith only [hrt, hri, hti, hΔ]
      · rw [← hs.trans heq] at hopt
        exact optimistic_before_signed_row_excluded D hy hc hA hmi hbm hzd hdb hsign
          (hrc.trans hcd) hopt
    · have hts := ts_le_ts (sp := sp) hlt
      rw [AC.ts_succ, AC.ts_succ] at hts
      linarith only [fastLockAt_ts_le_with D hfl, hts, hri, hti, hΔ]

/-- Every held row at a restored vote, signed while honest, has a compatible source at its
signing time supported by an honest vote from an earlier slot. No signer need be honest at the
read; historical certificate facts stay explicit in `D`. -/
theorem rows_supported_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    HonestRowsSourcedSigned tr H (fun S => Compatible (tr.HonestBlocksAt H) S D.P ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S) y i := by
  have hth := D.call_le_horizon y i ⟨_, projAC_callAt.mp hc.1⟩
  have hm := D.hrun.time_mono
  refine honestRowsSourcedSigned_iff.2 fun W hW a ha d hdi hsignd havd => ?_
  rw [← Trace.upTo_state tr y fun k hk => hm (Nat.le_of_lt hk)] at hW
  rcases tree_casesWith (D.hrun.upTo (D.hrun.time_nonneg i)).toLocalRun hy hW with
    rfl | ⟨m, hmi, hA⟩
  · simp [Params.genesisBlock] at ha
  have hA := ((Trace.upTo_callAt tr).mp hA).2
  -- A signing cut before the acceptance: `d` itself, or one given by unforgeability at `d`.
  obtain ⟨k, hkm, hkd, hsign, hav⟩ : ∃ k < m, k ≤ d ∧ tr.SignAt a.val k a ∧
      a.val ∈ H (tr.time k) := by
    by_cases hdm : d < m
    · exact ⟨d, hdm, le_rfl, hsignd, havd⟩
    obtain ⟨k, hkm, hsk⟩ := D.hrun.att_unforgeable y m a (D.hrun.antitone (hm hmi.le) hy)
      (Or.inr ⟨W, ⟨true, hA⟩, ha⟩) (D.hrun.antitone (hm (not_lt.1 hdm)) havd)
    exact ⟨k, hkm, by omega, hsk, D.hrun.antitone (hm (by omega)) havd⟩
  have hkh := (hm (show k ≤ i by omega)).trans hth
  obtain ⟨j, hjk, ell', S, hrep, hSt, hT⟩ := signed_row_source D hkh hav hsign
  exact ⟨S, ⟨hinv.sources a.val j (by omega) (D.hrun.antitone (hm hjk.le) hav) ell' S hrep,
      reports_supported D hkh
        (fun c z d hcd hdk hz a hsg l hl =>
          lock_supported_before_row D hy hc hs hA hmi hkm hcd hdk hz hsg hl)
        j a.val k hjk le_rfl hav a hsign ell' S hrep⟩,
    isHonestSourceAt_iff.2 ⟨a.val, k, havd, fun p hp => hm (by omega), hSt, hT⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
