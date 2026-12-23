module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastUpdateSelection
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastLockWrite
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Prot
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.CandidateRenewal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockFloorFast
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ConfirmedBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.UpdateSlot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyEffective

public section

/-! # Fast-lock renewal and report candidates -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}
variable {hold : Time}

/-! ## The later-slot update -/

section Update

variable {K : AC.CommitteeDict sp.n} {lo hi g ΔF b : Time} {s : Nat}
  {P : AC.Blk sp.n (List (FG.Att sp.n))}
  (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
    (AC.committeeStart sp.genesisRoot K))
  (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
  (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
  (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartUpTo tr H (gbar g) b)
  (hm : gbar g + 4 * sp.Δ ≤ sp.ts (s + 1 : Nat))
  (hjoin : ∀ x, x ∈ H (sp.ts (s + 1 : Nat) + sp.Δ) →
    AC.JoinedAt tr.projAC x (sp.ts (s + 1 : Nat) + sp.Δ))
  (hfin : ∀ x q, x ∈ H (tr.time q) → lo ≤ tr.time q → tr.time q ≤ hi → tr.time q ≤ b →
    Anc (tr.HonestBlocksAt H) (tr.state x q).fg.F P) (hPg : P.root ≠ sp.genesisRoot)
  (hext : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = s + 1 →
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
  (hext₁ : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = s + 2 →
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
  (hK : CommitteeHalfUpTo tr H K g b)

include hK in
/-- At least half of a slot committee is honest at every read time. -/
private theorem half_honest_at {σ : Nat} (hgs : gbar g ≤ sp.ts σ) (hsb : sp.ts σ ≤ b) {d : Time}
    (hd0 : 0 ≤ d) (hdb : d ≤ b) :
    sp.committeeSize ≤ 2 * (K.committee σ ∩ H d).ncard := by
  have hcs := hK.cs2 σ hgs hsb d hd0 hdb
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee σ) (H d) (Set.toFinite _)
  rw [hK.facts.hsize σ, Set.sdiff_eq] at hsplit
  omega

include hrun hfin in
/-- The finalized root of a call in the window is below `P`. -/
private theorem frame_finalized_below {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hlo : lo ≤ tr.time j) (hhi : tr.time j ≤ hi) (hjb : tr.time j ≤ b) :
    Anc (tr.HonestBlocksAt H) ell.frame.F P := by
  rw [Compose.Growing.frame_of_projAC_at hrun hy hc, Node.frame_eq, Store.toFrame_F]
  exact hfin y j hy hlo hhi hjb

include hrun hnc hsvc hawake hcatch hnr hm hext hK in
/-- An honest slot-`(s+1)` vote is held early at a later call whose finalized root is below `P`,
and its head is a block of the call's frame that extends `P` and was accepted early. -/
private theorem vote_held_early {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y j ell)
    (hlate : sp.ts (s + 1 : Nat) + 2 * sp.Δ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) {x : Fin sp.n} (hx : x ∈ H (tr.time j))
    {q : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : AC.VoteAt tr.projAC x q e)
    (hes : e.msg.slot = s + 1) (hqj : tr.time q ≤ tr.time j) :
    (∀ c, (c = j ∨ c = j + 1) →
      e.msg ∈ ((tr.projAC.upTo (tr.time j)).state y c).pool (s + 1) ∧
        ((tr.projAC.upTo (tr.time j)).state y c).voteStamp e.msg <
          AC.ETime.of (sp.ts (s + 1 : Nat) + 2 * sp.Δ)) ∧
    ∃ E ∈ ell.frame.tree, E.root = e.msg.head ∧ E.slot ≤ s + 1 ∧
      Anc (tr.HonestBlocksAt H) P E ∧
      ((tr.projAC.upTo (tr.time j)).state y j).blockStamp e.msg.head <
        AC.ETime.of (sp.ts (s + 1 : Nat) + 2 * sp.Δ) ∧
      AC.AcceptedBefore (tr.projAC.upTo (tr.time j)) y E (sp.ts (s + 1 : Nat) + 2 * sp.Δ) := by
  have hd := hrun.time_nonneg j
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hcatch hd hjb
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have hc' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  have hv' := AC.upTo_voteAt.mpr ⟨hqj, hv⟩
  have hrs : ∀ k ≤ j, ACTrace.RestartAt (tr.projAC.upTo (tr.time j)) y k →
      tr.time k < sp.ts (s + 1 : Nat) := by
    intro k _ hk
    obtain ⟨hkj, hk⟩ := ACTrace.upTo_restartAt.mp hk
    linarith [noRestartUpTo_iff.mp hnr y k (hrun.antitone hkj hy) (Compose.projAC_restartAt.mp hk)
      (hkj.trans hjb), sp.toParams.hΔ]
  have hdl := fun k (hk : k ≤ j) t (_ : gbar g ≤ t) =>
    Compose.ac_deadline_le_of_restarts (fun r hr hrst => (hrs r (hr.trans hk) hrst).le) t
  obtain ⟨W, hW, hWr, hPW⟩ := hext x q e (hrun.antitone hqj hx) hv hes
  obtain ⟨E, hE, hEr, hEs, -, -, hbs, hacc⟩ := AC.late_vote_accepted_of_frame_before hS hy hc' hm
    hlate le_rfl hdl hrs hx hv' hes fun B hB hBr => by
      obtain rfl : B = W := hU.1 (Compose.Growing.upTo_subset hrun hd hB) hW (hBr.trans hWr.symm)
      exact RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hB (hFP.trans hPW)
  obtain rfl : E = W := hU.1 ((Compose.Growing.frameIn_at hrun hnc hy hc).2 hE) hW
    (hEr.trans hWr.symm)
  exact ⟨AC.late_vote_pool_before hS hy hc' hm hlate le_rfl hdl hrs hx hv' hes,
    E, hE, hEr, hEs, hPW, hbs, hacc⟩

include hrun hnc hsvc hawake hcatch hm hjoin hK in
/-- Every honest member of the slot-`(s+1)` committee votes by the slot's vote deadline. -/
private theorem committee_votes (hsb : sp.ts (s + 1 : Nat) + sp.Δ ≤ b) :
    ∀ x, x ∈ H (sp.ts (s + 1 : Nat) + sp.Δ) → x ∈ K.committee (s + 1) →
      ∃ q e, AC.VoteAt tr.projAC x q e ∧ e.msg.slot = s + 1 ∧
        tr.time q ≤ sp.ts (s + 1 : Nat) + sp.Δ :=
  honest_votes_of_joined_before_at (hK.healthy_base_before_at hrun hnc hsvc hawake hcatch
    (Compose.Growing.ts_add_delta_nonneg _) hsb) (by linarith [sp.toParams.hΔ]) hjoin

include hrun hnc hsvc hawake hcatch hnr hm hjoin hfin hPg hext hK in
/-- The later-slot update selects above a block extended by every honest slot vote,
when the block lies above the honest finalized tips. -/
private theorem update_result_extends_of_finalized
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k (s + 1) ell)
    (hklo : lo ≤ tr.time k) (hkhi : tr.time k ≤ hi) (hkb : tr.time k ≤ b) :
    ∃ C, AC.getConfirmation sp (tr.projAC.state y k) ell.frame (s + 1) = some C ∧
      Anc (tr.HonestBlocksAt H) P C ∧
      ∃ D, AC.fastSelect sp (tr.projAC.state y k) ell.frame (s + 1) C = some D ∧
        Anc (tr.HonestBlocksAt H) P D := by
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg k
  have htime : tr.time k = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
  have hT : sp.ts (s + 1 : Nat) + sp.Δ ≤ tr.time k := by linarith
  have hst := Compose.Growing.projAC_upTo_state hrun (y := y) (le_refl (tr.time k))
  have hheld {x : Fin sp.n} (hx : x ∈ H (tr.time k)) {q e} := vote_held_early hrun hnc hsvc hawake
    hcatch hnr hm hext hK hy hu.1 (by linarith) hkb
    (frame_finalized_below hrun hfin hy hu.1 hklo hkhi hkb) hx (q := q) (e := e)
  have hvoters : K.committee (s + 1) ∩ H (tr.time k) ⊆ {v | v ∈ H (tr.time k) ∧
      ∃ w ∈ ((tr.projAC.upTo (tr.time k)).state y k).pool (s + 1), w.val = v} := by
    rintro x ⟨hxK, hx⟩
    obtain ⟨q, e, hv, hes, hq⟩ := committee_votes hrun hnc hsvc hawake hcatch hm hjoin hK
      (hT.trans hkb) x (hrun.antitone hT hx) hxK
    exact ⟨hx, e.msg, ((hheld hx hv hes (hq.trans hT)).1 k (Or.inl rfl)).1,
      (Compose.Growing.castAt_spec_at hrun hnc (hrun.antitone (hq.trans hT) hx) hv.choose_spec).1⟩
  obtain ⟨C, hconf, hPC, hD⟩ := AC.update_extends_of_resolved_votes
    ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo hd) K
    ((AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _).1 y hy k (s + 1))
    (hK.cs2 (s + 1) (by linarith) (by linarith) _ hd hkb)
    (fun x hx q e hv hes => hext x q e (hrun.antitone (AC.upTo_voteAt.mp hv).1 hx)
      (AC.upTo_voteAt.mp hv).2 hes) hy
    ((AC.upTo_updateAt hrun.time_mono).mpr ⟨le_rfl, hu⟩)
    ((half_honest_at hK (by linarith) (by linarith) hd hkb).trans
      (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hvoters))) fun v hv hvH => by
    have hv' := hst ▸ hv
    obtain ⟨q, hqk, e, hvq, rfl⟩ := Compose.Growing.pool_vote_at hrun hnc hy hv' hvH
    have hes := Compose.Growing.state_pool_slot_at hrun hnc hy _ _ hv'
    obtain ⟨hpool, E, hE, hEr, hEs, -, hbs, -⟩ :=
      hheld hvH (Compose.Growing.hVoteAt_iff.1 hvq).2 hes (hrun.time_mono hqk.le)
    exact AC.resolutionTime_lt_of (Compose.Growing.frameIn_at hrun hnc hy hu.1).1 hE hEr
      (hes ▸ hEs) (hpool k (Or.inl rfl)).2 hbs
  obtain ⟨D, hfs, hPD⟩ := hD hPg
  rw [hst] at hconf hfs
  exact ⟨C, hconf, hPC, D, hfs, hPD⟩

include hrun hnc hsvc hawake hcatch hnr hm hjoin hfin hext hK in
/-- Labels before slot `s + 1` are compatible with `P` at the update: the node's next-slot vote
branch unlocks them, with at least half of the slot-`(s+1)` committee supporting `P`. -/
private theorem older_locks_compatible (hlo : lo ≤ sp.ts (s + 1 : Nat))
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (htime : tr.time k = sp.ts (s + 1 : Nat) + 6 * sp.Δ)
    (hkhi : tr.time k ≤ hi) (hkb : tr.time k ≤ b) :
    ∀ l ∈ (tr.projAC.state y k).locks, l.slot < s + 1 →
      ∀ L ∈ tr.HonestBlocksAt H, L.root = l.block → Compatible (tr.HonestBlocksAt H) L P := by
  have hmono := hrun.time_mono
  have hΔ := sp.toParams.hΔ
  have hts : sp.ts (s + 2 : Nat) = sp.ts (s + 1 : Nat) + 4 * sp.Δ := AC.ts_succ (s + 1)
  have hT : sp.ts (s + 2 : Nat) + sp.Δ ≤ tr.time k := by linarith
  obtain ⟨j, ell, R, hb, hjs, hjt⟩ := honest_vote_branches_of_joined_before_at
    (hK.healthy_base_before_at hrun hnc hsvc hawake hcatch
      (Compose.Growing.ts_add_delta_nonneg (s + 2)) (hT.trans hkb)) (by linarith)
    (fun x => joined_voteTime_of_warm_frame_upTo_at hrun hnr hm le_rfl (hT.trans hkb)) y
    (hrun.antitone hT hy)
  have hjk : j < k := hmono.reflect_lt (by linarith)
  have hd := hrun.time_nonneg j
  have hjlo : sp.ts (s + 2 : Nat) ≤ tr.time j :=
    (AC.ts_le_iff_le_slot sp hd _).2 (by rw [hjs])
  have hjb := (hmono hjk.le).trans hkb
  have hyj := hrun.antitone (hmono hjk.le) hy
  have hac := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo hd
  have hb' : AC.VoteBranchAt (tr.projAC.upTo (tr.time j)) y j ell R :=
    (voteBranchAt_upTo_iff hmono).2 ⟨le_rfl, hb⟩
  obtain ⟨hPhi, hPhiU⟩ := Compose.Growing.frameIn_at hrun hnc hyj hb.callAt
  have hFP := frame_finalized_below hrun hfin hyj hb.callAt (by linarith)
    ((hmono hjk.le).trans hkhi) hjb
  have hsupp : ∀ x ∈ K.committee (s + 1) ∩ H (tr.time j),
      x ∈ AC.supporters ell.frame (AC.mergedVoteView sp R ell.frame (s + 1 + 1))
        ((s + 1 : Nat) : Int) P ∧ P ∈ ell.frame.tree := by
    rintro x ⟨hxK, hx⟩
    have hT₁ : sp.ts (s + 1 : Nat) + sp.Δ ≤ tr.time j := by linarith
    obtain ⟨q, e, hv, hes, hq⟩ := committee_votes hrun hnc hsvc hawake hcatch hm hjoin hK
      (hT₁.trans hjb) x (hrun.antitone hT₁ hx) hxK
    have hqj := hq.trans hT₁
    obtain ⟨hpool, E, hE, hEr, hEs, hPE, -, hacc⟩ := vote_held_early hrun hnc hsvc hawake hcatch
      hnr hm hext hK hyj hb.callAt (by linarith) hjb hFP hx hv hes hqj
    have hPt := AC.frame_mem_of_between sp hac.localRun.coherent hPhi hPhiU hE hPE hFP
    have hheld : AC.HeldBefore R e.msg (sp.ts (s + 1 : Nat) + 2 * sp.Δ) :=
      AC.heldBefore_readPoint_branch hac.localRun hyj hb'
        (by change sp.slot (tr.time j) ≠ _; omega) (by rw [hes]; exact hpool _ (Or.inr rfl))
    have hval := (Compose.Growing.castAt_spec_at hrun hnc (hrun.antitone hqj hx) hv.choose_spec).1
    refine ⟨?_, hPt⟩
    rw [← hval]
    exact AC.carried_supporter_branch hac hyj hb' hjs hPt hes
      ⟨hheld.1, hheld.2.trans (AC.etime_of_lt_of.2 (by linarith))⟩
      ⟨E, hPhiU hE, hEr, hEs, hPE, hacc.imp_right fun ⟨r, hr, hrt⟩ => ⟨r, hr, by linarith⟩⟩
      (AC.honest_not_equivocator_branch hac hyj hb' (hval ▸ hx))
  have hhalf := half_honest_at hK (σ := s + 1) (by linarith) (by linarith) hd hjb
  have hcs := hK.cs2 (s + 1) (by linarith) (by linarith) _ hd hjb
  obtain ⟨x, hx⟩ : (K.committee (s + 1) ∩ H (tr.time j)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  exact older_locks_compatible_after_unlock_at hrun hnc hy hb hjs hjk (hsupp x hx).2
    (fun x hx => Or.inr (hsupp x hx).1.2) hhalf

include hrun hnc hsvc hawake hcatch hnr hm hjoin hfin hPg hext hext₁ hK in
/-- Every stored label at the later-slot update is compatible with the common vote floor. -/
private theorem update_locks_compatible_of_finalized (hlo : lo ≤ sp.ts (s + 1 : Nat))
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k (s + 1) ell)
    (hkhi : tr.time k ≤ hi) (hkb : tr.time k ≤ b) :
    ∀ l ∈ (tr.projAC.state y k).locks, ∀ L ∈ tr.HonestBlocksAt H, L.root = l.block →
      Compatible (tr.HonestBlocksAt H) L P := by
  have hmono := hrun.time_mono
  have hΔ := sp.toParams.hΔ
  have hd := hrun.time_nonneg k
  have htime : tr.time k = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
  have hac := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo hd
  have hU := hac.localRun.coherent
  intro l hl L hL hLr
  by_cases hlt : l.slot < s + 1
  · exact older_locks_compatible hrun hnc hsvc hawake hcatch hnr hm hjoin hfin hext hK hlo hy htime
      hkhi hkb l hl hlt L hL hLr
  rw [← Compose.Growing.projAC_upTo_state hrun le_rfl] at hl
  have hlk : sp.ts l.slot ≤ tr.time k := by
    obtain ⟨r, hrk, B, ⟨CV, ho⟩ | ⟨ellr, hur⟩, -⟩ :=
      AC.lock_provenance hac.localRun hrun.vstart hy k l hl
    · exact (Compose.Growing.optimistic_time_at hrun
        ((AC.upTo_optimisticLockAt hmono).mp ho).2).1.trans (hmono hrk.le)
    · have hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ := hur.2.2.1
      linarith [hmono hrk.le]
  cases hfast : l.fast
  · -- a slow label is of slot `s + 1`, below the result of its update
    obtain ⟨r, hrk, B, ⟨ellr, C, hup, hC, hB⟩, L₁, hL₁, hL₁r, hLB⟩ :=
      AC.slow_lock_provenance hac.localRun hrun.vstart hy k l hl hfast
    obtain rfl : L = L₁ := hU.1 hL hL₁ (hLr.trans hL₁r.symm)
    have hrd := hmono hrk.le
    obtain ⟨-, hup⟩ := (AC.upTo_updateAt hmono).mp hup
    have hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ := hup.2.2.1
    have hls : l.slot = s + 1 := by
      have := (AC.ts_le_iff sp).1 (show sp.ts l.slot ≤ sp.ts (s + 1 : Nat) by linarith)
      omega
    rw [hls] at hup hC hrt
    rw [Compose.Growing.projAC_upTo_state hrun hrd] at hC
    have hyr := hrun.antitone hrd hy
    obtain ⟨C', hconf, hPC, -⟩ := update_result_extends_of_finalized hrun hnc hsvc hawake
      hcatch hnr hm hjoin hfin hPg hext hK hyr hup (by linarith) (hrd.trans hkhi) (hrd.trans hkb)
    obtain rfl : C = C' := Option.some.inj (hC.symm.trans hconf)
    exact AC.anc_total hU (hLB.trans ((AC.deepest_mem hB).1.1.2.2.mono
      (Compose.Growing.frameIn_at hrun hnc hyr hup.1).2)) hPC
  · -- a fast label is of slot `s + 1` or `s + 2`, below the head of an honest vote of its slot
    obtain ⟨r, hrk, B, CV, hfl, L₁, hL₁, hL₁r, hLB⟩ :=
      AC.fast_lock_provenance hac.localRun hrun.vstart hy k l hl hfast
    obtain rfl : L = L₁ := hU.1 hL hL₁ (hLr.trans hL₁r.symm)
    have hls := (AC.ts_le_iff_le_slot sp hd _).1 hlk
    rw [htime, AC.update_slot] at hls
    have hgl := (AC.ts_le_iff sp).2 (show ((s + 1 : Nat) : Int) ≤ l.slot by omega)
    obtain ⟨x, hx, q, e, hv, hes, D, hD, hDr, hBD⟩ := AC.fastLock_honest_vote hac K
      (AC.CommitteePAt.upTo hmono hrun.antitone hK.facts.hP _) hy hfl
      (hK.cs2 l.slot (by linarith) (hlk.trans hkb) _ hd hkb)
    obtain ⟨hqt, hv⟩ := AC.upTo_voteAt.mp hv
    have hxq := hrun.antitone hqt hx
    obtain ⟨D', hD', hD'r, hPD⟩ : AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
      rcases (show l.slot = s + 1 ∨ l.slot = s + 2 by omega) with hls | hls
      · exact hext x q e hxq hv (hes.trans hls)
      · exact hext₁ x q e hxq hv (hes.trans hls)
    obtain rfl : D = D' := hU.1 hD hD' (hDr.trans hD'r.symm)
    exact AC.anc_total hU (hLB.trans hBD) hPD

end Update

/-- When finality stays below `P` and both vote batches extend it, the update writes a fast
lock extending `P`. The first batch supplies the fast selection; both rule out lock vetoes. -/
theorem fast_update_of_finalized_at {K : AC.CommitteeDict sp.n}
    {lo hi : Time}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartUpTo tr H (gbar g) b)
    {s : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts (s + 1 : Nat)) (hlo : lo ≤ sp.ts (s + 1 : Nat))
    (hjoin : ∀ x, x ∈ H (sp.ts (s + 1 : Nat) + sp.Δ) →
      AC.JoinedAt tr.projAC x (sp.ts (s + 1 : Nat) + sp.Δ))
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hfin : ∀ x q, x ∈ H (tr.time q) → lo ≤ tr.time q → tr.time q ≤ hi → tr.time q ≤ b →
      Anc (tr.HonestBlocksAt H) (tr.state x q).fg.F P) (hPg : P.root ≠ sp.genesisRoot)
    (hext : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = s + 1 →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hext₁ : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e → e.msg.slot = s + 2 →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y k (s + 1) ell)
    (hkhi : tr.time k ≤ hi) (hkb : tr.time k ≤ b) (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ D CV, AC.FastUpdateAt tr.projAC y k (s + 1) D CV ∧ Anc (tr.HonestBlocksAt H) P D := by
  have hklo : lo ≤ tr.time k := by
    have ht : tr.time k = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
    linarith [sp.toParams.hΔ]
  obtain ⟨C, hconf, hPC, D, hfast, hPD⟩ := update_result_extends_of_finalized
    hrun hnc hsvc hawake hcatch hnr hm hjoin hfin hPg hext hK hy hu hklo hkhi hkb
  have hlocks := update_locks_compatible_of_finalized hrun hnc hsvc hawake hcatch hnr
    hm hjoin hfin hPg hext hext₁ hK hlo hy hu hkhi hkb
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  obtain ⟨hΦ, hΦU⟩ := Compose.Growing.frameIn_at hrun hnc hy hu.1
  obtain ⟨⟨hDt, _, _⟩, hDf⟩ := (AC.deepest_mem hfast).1
  have hPt := AC.frame_mem_of_between sp hU hΦ hΦU hDt hPD
    (frame_finalized_below hrun hfin hy hu.1 hklo hkhi hkb)
  have hanc {X} (h : Anc (tr.HonestBlocksAt H) P X) :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hPt h
  exact AC.fast_update_of_unvetoed ⟨hΦ, hΦU⟩ hu hconf hPt hPg (hanc hPC (AC.deepest_mem hconf).1.1)
    (no_veto_of_lock_roots_compatible_at hrun hnc hy hu.1 hPt hlocks)
    (hDf.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard
      (AC.supporters_antitone sp _ ell.frame _ _ P D (hanc hPD hDt)) (Set.toFinite _))))

/-! ## The report candidate -/

/-- A fresh fast lock remains a candidate while its two-slot lifetime lasts. -/
theorem toFG_candidate_of_viable_head_at {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g b : Time}
    (hK : CommitteeHalfUpTo tr H K g b)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {r : Nat} (hgr : gbar g ≤ sp.ts (r + 1 : Nat))
    {y : Fin sp.n} {j : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hfu : AC.FastUpdateAt tr.projAC y j r D CV) (hPD : Anc (tr.HonestBlocksAt H) P D)
    {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell) (hji : j < i)
    (hext : ∀ x k e, x ∈ H (tr.time k) → AC.VoteAt tr.projAC x k e → e.msg.slot = r + 1 →
      tr.time k ≤ tr.time i → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hPk : ∀ k, j ≤ k → k ≤ i → P ∈ (Node.frame (tr.state y k)).tree ∧
      (Node.frame (tr.state y k)).Anc (Node.frame (tr.state y k)).F P ∧
      P ∈ (Node.frame (tr.state y k)).viableHeads)
    (hib : tr.time i ≤ b) (hslot : sp.slot (tr.time i) ≤ r + 2) :
    ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Anc (tr.HonestBlocksAt H) P B := by
  have hmono := hrun.time_mono
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  obtain ⟨ellj, C, hu, hconf, hD, -⟩ := hfu
  have hyj : y ∈ H (tr.time j) := hrun.antitone (hmono hji.le) hy
  have hfrj := Compose.Growing.frame_of_projAC_at hrun hyj hu.1
  obtain ⟨hΦj, hΦjU⟩ := Compose.Growing.frameIn_at hrun hnc hyj hu.1
  have hDt := (AC.deepest_mem hD).1.1.1
  have hjslot : sp.slot (tr.time j) = r + 1 :=
    (congrArg sp.slot hu.2.2.1).trans (AC.update_slot sp)
  -- the update writes a fast lock at the viable ancestor of `D`
  have hr := ((Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg j)).localRun
  have hstj := Compose.Growing.projAC_upTo_state hrun (y := y) (le_refl (tr.time j))
  have hwf := AC.locksWF_state hr hrun.vstart hyj j
  have hpost := Obligations.post_of_update hr hyj ((AC.upTo_updateAt hmono).2 ⟨le_rfl, hu⟩)
  rw [Trace.upTo_post, hstj, Trace.upTo_time] at hpost
  rw [hstj] at hwf
  obtain ⟨e, he, hl⟩ := fastLock_mem_updateConfirmation_of_select hconf hD hDt
    (hjslot.trans_le (by omega)) (fun l hl => hwf.cap hl) (r.le_succ.trans hjslot.ge)
  rw [← hpost, ← Trace.state_succ_of_call tr.projAC hu.1,
    Compose.Growing.projAC_state_at hrun (hrun.antitone (hmono hji) hy)] at hl
  -- the lock keeps its floor `P` at every cut through `i`, read on the prefix through `i`
  have hrunT := hrun.upTo (hrun.time_nonneg i)
  have hst k (hki : k ≤ i) : (tr.upTo (tr.time i)).state y k = tr.state y k :=
    RunTrace.upTo_state_of_le hmono (hmono hki)
  have hPT : ∀ k, j ≤ k → k ≤ i → P ∈ ((tr.upTo (tr.time i)).state y k).fg.toFrame.tree ∧
      ((tr.upTo (tr.time i)).state y k).fg.toFrame.viableAncestor P = P := by
    intro k hjk hki
    obtain ⟨hPt, hroot, hv⟩ := hPk k hjk hki
    rw [hst k hki]
    exact ⟨hPt, Frame.viableAncestor_self_of_candidate
      (Compose.Growing.frameOK_at hrun (hrun.time_nonneg k) (hrun.antitone (hmono hki) hy)
        fun q hq => hmono hq.le) (Frame.ancestorCandidate_iff.mpr
          (Or.inr (Frame.mem_viableTree_iff.mpr ⟨hPt, hroot, P, hPt, hv, .refl⟩)))⟩
  have hfloor : ∀ k, j + 1 ≤ k → k ≤ i →
      Compose.FastFloorAt (tr.upTo (tr.time i)) y k P r (r + 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨hPt, hva⟩ := hPT j le_rfl hji.le
      rw [hst j hji.le, ← Node.frame_eq, ← hfrj] at hPt hva
      have hB := (AC.viableAncestor_anc hΦj hDt).1
      have hPB := AC.anc_viableAncestor_of_floor hΦj hPt hva hDt
        (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦj hΦjU hPt hPD hDt)
      rw [hfrj, Node.frame_eq, ← hst j hji.le] at hB hPB
      obtain ⟨hB', hPB'⟩ := Compose.floor_frame_transport hrunT hy (Nat.le_succ j)
        (hPT (j + 1) (Nat.le_succ j) hji).1 hB hPB
      exact ⟨_, hst (j + 1) hji ▸ hl, rfl, rfl, he, _, hB',
        by rw [hfrj, Node.frame_eq, hst j hji.le], hPB'⟩
    | succ k hjk ih =>
      intro hki
      have hkt := hmono (show k ≤ i by omega)
      have hk0 := hrun.time_nonneg k
      have hsk : sp.slot (tr.time k) ≤ r + 2 := (AC.slot_mono sp hk0 hkt).trans hslot
      obtain ⟨hPt, hva⟩ := hPT k (by omega) (by omega)
      refine Compose.fastFloor_run_view hrunT hy k (ih (by omega)) hsk hPt
        (hPT (k + 1) (by omega) hki).1 hva fun ell' hc' => ?_
      by_cases hs : (sp.slot (tr.time k) : Int) - 1 ≤ r
      · exact Or.inl hs
      have hslk : sp.slot (tr.time k) = r + 2 := by omega
      have hrk := (AC.ts_le_iff_le_slot sp hk0 ((r + 1 : Nat) : Int)).2 (by omega)
      rw [hst k (by omega)] at hPt ⊢
      refine Or.inr (Compose.Growing.unlockKeeps_of_voteCompat_at hrun hnc hK.facts
        (hrun.antitone hkt hy) subset_rfl ?_ hPt ?_ ell' ((Trace.upTo_callAt _).mp hc').2)
      · rw [hslk]
        exact hK.cs2 (r + 1) hgr (hrk.trans (hkt.trans hib)) (tr.time k) hk0 (hkt.trans hib)
      · intro x _ k' hk' e' hv hes
        obtain ⟨hx', hv'⟩ := Compose.Growing.hVoteAt_iff.1 hv
        exact (hext x k' e' hx' hv' (by omega) (hmono (by omega))).voteCompat
  -- so its live image at `i` is a viable block extending `P`
  obtain ⟨l, hl, hls, hlf, hle, B, hB, hBr, hPB⟩ := hfloor i hji le_rfl
  have hfri := Compose.Growing.frame_of_projAC_at hrun hy hc
  obtain ⟨hΦi, hΦiU⟩ := Compose.Growing.frameIn_at hrun hnc hy hc
  obtain ⟨hPt, hroot, hv⟩ := hPk i hji.le le_rfl
  rw [hst i le_rfl] at hl hB hPB
  rw [← Node.frame_eq, ← hfri] at hB hPB
  rw [← hfri] at hPt hroot hv
  have hPv : P ∈ ell.frame.viableTree ell.frame.tree :=
    Frame.mem_viableTree_iff.mpr ⟨hPt, hroot, P, hPt, hv, .refl⟩
  have hPV := AC.anc_viableAncestor_of_ancestorCandidate hΦi
    (Frame.ancestorCandidate_iff.mpr (Or.inr hPv)) hB hPB
  have hVv : ell.frame.viableAncestor B ∈ ell.frame.viableTree ell.frame.tree :=
    (Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hΦi hB)).2.1).elim
      (fun h => Anc.antisymm hΦi.coherent hPV (h.trans hroot) ▸ hPv) id
  refine ⟨_, ⟨hVv, { l with block := (ell.frame.viableAncestor B).root },
    ⟨l, (Compose.Growing.projAC_state_at hrun hy).symm ▸ hl, B, hB, hBr, ?_, rfl⟩, rfl, hlf, ?_⟩,
    hPV.mono hΦiU⟩
  · change sp.slot (tr.time i) ≤ l.expiry
    omega
  · change sp.slot (tr.time i) ≤ l.slot + 2
    omega

/-- A unanimous warm proposal supplies candidates throughout the P-U window after its update.
The primed witness and later-head induction are used directly, without a stock window. -/
theorem toFG_candidate_pre_within_primed_at' {K : AC.CommitteeDict sp.n}
    {g ΔF b hi : Time} {s₀ u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : CertsAgree tr H b)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u) (hhib : hi ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    (hun : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      e.msg.slot = u → e.msg.head = P.root)
    (hK : CommitteeHalfUpTo tr H K g b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell)
    (hlo : sp.ts (u + 1 : Nat) + 2 * sp.Δ < tr.time i) (hhi : tr.time i ≤ hi) :
    ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Anc (tr.HonestBlocksAt H) P B := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hmono := hrun.time_mono
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hstep (a : Nat) : sp.ts (a + 1 : Nat) = sp.ts a + 4 * sp.Δ := AC.ts_succ a
  have hsu := hts (show s₀ ≤ u by omega)
  have hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u := by linarith
  have hT : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ hi := by linarith
  have hframeu := hframe.mono hsu hT
  have hjoin {v : Nat} (hv : s₀ + 1 ≤ v) (w) (hw : w ∈ H (sp.ts v + sp.Δ)) :=
    joined_voteTime_of_warm_frame_at hrun hnr hm hv hw
  -- the first fast lock, at the update of slot `u`
  obtain ⟨j₀, ell₀, hu₀, hconf₀, hnv₀, hfast₀, -⟩ :=
    Shadow.fresh_fast_lock_update_at hframeu hrun hnc hsvc hawake hf hcatch hnr
      hmargin (hjoin (by omega)) (hT.trans hhib) hz hdes hP hPs hun hK (hrun.antitone hlo.le hy)
  have ht₀ : tr.time j₀ = sp.ts u + 6 * sp.Δ := hu₀.2.2.1
  have hy₀ : y ∈ H (tr.time j₀) := hrun.antitone (by linarith [hstep u]) hy
  obtain ⟨⟨hPt₀, hPg, _⟩, hPf₀⟩ := (AC.deepest_mem hfast₀).1
  obtain ⟨D₀, CV₀, hfu₀, hPD₀⟩ := AC.fast_update_of_unvetoed
    (Compose.Growing.frameIn_at hrun hnc hy₀ hu₀.1) hu₀ hconf₀ hPt₀ hPg .refl hnv₀ hPf₀
  -- the proposal is held by its proposer, and is a window witness
  have htp : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzp : z ∈ H (tr.time kP) := hrun.antitone (by linarith) hz
  obtain ⟨hacc, hPt, -⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt
    hrun.toLocalRun hnc hrun.genesis_root_ok
    (fun y => Compose.requirements_from sp (hrun.vstart y)) hzp hP
  obtain ⟨-, -, -, hta⟩ :=
    Consensus.Goldilocks.Growing.LocalRun.accept_next hrun.toLocalRun hzp hacc
  have hzP : z ∈ H (tr.time (kP + 1)) := hta ▸ hzp
  have hpbound := KernelProof.proposal_window_witness hrun hnc hframe (htp ▸ hzp) hdes hP hPs
    hsu (by linarith [hstep u]) hf (by linarith [hstep u])
  have hwit := Healing.windowWitness_of_frameWindow hrun hnc hframe hf hhib hzP hPt hpbound
  have hfin : ∀ x q, x ∈ H (tr.time q) → sp.ts s₀ ≤ tr.time q → tr.time q ≤ hi →
      tr.time q ≤ b → Anc (tr.HonestBlocksAt H) (tr.state x q).fg.F P :=
    fun x q hx hqlo hqhi hqb => hframe.finalized_below_descendant_at hrun hnc hx hzP hzP
      hf hqb (by linarith [hstep u]) hqlo hqhi hPt hpbound hPt .refl
  -- every later honest vote through the window extends the proposal
  have hext : ∀ m, u + 1 ≤ m → sp.ts m + sp.Δ ≤ hi → ∀ x k e, x ∈ H (tr.time k) →
      AC.VoteAt tr.projAC x k e → e.msg.slot = m →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
    intro m hum hmhi x k e hx hv hs
    rcases hum.eq_or_lt with rfl | hum
    · have ht := (Compose.Growing.cast_time_at hrun hnc hx hv.choose_spec).2
      rw [hs] at ht
      exact Shadow.unanimous_next_votes_primed_at' hframeu hrun hnc hsvc hawake hf hcatch hnr
        hmargin (hjoin (by omega)) (hT.trans hhib) hz hdes hP hPs hun hK x k e hx hv
        (by linarith) hs
    · obtain ⟨W, hW, hWr, hDW⟩ := (Healing.PU.regular_later_heads_at
        (hframe.mono le_rfl hmhi) hrun hnc hsvc hawake hf hcatch hnr
        (by omega) (by omega) (by omega) hm hum (hmhi.trans hhib) hy₀ (Or.inl ⟨CV₀, hfu₀⟩) hK
        m (by omega) le_rfl).1 x k e hx hv hs
      exact ⟨W, hW, hWr, hPD₀.trans hDW⟩
  -- the lock of the last completed renewal is still a candidate
  obtain ⟨r, hur, hupd, hslot⟩ := completed_renewal_slot (hrun.time_nonneg i) hlo
  have hsr := hts (show s₀ ≤ r by omega)
  have hrnext := hstep r
  obtain ⟨j, D, CV, hfu, hPD⟩ : ∃ j D CV, AC.FastUpdateAt tr.projAC y j r D CV ∧
      Anc (tr.HonestBlocksAt H) P D := by
    rcases hur.eq_or_lt with rfl | hlt
    · exact ⟨j₀, D₀, CV₀, hfu₀, hPD₀⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨j, ellj, hu⟩ := update_call_of_awake_at hrun hnc hawake hnr
      (u := s + 1) (by linarith) (by linarith) (hrun.antitone (by linarith) hy)
    have hjt : tr.time j = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
    exact ⟨j, fast_update_of_finalized_at hrun hnc hsvc hawake hcatch
      (noRestartUpTo_iff.mpr fun w k hw hr _ => hnr w k hw hr) (by linarith) hsr
      (hjoin (by omega)) hfin hPg (hext (s + 1) (by omega) (by linarith))
      (hext (s + 2) (by omega) (by linarith)) (hrun.antitone (by linarith) hy) hu
      (by linarith) (by linarith) hK⟩
  obtain ⟨ellj, C, hu, -, hD, -⟩ := id hfu
  have hjt : tr.time j = sp.ts r + 6 * sp.Δ := hu.2.2.1
  have hji : j < i := hmono.reflect_lt (by linarith)
  refine toFG_candidate_of_viable_head_at hrun hnc hK (by linarith) hfu hPD hy hc hji
    (fun x k e hx hv hs _ => hext (r + 1) (by omega) (by linarith) x k e hx hv hs)
    (fun k hjk hki => ?_) (hhi.trans hhib) hslot
  have hyk := hrun.antitone (hmono hki) hy
  have hk0 := hrun.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hmono hq.le
  have hyj := hrun.antitone (hmono hji.le) hy
  have hDj := (AC.deepest_mem hD).1.1.1
  rw [Compose.Growing.frame_of_projAC_at hrun hyj hu.1, Node.frame_eq, Store.toFrame_tree] at hDj
  have hPk : P ∈ (tr.state y k).fg.tree := Compose.Growing.tree_mono_at hrun hk0 hyk hle hjk
    (mem_of_honest_anc_at hrun hnc (hrun.time_nonneg j) (fun q hq => hmono hq.le) hyj hPD hDj.1)
  obtain ⟨hFP, hvP⟩ := hwit.held y k hyk (by linarith [hmono hjk]) ((hmono hki).trans hhi) hPk
  have hFPs := store_anc_of_honest_anc_at hrun hnc hk0 hle hyk hFP hPk
  have hPt : P ∈ (Node.frame (tr.state y k)).tree := ⟨hPk, hFPs⟩
  exact ⟨hPt, (Compose.Growing.frameOK_at hrun hk0 hyk hle).rooted.2 P hPt, hPk, hFPs, hvP⟩

end Consensus.Goldilocks.Healing.Growing

end
