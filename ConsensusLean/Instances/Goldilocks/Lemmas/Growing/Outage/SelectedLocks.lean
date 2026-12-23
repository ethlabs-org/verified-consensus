module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutagePostStop
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage fast-lock provenance and compatibility

The AC prefix retains the same honest-block universe. Stored-state reads are
bounded explicitly; no stock FG replay is used.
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
/-- Every actual fast-lock write is a call of its writer. -/
theorem fastLockAt_isCall_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : tr.IsCall y c := by
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, hpt, _⟩
  · exact ⟨_, projAC_callAt.mp hu.1⟩
  · exact ⟨_, projAC_callAt.mp hpt.1⟩

set_option linter.unusedSectionVars false in
/-- A fast lock is written no later than its label's update deadline. -/
theorem fastLockAt_time_le_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : tr.time c ≤ sp.ts s + 6 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, _, hslot, hsel, _⟩
  · exact hu.2.2.1.le
  · have h : tr.time c < sp.ts (sp.slot (tr.time c)) + 2 * sp.Δ := AC.optimisticSelect_time_lt hsel
    rw [show sp.slot (tr.time c) = s from hslot] at h
    linarith

/-- A fast lock is written after its label's slot starts. -/
theorem fastLockAt_ts_le_with {y : Fin sp.n} {c s : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) : sp.ts s ≤ tr.time c := by
  have hΔ := sp.toParams.hΔ
  rcases hfl with ⟨ℓ, C, hu, _⟩ | ⟨ℓ, A, _, hslot, _⟩
  · linarith [show tr.time c = sp.ts s + 6 * sp.Δ from hu.2.2.1]
  · exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg c) s).2
      (by rw [show sp.slot (tr.time c) = s from hslot])

/-- At a cut whose earlier events are by `t`, the truncated AC projection is the node's AC
state. -/
theorem selected_ac_state_by {y : Fin sp.n} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.projAC.upTo t).state y n = (tr.state y n).ac := by
  have hp := projAC_stateWith (D.hrun.upTo ht0).toLocalRun hy n
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr y ht] at hp

/-- A stored fast lock originates at an earlier honest writer cut in the same universe. -/
theorem fastLock_provenance_at_with {y : Fin sp.n} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) {l : AC.Lock}
    (hl : l ∈ (tr.state y n).ac.locks) (hf : l.fast = true) :
    ∃ c < n, ∃ B CV, AC.FastLockAt tr.projAC y c l.slot B CV ∧ y ∈ H (tr.time c) ∧
      ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧ Anc (tr.HonestBlocksAt H) L B := by
  have hr := D.acRun.upTo ht0
  have hl' : l ∈ ((tr.projAC.upTo t).state y n).locks := by
    rw [selected_ac_state_by D ht0 ht hy]; exact hl
  obtain ⟨c, hc, B, CV, hfl, L, hL, hLr, hLB⟩ :=
    AC.fast_lock_provenance hr.localRun hr.vstart hy n l hl' hf
  obtain ⟨hct, hfl⟩ := (AC.upTo_fastLockAt D.hrun.time_mono).mp hfl
  exact ⟨c, hc, B, CV, hfl, D.hrun.antitone hct hy, L, hL, hLr, hLB⟩

/-- Counted fast-lock votes are committee votes with held heads above the lock block. -/
theorem fastLock_counted_at_with {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV) :
    sp.committeeSize ≤ 2 * {u | ∃ v ∈ CV, v.val = u}.ncard ∧
      {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∧
      ∀ v ∈ CV, v.slot = s ∧ ∃ R ∈ tr.HonestBlocksAt H, R.root = v.head ∧ R.slot ≤ s ∧
        Anc (tr.HonestBlocksAt H) B R := by
  have hK : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s := by
    rintro u ⟨v, hv, rfl⟩
    rcases hfl with ⟨ℓ, C, _, _, _, rfl⟩ | ⟨ℓ, A, hpt, _, _, rfl⟩
    · exact D.facts.hP.1 (tr.time c) y hy c (fun _ hk => D.hrun.time_mono hk.le) s v hv.1
    · exact D.facts.hP.2 y c ℓ A hy hpt s v hv.1
  obtain ⟨hc, hCV⟩ := AC.fastLock_counted (D.acRun.upTo (D.hrun.time_nonneg c)) hy
    ((AC.upTo_fastLockAt D.hrun.time_mono).mpr ⟨le_rfl, hfl⟩)
  exact ⟨hc, hK, hCV⟩

/-- A counted honest fast-lock vote was cast no later than the write. -/
theorem fastLock_honest_vote_at_with {y : Fin sp.n} {c s : Nat}
    (hy : y ∈ H (tr.time c)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC y c s B CV)
    {v : Vote sp.n} (hv : v ∈ CV) (hvH : v.val ∈ H (tr.time c)) :
    ∃ j ≤ c, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v := by
  rcases hfl with ⟨ℓ, C, _, _, _, rfl⟩ | ⟨ℓ, A, hpt, _, _, rfl⟩
  · obtain ⟨j, hj, h⟩ := SleepyKernel.pool_vote_at D.hrun D.acRun hy hv.1 hvH
    exact ⟨j, hj.le, h⟩
  · obtain ⟨_, j, hj, e, he, hev⟩ := AC.optimisticPoint_pool_vote
      (D.acRun.upTo (D.hrun.time_nonneg c)) hy
      ((AC.upTo_optimisticPoint D.hrun.time_mono).mpr ⟨le_rfl, hpt⟩) hv.1 hvH
    obtain ⟨hjt, he⟩ := AC.upTo_voteAt.mp he
    exact ⟨j, hj, e, hVoteAt_iff.mpr ⟨D.hrun.antitone hjt hvH, he⟩, hev⟩

private theorem selected_two_faults_lt_K {s : Nat} {d : Time}
    (h₁ : sp.ts s ≤ d) (h₂ : d ≤ sp.ts s + 6 * sp.Δ)
    (hr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧ d ≤ tr.time i) :
    2 * (D.K.committee s ∩ (H d)ᶜ).ncard < sp.committeeSize := by
  rw [← D.facts.hsize s]
  have hB := D.hBK d hr
  by_cases hd : d ≤ sp.ts s + 2 * sp.Δ
  · exact hB.twoK s d (Nat.zero_le _) h₁ le_rfl hd
  exact hB.two_of_slotK (Nat.zero_le _) (by linarith [sp.toParams.hΔ]) le_rfl h₂

/-- An origin within the outage's start is compatible with the protected block, which is genesis
or such an origin itself. -/
private theorem origin_compatible {O : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (ho : OriginWithin tr H O s D.b₀) : Compatible (tr.HonestBlocksAt H) O D.P := by
  rcases D.hP.2 with hg | hP
  swap
  · exact D.hpre.origins_compatible O s D.P D.σ ho hP
  obtain ⟨x, k, CV, hx, -, ho⟩ := originWithin_iff.1 ho
  have hh : tr.time k ≤ horizon := D.call_le_horizon x k <| by
    rcases ho with ⟨ℓ, hu, -⟩ | ⟨ℓ, A, hp, -⟩
    · exact ⟨_, projAC_callAt.1 hu.1⟩
    · exact ⟨_, projAC_callAt.1 hp.1⟩
  have hG := SleepyKernel.mem_honestBlocksAt D.hrun hx (D.geometry.genesis x k _
    (D.hrun.time_nonneg k) hh (fun _ hq => D.hrun.time_mono hq.le) hx).1
  rw [D.coherent.1 D.hP.1 hG hg]
  exact Or.inr (SleepyKernel.genesis_anc_of_originWithin D.hrun D.geometry
    (originWithin_iff.2 ⟨x, k, CV, hx, hh, ho⟩))

/-- A fast-lock write is compatible with the protected block, counting at its writer's cut. -/
theorem fastLock_compatible_at_with {n : Nat} (hvi : OutageVoteInvWith D n)
    {y : Fin sp.n} {c s : Nat} (hyc : y ∈ H (tr.time c))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC y c s B CV)
    (hcut : ∀ v ∈ CV, v.val ∈ H (tr.time c) → ∃ j < n, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v)
    (hcz : s ≤ D.j₀ + sp.k → tr.time c ≤ D.z) :
    Compatible (tr.HonestBlocksAt H) B D.P := by
  have hU := D.coherent
  have hΔ := sp.toParams.hΔ
  have hle := fastLockAt_time_le_with D hfl
  by_cases hs : s < D.j₀
  · obtain ⟨O, OV, ho, hBO⟩ :=
      SleepyKernel.lock_below_origin_at D.hrun D.acRun hyc (Or.inl ⟨CV, hfl⟩)
    have hsj := ts_le_ts (sp := sp) (show s + 1 ≤ D.j₀ from hs)
    rw [AC.ts_succ] at hsj
    exact compatible_of_anc_left hU hBO (origin_compatible D
      (originWithin_iff.2 ⟨y, c, OV, hyc, by linarith [D.hj₀.1], ho⟩))
  obtain ⟨hcount, hCVK, hCV⟩ := fastLock_counted_at_with D hyc hfl
  have hcall := fastLockAt_isCall_with hfl
  by_contra hB
  -- a counted vote of a voter honest at the write is not compatible with the protected block
  have hbad : ∀ v ∈ CV, v.val ∈ H (tr.time c) → ∃ j < n, ∃ e, HVoteAt tr H v.val j e ∧
      e.msg.slot = s ∧ ¬ VoteCompat (tr.HonestBlocksAt H) e.msg D.P := by
    intro v hv hvH
    obtain ⟨hvs, R, hRU, hRr, _, hBR⟩ := hCV v hv
    obtain ⟨j, hj, e, hve, rfl⟩ := hcut v hv hvH
    exact ⟨j, hj, e, hve, hvs, fun h => hB (compatible_of_voteCompat hU hRU hRr hBR h)⟩
  by_cases hsK : s ≤ D.j₀ + sp.k
  · have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ ((H D.z)ᶜ ∪ D.W) := by
      refine fun u hu => ⟨hCVK hu, by_contra fun hn => ?_⟩
      obtain ⟨v, hv, rfl⟩ := hu
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hn
      obtain ⟨j, hj, e, hve, hes, h⟩ := hbad v hv (D.hrun.antitone (hcz hsK) hn.1)
      exact h (voteCompat_of_not_opponent_with D hvi hj hve (by omega) fun _ => hn)
    have := Set.ncard_le_ncard hsub
    have := two_mul_lt_K_with D (not_lt.mp hs) hsK
      ⟨y, c, hyc, hcall, fastLockAt_ts_le_with D hfl⟩
    omega
  · have hsub : {u | ∃ v ∈ CV, v.val = u} ⊆ D.K.committee s ∩ (H (tr.time c))ᶜ := by
      refine fun u hu => ⟨hCVK hu, fun hn => ?_⟩
      obtain ⟨v, hv, rfl⟩ := hu
      obtain ⟨j, hj, e, hve, hes, h⟩ := hbad v hv hn
      exact h (hvi.late v.val j hj e hve (by omega))
    have := Set.ncard_le_ncard hsub
    have := selected_two_faults_lt_K D (fastLockAt_ts_le_with D hfl) hle
      ⟨y, c, hyc, hcall, le_rfl⟩
    omega

/-- Every bounded stored fast lock names a held block compatible with the protected block. -/
theorem OutageVoteInvWith.stored_fastLock_compatible_at_with {n : Nat}
    (hvi : OutageVoteInvWith D n) {y : Fin sp.n} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y n).ac.locks) (hf : l.fast = true) :
    ∃ L ∈ (tr.state y n).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P := by
  obtain ⟨L, hL, hLr⟩ :=
    SleepyKernel.held_lock_mem D.hrun D.coherent D.geometry ht0 hth ht hy l hl
  obtain ⟨c, hc, B, CV, hfl, hyc, L', hL'U, hL'r, hL'B⟩ :=
    fastLock_provenance_at_with D ht0 ht hy hl hf
  obtain rfl : L' = L := D.coherent.1 hL'U ⟨y, n, t, ht0, ht, hy, hL⟩ (hL'r.trans hLr.symm)
  refine ⟨L', hL, hLr, compatible_of_anc_left D.coherent hL'B
    (fastLock_compatible_at_with D hvi hyc hfl (fun v hv hvH => ?_) fun hsK => ?_)⟩
  · obtain ⟨j, hj, h⟩ := fastLock_honest_vote_at_with D hyc hfl hv hvH
    exact ⟨j, by omega, h⟩
  · exact D.hzc _ (by linarith [fastLockAt_time_le_with D hfl, ts_le_ts (sp := sp) hsK])
      ⟨y, c, hyc, fastLockAt_isCall_with hfl, le_rfl⟩

/-- With earlier unpolluted results compatible, every bounded stored lock is compatible. -/
theorem OutageVoteInvWith.locks_compatible_at_with {n : Nat} (hvi : OutageVoteInvWith D n)
    (hres : ∀ y k, k < n → y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y n).ac.locks) :
    ∃ L ∈ (tr.state y n).fg.tree, L.root = l.block ∧ Compatible (tr.HonestBlocksAt H) L D.P := by
  cases hf : l.fast
  swap
  · exact hvi.stored_fastLock_compatible_at_with D ht0 hth ht hy hl hf
  have hU := D.coherent
  have hr := D.acRun.upTo ht0
  have hres' : ∀ c < n, ∀ m C CV, AC.ResultAt (tr.projAC.upTo t) y c m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P := fun c hc m C CV hR hm =>
    hres y c hc (D.hrun.antitone (ht c hc) hy) m C CV
      ((AC.upTo_resultAt D.hrun.time_mono).mp hR).2 hm
  obtain ⟨L, hL, hLr⟩ :=
    SleepyKernel.held_lock_mem D.hrun hU D.geometry ht0 hth ht hy l hl
  rw [← selected_ac_state_by D ht0 ht hy] at hl
  obtain ⟨c, hci, ℓ, C, CV, hu, hC, Lb, -, hLbC, ⟨L', hL', hL'r, hLLb⟩, hsave⟩ :=
    AC.slow_lock_saved hr.localRun hr.vstart hy n l hl hf
  obtain rfl : L' = L := hU.1 hL' ⟨y, n, t, ht0, ht, hy, hL⟩ (hL'r.trans hLr.symm)
  have hΦU := (AC.frameIn_of_callAt hr.localRun hy hu.1).2
  refine ⟨L', hL, hLr, compatible_of_anc_left hU hLLb ?_⟩
  -- a label of the lock's window outside the outage band
  obtain ⟨m, h1, h2, h3⟩ := exists_unpolluted_label sp D.hgap l.slot
  have hm : m.toNat ≤ D.j₀ ∨ D.r ≤ m.toNat := by
    by_cases hm0 : m ≤ 0
    · exact Or.inl (by omega)
    have hmn : ((m.toNat : Nat) : Int) = m := by omega
    rw [← hmn] at h3
    refine h3.imp (fun h => ?_) (D.hr.2 _)
    by_contra hgt
    linarith [ts_le_ts (sp := sp) (show D.j₀ + 1 ≤ m.toNat by omega), D.hj₀.2]
  rcases Nat.lt_or_ge m.toNat l.slot with hms | hms
  · obtain ⟨S, hS, hsaved, hLbS⟩ := hsave m.toNat (by omega) (by omega)
    obtain ⟨k, hkc, C', CV', hC', hroot⟩ :=
      AC.saved_result hr.localRun hr.vstart hy c m.toNat hsaved
    obtain ⟨ℓ', hu', hconf, _⟩ := id hC'
    obtain rfl : C' = S := hU.1 ((AC.frameIn_of_callAt hr.localRun hy hu'.1).2
      (AC.deepest_mem hconf).1.1) (hΦU hS) hroot
    exact compatible_of_anc_left hU (hLbS.mono hΦU) (hres' k (hkc.trans hci) _ _ _ hC' hm)
  · rw [show m.toNat = l.slot by omega] at hm
    exact compatible_of_anc_left hU (hLbC.mono hΦU) (hres' c hci _ _ _ hC hm)

end Consensus.Goldilocks.Compose.Growing
end
