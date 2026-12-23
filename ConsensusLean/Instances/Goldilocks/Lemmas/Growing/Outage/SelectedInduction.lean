module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Bounded selected-law initialization of outage protections

Arming updates install an AC lock. Bounded held-store geometry transports its
base into the subsequent frame, unless finality has already passed the base.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

private theorem prev_update_time_with {x : Fin sp.n} {c : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c (D.j₀ - 1) ℓ) :
    tr.time c = sp.ts D.j₀ + 2 * sp.Δ := by
  have h := AC.ts_succ (sp := sp) (D.j₀ - 1)
  rw [Nat.sub_add_cancel (by have := D.hσ; omega)] at h
  linarith [show tr.time c = sp.ts (D.j₀ - 1 : Nat) + 6 * sp.Δ from hu.2.2.1]

/-- Genesis is held while honest. -/
private theorem genesis_held :
    sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H := by
  obtain ⟨y, k, t, ht0, ht, hy, hP⟩ := D.hP.1
  have hy0 := D.hrun.antitone ht0 hy
  refine ⟨y, 0, 0, le_rfl, by omega, hy0, ?_⟩
  rw [Trace.state, D.hrun.init y hy0]
  simp [Node.initWith, Store.init, Store.tree, Params.genesisBlock]

/-- A protected block with the genesis root is genesis. -/
private theorem eq_genesis (hg : D.P.root = sp.genesisRoot) :
    D.P = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
  D.coherent.1 D.hP.1 (genesis_held D) hg

/-- Genesis is below the protected block. -/
private theorem genesis_anc :
    Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) D.P := by
  rcases D.hP.2 with hg | ho
  · exact eq_genesis D hg ▸ .refl
  obtain ⟨y, k, CV, hy, -, ho⟩ := originWithin_iff.mp ho
  refine SleepyKernel.genesis_anc_of_originWithin D.hrun D.geometry (s := D.σ)
    (originWithin_iff.2 ⟨y, k, CV, hy, D.call_le_horizon y k ?_, ho⟩)
  rcases ho with ⟨ℓ, hu, _⟩ | ⟨ℓ, A, hp, _⟩
  · exact ⟨_, projAC_callAt.mp hu.1⟩
  · exact ⟨_, projAC_callAt.mp hp.1⟩

/-- Every honest vote extends a genesis prefix. -/
private theorem vote_extends_genesis (hg : D.P.root = sp.genesisRoot) {x : Fin sp.n} {k : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.mp hv
  obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hx hc
  have hHU := (SleepyKernel.frameIn_at D.hrun D.acRun hx hc.1).2 hHd
  rw [SleepyKernel.frame_of_projAC_at D.hrun hx hc.1] at hHd
  exact ⟨Hd, hHU, hHdr, eq_genesis D hg ▸ (SleepyKernel.genesis_anc_at D.geometry
    (D.hrun.time_nonneg k) (D.call_le_horizon x k ⟨_, projAC_callAt.mp hc.1⟩)
    (fun _ hq => D.hrun.time_mono hq.le) hx hHd.1).2⟩

/-- `Σ.F` moves up across a call. -/
private theorem F_step {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c)) (hc : tr.IsCall x c) :
    Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F (tr.state x (c + 1)).fg.F :=
  D.geometry.F_mono x (c + 1) _ (D.hrun.time_nonneg c) (D.call_le_horizon x c hc)
    (fun _ hk => D.hrun.time_mono (Nat.lt_succ_iff.mp hk)) hx c (Nat.le_succ c)

private theorem prev_mem_with {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P) :
    D.P ∈ (Node.frame (tr.state x c)).tree := by
  have hd := D.hrun.time_nonneg c
  have hcall : tr.IsCall x c := ⟨_, projAC_callAt.mp hu.1⟩
  have hh := D.call_le_horizon x c hcall
  have hb : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => D.hrun.time_mono hk.le
  have hΔ := sp.toParams.hΔ
  have ht : tr.time c = sp.ts D.j₀ + 6 * sp.Δ := hu.2.2.1
  have hPt : D.P ∈ (tr.state x c).fg.tree := by
    by_cases hg : D.P.root = sp.genesisRoot
    · exact eq_genesis D hg ▸ (D.geometry.genesis x c _ hd hh hb hxc).1
    obtain ⟨c₁, ℓ₁, hu₁, hbase⟩ := D.lockPrev x hx hg ⟨x, c, hxc, hcall, by linarith⟩
    have hc₁ : c₁ ≤ c := le_of_not_ge fun h => by
      linarith [D.hrun.time_mono h, prev_update_time_with D hu₁]
    rcases prevBaseAt_iff.mp hbase with hroot | ⟨L, f, hL, hPL, _⟩
    · rw [Anc.antisymm D.coherent
        (hroot.trans (D.geometry.F_mono x c _ hd hh hb hxc c₁ hc₁)) hFP]
      exact (D.geometry.cache x c _ hd hh hb hxc).1
    · have hP := AC.mem_of_anc hPL hL
      rw [SleepyKernel.frame_of_projAC_at D.hrun
        (D.hrun.antitone (D.hrun.time_mono hc₁) hxc) hu₁.1] at hP
      exact D.geometry.tree_mono x c _ hd hh hb hxc c₁ hc₁ hP.1
  exact ⟨hPt, D.geometry.lift_anc x c _ hd hh hb hxc _ _ hFP hPt⟩

/-- The cover arming inputs follow from the invariant at the update's cut. -/
theorem OutageLockInvWith.cover_base_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat} (hxc : x ∈ H (tr.time c)) (hci : c ≤ i)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hcond : Compatible (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P →
      (Anc (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P → ℓ.frame.AncestorCandidate D.P) →
      (∀ y ∈ D.A₀, ∀ j e, HVoteAt tr H y j e → e.msg.slot = D.j₀ + 1 → j < c →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P) →
      CoverBaseAt tr H D.P D.j₀ x c ℓ) : CoverBaseAt tr H D.P D.j₀ x c ℓ := by
  have hc : tr.IsCall x c := ⟨_, projAC_callAt.mp hu.1⟩
  refine hcond (hinv.caches_at_call hci hxc hc).1 (fun hFP => ?_) fun y hy j e hv hs hj =>
    hinv.votes y j (hj.trans_le hci) e hv (by have := D.hσ; omega)
      (by have := sp.two_le_k; omega) (Or.inr hy)
  rw [SleepyKernel.frame_of_projAC_at D.hrun hxc hu.1]
  exact hinv.viable x c _ hci (D.hrun.time_nonneg c) (D.call_le_horizon x c hc)
    (fun k hk => D.hrun.time_mono hk.le) hxc (prev_mem_with D hx hxc hu hFP)

/-- An arming lock supplies the subsequent protection without a quorum count. -/
theorem prot_of_prevBase_with {x : Fin sp.n} {c j : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c j ℓ)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P)
    (hbase : ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc D.P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks) :
    FloorAt tr x (c + 1) D.P j (j + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F := by
  obtain ⟨L, f, hL, hPL, hl⟩ := hbase
  refine or_iff_not_imp_right.2 fun hroot => ?_
  have hd := D.hrun.time_nonneg c
  have hh := D.call_le_horizon x c ⟨_, projAC_callAt.mp hu.1⟩
  have ht : ∀ k < c + 1, tr.time k ≤ tr.time c :=
    fun k hk => D.hrun.time_mono (Nat.lt_succ_iff.mp hk)
  rw [SleepyKernel.frame_of_projAC_at D.hrun hxc hu.1] at hL hPL
  have hPt := D.geometry.tree_mono x (c + 1) _ hd hh ht hxc c (Nat.le_succ c)
    (AC.mem_of_anc hPL hL).1
  obtain ⟨hL', hPL'⟩ := floor_frame_transport_with D hd hh ht hxc (Nat.le_succ c)
    ⟨hPt, D.geometry.lift_anc x (c + 1) _ hd hh ht hxc _ _ (hF.resolve_right hroot) hPt⟩ hL hPL
  exact ⟨_, hl, rfl, le_rfl, L, hL', rfl, hPL'⟩

/-- A cover base either already finalizes the prefix or installs its next floor. -/
theorem prot_of_coverBase_with {x : Fin sp.n} (hx : x ∈ D.A₀) {c : Nat}
    (hxc : x ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC x c D.j₀ ℓ)
    (hFc : Compatible (tr.HonestBlocksAt H) (tr.state x c).fg.F D.P)
    (hF : Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P)
    (hbase : CoverBaseAt tr H D.P D.j₀ x c ℓ) :
    FloorAt tr x (c + 1) D.P D.j₀ (D.j₀ + sp.k) ∨
      Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F := by
  have hFm := F_step D hxc ⟨_, projAC_callAt.mp hu.1⟩
  rcases hFc with hFP | hroot
  swap
  · exact Or.inr (hroot.trans hFm)
  rcases coverBaseAt_iff.mp hbase with hroot | ⟨L, f, hPL, hl⟩
  · exact Or.inr (hroot.trans hFm)
  have hP := prev_mem_with D hx hxc hu hFP
  rw [← SleepyKernel.frame_of_projAC_at D.hrun hxc hu.1] at hP
  exact prot_of_prevBase_with D hxc hu hF ⟨L, f, mem_of_anc_left hPL hP, hPL, hl⟩

/-- Retained holders extend the armed prefix at every cast in the outage band. -/
theorem OutageLockInvWith.holder_vote_extends_at_with {i : Nat}
    (hinv : OutageLockInvWith D i) {x : Fin sp.n} (hx : x ∈ D.A₀)
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x i e)
    (hsK : e.msg.slot ≤ D.j₀ + sp.k) (hb : D.b₀ < tr.time i) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  by_cases hg : D.P.root = sp.genesisRoot
  · exact vote_extends_genesis D hg hv
  obtain ⟨hxi, ℓv, hc⟩ := hVoteAt_iff.mp hv
  have hsl := (SleepyKernel.castAt_spec_at D.hrun D.acRun hxi hc).2.1
  have hte := (SleepyKernel.cast_head_fcRoot_at D.hrun D.acRun hxi hc).2
  have hΔ := sp.toParams.hΔ
  have hd := D.hrun.time_nonneg i
  have hj₀ := D.hj₀.1
  have hs : D.j₀ + 1 ≤ e.msg.slot := by
    by_contra hn
    linarith [ts_le_ts (sp := sp) (show e.msg.slot ≤ D.j₀ by omega)]
  have hcall : tr.IsCall x i := ⟨_, projAC_callAt.mp hc.1⟩
  have hh := D.call_le_horizon x i hcall
  have hva := hinv.viable x i _ le_rfl hd hh (fun k hk => D.hrun.time_mono hk.le) hxi
  have hprev : sp.slot (tr.time (i - 1)) ≤ e.msg.slot :=
    hsl ▸ AC.slot_mono sp (D.hrun.time_nonneg _) (D.hrun.time_mono (Nat.sub_le i 1))
  have before : ∀ {c}, tr.time c < tr.time i → c < i :=
    fun h => lt_of_not_ge fun hn => (D.hrun.time_mono hn).not_gt h
  by_cases hsj : e.msg.slot ≤ D.j₀ - 1 + sp.k
  · obtain ⟨c, ℓ, hu, hbase⟩ := D.lockPrev x hx hg ⟨x, i, hxi, hcall, by linarith⟩
    exact vote_extends_of_prot_of_votes_with D hinv.toOutageVoteInvWith
      (by have := D.hσ; omega) (hsl ▸ hsj) (by omega) hva
      (hinv.protPrev x hx c ℓ hu hbase i
        (before (by linarith [prev_update_time_with D hu])) le_rfl hh hxi (hprev.trans hsj)) hv
  · have hts := (AC.ts_le_iff_le_slot sp hd e.msg.slot).2 (by rw [hsl])
    have hti := ts_le_ts (sp := sp)
      (show D.j₀ + 1 + 1 ≤ e.msg.slot by have := sp.two_le_k; omega)
    rw [AC.ts_succ, AC.ts_succ] at hti
    obtain ⟨c, ℓ, hu, _, hcond⟩ := D.lockCover x hx hg ⟨x, i, hxi, hcall, by linarith⟩
    have htc : tr.time c = sp.ts D.j₀ + 6 * sp.Δ := hu.2.2.1
    have hci := before (c := c) (by linarith)
    have hbase := hinv.cover_base_at_with D hx
      (D.hrun.antitone (D.hrun.time_mono hci.le) hxi) hci.le hu hcond
    exact vote_extends_of_prot_of_votes_with D hinv.toOutageVoteInvWith
      (by omega) (hsl ▸ hsK) le_rfl hva
      (hinv.protCover x hx c ℓ hu hbase i hci le_rfl hh hxi (hprev.trans hsK)) hv

/-- Earlier compatible sources determine the bounded caches and candidate. -/
theorem state_of_sources_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hsrc : ∀ x k, k < i → x ∈ H (tr.time k) → ∀ ℓ S,
      AC.ToFGAt tr.projAC x k ℓ S → Compatible (tr.HonestBlocksAt H) S D.P) :
    (Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J D.P) ∧
    (D.P ∈ (Node.frame (tr.state y i)).tree →
      (Node.frame (tr.state y i)).AncestorCandidate D.P) := by
  have hrows := rows_sourced_signed_with D y hth ht hsrc
  refine ⟨caches_compatible_with D ht0 hth ht hy (fun X hX hroot => ?_) hrows (fun _ h => h),
    fun hPt => Frame.ancestorCandidate_iff.mpr
      (held_candidate_of_rows_with D ht0 hth ht hy hrows (fun _ h => h) hPt)⟩
  have hcache := D.geometry.cache y i t ht0 hth ht hy
  have hheld : X ∈ (tr.state y i).fg.tree := by
    rcases hX with rfl | rfl
    exacts [hcache.2.1, hcache.1]
  exact Or.inl (D.coherent.1 ⟨y, i, t, ht0, ht, hy, hheld⟩ (genesis_held D) hroot ▸
    genesis_anc D)

/-- The bounded selected outage invariant starts at the initial cut. -/
theorem outage_lock_inv_zero_with : OutageLockInvWith D 0 := by
  have hv0 : OutageVoteInvWith D 0 := ⟨by intros; omega, by intros; omega⟩
  have hstate := fun y k t (hk : k ≤ 0) ht0 hth ht hy =>
    state_of_sources_with D (y := y) (i := k) (t := t) ht0 hth ht hy (by omega)
  refine ⟨hv0, by omega, ?_, by omega,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).1,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).2, by omega, by omega⟩
  intro y k t hk ht0 hth ht hy l hl
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  exact hv0.locks_compatible_at_with D (by omega) ht0 hth ht hy hl

/-- One cut of a protected base of label `j`: it stays protected at a call by the vote invariant,
at a cut of another node trivially, and starts from its arming update. -/
private theorem prot_succ_with {i : Nat} (hinv : OutageLockInvWith D i) {x : Fin sp.n} {j c : Nat}
    (hj : D.j₀ ≤ j + 1) (hjK : j ≤ D.j₀)
    (hF : tr.time (i + 1) ≤ horizon → x ∈ H (tr.time (i + 1)) →
      Compatible (tr.HonestBlocksAt H) (tr.state x (i + 1)).fg.F D.P)
    (base : x ∈ H (tr.time c) → Compatible (tr.HonestBlocksAt H) (tr.state x (c + 1)).fg.F D.P →
      c = i → FloorAt tr x (c + 1) D.P j (j + sp.k) ∨
        Anc (tr.HonestBlocksAt H) D.P (tr.state x (c + 1)).fg.F)
    (old : ∀ k, c < k → k ≤ i → tr.time k ≤ horizon → x ∈ H (tr.time k) →
      sp.slot (tr.time (k - 1)) ≤ j + sp.k → FloorAt tr x k D.P j (j + sp.k) ∨
        Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F) :
    ∀ k, c < k → k ≤ i + 1 → tr.time k ≤ horizon → x ∈ H (tr.time k) →
      sp.slot (tr.time (k - 1)) ≤ j + sp.k → FloorAt tr x k D.P j (j + sp.k) ∨
        Anc (tr.HonestBlocksAt H) D.P (tr.state x k).fg.F := by
  intro k hck hk hh hxk hkK
  rcases Nat.le_succ_iff.mp hk with hk | rfl
  · exact old k hck hk hh hxk hkK
  have hmono := D.hrun.time_mono (Nat.le_succ i)
  have hxi := D.hrun.antitone hmono hxk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hck with hci | rfl
  swap
  · exact base hxi (hF hh hxk) rfl
  have hp := old i hci le_rfl (hmono.trans hh) hxi ((AC.slot_mono sp (D.hrun.time_nonneg _)
    (D.hrun.time_mono (Nat.sub_le i 1))).trans hkK)
  by_cases hc : tr.IsCall x i
  · exact prot_step_of_votes_with D hinv.toOutageVoteInvWith hxi hc hj hkK (by omega)
      (hinv.viable x i _ le_rfl (D.hrun.time_nonneg i) (hmono.trans hh)
        (fun _ hk => D.hrun.time_mono hk.le) hxi) (hF hh hxk) hp
  · have heq := tr.state_succ_of_not (y := x) (k := i) (fun c h => hc ⟨c, h⟩)
    simpa only [FloorAt, heq] using hp

/-- One cut of the lock induction, with the result and late-vote steps supplied
by their separate counting and recursive-support arguments. -/
theorem outage_lock_inv_succ_with {i : Nat} (hinv : OutageLockInvWith D i)
    (hlate : ∀ y e, HVoteAt tr H y i e → D.j₀ + sp.k < e.msg.slot →
      VoteCompat (tr.HonestBlocksAt H) e.msg D.P)
    (hresult : OutageVoteInvWith D (i + 1) → ∀ y k, k < i + 1 →
      y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P) :
    OutageLockInvWith D (i + 1) := by
  have hrun := D.hrun
  have hvi : OutageVoteInvWith D (i + 1) := by
    refine ⟨fun x k hk e hv hs hsK hpre => ?_, fun x k hk e hv hs => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hinv.votes x k hk e hv hs hsK hpre
      by_cases hb : tr.time k ≤ D.b₀
      · exact D.hP.2.elim (vote_extends_genesis D · hv)
          fun hP => D.hpre.vote_extends D.P D.σ hP x k e hv hb hs
      · exact hinv.holder_vote_extends_at_with D (hpre.resolve_left hb) hv hsK (not_le.mp hb)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hinv.late x k hk e hv hs
      · exact hlate x e hv hs
  have hres := hresult hvi
  have hsrc : ∀ y k, k < i + 1 → y ∈ H (tr.time k) → ∀ ℓ C,
      AC.ToFGAt tr.projAC y k ℓ C → Compatible (tr.HonestBlocksAt H) C D.P := by
    intro y k hk hy ℓ C hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hinv.sources y k hk hy ℓ C hc
    · have hcall : tr.IsCall y k := ⟨_, projAC_callAt.mp hc.1⟩
      exact source_compatible_with D hy (hinv.locks_at_call le_rfl hy hcall)
        (hinv.caches_at_call le_rfl hy hcall).1 hc
  have hstate := fun y k t (hk : k ≤ i + 1) ht0 hth ht hy =>
    state_of_sources_with D (y := y) (i := k) (t := t) ht0 hth ht hy
      fun x c hc => hsrc x c (hc.trans_le hk)
  have hF := fun x hh hx => (hstate x (i + 1) _ le_rfl (hrun.time_nonneg _) hh
    (fun _ hk => hrun.time_mono hk.le) hx).1.1
  refine ⟨hvi, hres, fun y k t hk ht0 hth ht hy l hl => ?_, hsrc,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).1,
    fun y k t hk ht0 hth ht hy => (hstate y k t hk ht0 hth ht hy).2,
    fun x hx c ℓ hu hbase => prot_succ_with D hinv (by omega) (by omega) (hF x)
      (fun hxc hFc _ => ?_) (hinv.protPrev x hx c ℓ hu hbase),
    fun x hx c ℓ hu hbase => prot_succ_with D hinv (by omega) le_rfl (hF x)
      (fun hxc hFc hci => prot_of_coverBase_with D hx hxc hu
        (hinv.caches_at_call hci.le hxc ⟨_, projAC_callAt.mp hu.1⟩).1 hFc hbase)
      (hinv.protCover x hx c ℓ hu hbase)⟩
  · rcases Nat.le_succ_iff.mp hk with hk | rfl
    · exact hinv.locks y k t hk ht0 hth ht hy l hl
    · exact hvi.locks_compatible_at_with D hres ht0 hth ht hy hl
  · rcases prevBaseAt_iff.mp hbase with hroot | hlock
    · exact Or.inr (hroot.trans (F_step D hxc ⟨_, projAC_callAt.mp hu.1⟩))
    · exact prot_of_prevBase_with D hxc hu hFc hlock

/-- The selected cut induction, conditional on the separate late-vote and result
arguments. These obligations are theorem inputs, not primitive run assumptions. -/
theorem outage_lock_inv_at_with
    (hS5 : ∀ i, OutageLockInvWith D i → ∀ y e, HVoteAt tr H y i e →
      D.j₀ + sp.k < e.msg.slot → VoteCompat (tr.HonestBlocksAt H) e.msg D.P)
    (hresult : ∀ i, OutageVoteInvWith D i → ∀ y k, k < i →
      y ∈ H (tr.time k) → ∀ m C CV, AC.ResultAt tr.projAC y k m C CV →
      (m ≤ D.j₀ ∨ D.r ≤ m) → Compatible (tr.HonestBlocksAt H) C D.P) :
    ∀ i, OutageLockInvWith D i := by
  intro i
  induction i with
  | zero => exact outage_lock_inv_zero_with D
  | succ i ih => exact outage_lock_inv_succ_with D ih (hS5 i ih) (hresult (i + 1))

end Consensus.Goldilocks.Compose.Growing

end
