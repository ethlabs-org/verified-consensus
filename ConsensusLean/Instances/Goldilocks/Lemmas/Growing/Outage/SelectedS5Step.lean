module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedMono
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.HolderReady
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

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

/-- **Selected G4**: at a vote of slot `q + 1 ≥ r + 1` above `Σ.F` by `y` honest at its cut `i`,
with receiver service from `b₁` and an extending vote of slot `q`, the protected block `P` is
viable. A frozen head above `P` is the witness:

* top frame (`h_max = h_j + 1`): the extending vote's head when `Σ.J ⪯ P`; otherwise the retained
  crossing certificate of the justifying block at height `h_j` names `Σ.J` itself (its entry
  there), so its supported source, and the frozen head above it, lie above `Σ.J`;
* wider frame (`h_j + 1 < h_max`): the extending vote's head when it is high enough; otherwise the
  entry of the `h_max` carrier at `h_max − 1` is higher than `P`, so it lies above `P` (its source
  is compatible with `P`), and the frozen head above its source is at height at least
  `h_max − 1`. -/
private theorem viable_at_vote {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1)
    (hg : D.b₁ ≤ sp.ts q + sp.Δ) (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) :
    AC.ViableAtVote ℓ e (q + 1) D.P := by
  have hU := D.coherent
  have hd := D.hrun.time_nonneg i
  have hcall : tr.IsCall y i := ⟨_, projAC_callAt.mp hc.1⟩
  have hh := D.call_le_horizon y i hcall
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => D.hrun.time_mono hk.le
  have hcaches := hinv.caches_at_call le_rfl hy hcall
  have hfr := SleepyKernel.frame_of_projAC_at D.hrun hy hc.1
  have hFℓ : ℓ.frame.F = (tr.state y i).fg.F := by rw [hfr]; rfl
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => SleepyKernel.mem_honestBlocksAt D.hrun hy hX
  have lift := D.geometry.lift_anc y i _ hd hh ht hy
  have height := D.geometry.height y i _ hd hh ht hy
  have chain := D.geometry.chain y i _ hd hh ht hy
  have hjm := D.geometry.hj_lt_hmax y i _ hd hh ht hy
  obtain ⟨-, hJt, -, ⟨Z, hZ, hZJ, hZj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    D.geometry.cache y i _ hd hh ht hy
  have hsrc := rows_supported_at_with D hinv hy hc hs
  -- the head of an earlier vote extending a block above `P` is frozen
  have frozen : ∀ S, Anc (tr.HonestBlocksAt H) D.P S → (∃ x k e', HVoteAt tr H x k e' ∧
      e'.msg.slot ≤ q ∧ AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S) →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
        W ∈ (tr.state y i).fg.tree ∧ Anc (tr.HonestBlocksAt H) S W := by
    rintro S hPS ⟨x, k, e', hv, hs', Hd, hHd, hHdr, hSHd⟩
    have hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd := hFℓ ▸ hFP.trans (hPS.trans hSHd)
    have hW := SleepyKernel.accepted_voter_tree_at D.acRun hy hc hs hHd
      (honest_head_accepted_after_at_with D hS hg hy hc hs hv hs' hHd hHdr hFHd) hFHd
    have hWt := hW.1
    rw [hfr] at hWt
    exact ⟨Hd, hW, hWt.1, hSHd⟩
  -- an entry lies below the source that names it
  have source : ∀ {E S : AC.Blk sp.n (List (FG.Att sp.n))} {s : Time}, 0 ≤ s →
      s ≤ tr.time i → E ∈ (tr.state y i).fg.tree →
      IsHonestSourceAt tr H S E.root s → Anc (tr.HonestBlocksAt H) E S := by
    intro E S s hs0 hst hE hSs
    obtain ⟨z, kz, hz, hkz, hSt, hST⟩ := isHonestSourceAt_iff.mp hSs
    obtain ⟨⟨E', hE', hEr, hES, _, _⟩, _⟩ :=
      D.geometry.entry z kz s hs0 (hst.trans hh) hkz hz S hSt
    have subz : (tr.state z kz).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun Z hZ => ⟨z, kz, s, hs0, hkz, hz, hZ⟩
    obtain rfl : E' = E := hU.1 (subz hE') (sub hE) (hEr.trans hST)
    exact hES.mono subz
  obtain ⟨Hx, hHx, hHxt, hPHx⟩ := frozen D.P .refl hw
  have hK2 : ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
      Anc (tr.HonestBlocksAt H) D.P W ∧ (tr.state y i).fg.IsViable W := by
    by_cases htop : (tr.state y i).fg.hmax = (tr.state y i).fg.hj + 1
    · obtain ⟨W, hW, hWt, hPW, hJW⟩ : ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
          W ∈ (tr.state y i).fg.tree ∧ Anc (tr.HonestBlocksAt H) D.P W ∧
            Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J W := by
        rcases hcaches.2 with hJP | hPJ
        · exact ⟨Hx, hHx, hHxt, hPHx, hJP.trans hPHx⟩
        rcases D.geometry.J_self_entry y i _ hd hh ht hy with ⟨hgen, -⟩ | ⟨hJh, hJT⟩
        · exact ⟨Hx, hHx, hHxt, hPHx, hgen ▸
            ((D.geometry.genesis y i _ hd hh ht hy).2.2.2.2 Hx hHxt).mono sub⟩
        have hJ1 := (chain _ hJt).1
        obtain ⟨E, hE, hEZ, hEh, hET, s, hs0, hst, S, ⟨-, hsup⟩, hSs⟩ :=
          crossing_source_with D hd hh ht hy hsrc hZ (j := (tr.state y i).fg.hj)
            (by omega) (hZj ▸ (chain Z hZ).2.1)
        obtain rfl : E = (tr.state y i).fg.J := by
          have same : ∀ {A B}, Anc (tr.HonestBlocksAt H) A B → A ∈ (tr.state y i).fg.tree →
              B ∈ (tr.state y i).fg.tree →
              ((tr.state y i).fg.σ B.root).h = ((tr.state y i).fg.σ A.root).h →
              ((tr.state y i).fg.σ A.root).Th = A.root →
              ((tr.state y i).fg.σ B.root).Th = B.root → A = B := fun hAB hA hB hh hTA hTB =>
            hU.1 (sub hA) (sub hB)
              (hTA.symm.trans (((height _ _ (lift _ _ hAB hB)).2 hh).symm.trans hTB))
          obtain ⟨Xj, hXj, hXjr, hXjZ, -⟩ := D.geometry.J_entry y i _ hd hh ht hy Z hZ
          obtain rfl : Xj = (tr.state y i).fg.J := hU.1 (sub hXj) (sub hJt) (hXjr.trans hZJ)
          rcases Anc.total hU (hEZ.mono sub) (hXjZ.mono sub) with h | h
          · exact same h hE hJt (hJh.trans hEh.symm) hET hJT
          · exact (same h hJt hE (hEh.trans hJh.symm) hJT hET).symm
        have hJS := source hs0 hst hE hSs
        obtain ⟨W, hW, hWt, hSW⟩ := frozen S (hPJ.trans hJS) hsup
        exact ⟨W, hW, hWt, hPJ.trans (hJS.trans hSW), hJS.trans hSW⟩
      have hJW := lift _ _ hJW hWt
      have hJWh := (height _ _ hJW).1
      have hjJ : (tr.state y i).fg.hj ≤ ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h := by
        rcases D.geometry.J_self_entry y i _ hd hh ht hy with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
      exact ⟨W, hW, hPW, or_iff_not_imp_left.2 fun h => ⟨by omega, Or.inr hJW⟩⟩
    · have viable : ∀ W, (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ W.root).h →
          (tr.state y i).fg.IsViable W := fun W hW =>
        or_iff_not_imp_left.2 fun h => ⟨by omega, Or.inl (by omega)⟩
      by_cases hle : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ Hx.root).h
      · exact ⟨Hx, hHx, hPHx, viable Hx hle⟩
      have hPHx' := lift _ _ hPHx hHxt
      have hPt : D.P ∈ (tr.state y i).fg.tree := by
        by_cases he : D.P = Hx
        · exact he ▸ hHxt
        · exact (Anc.mem hPHx' he).1
      have hPh := (height _ _ hPHx').1
      obtain ⟨E, hE, -, hEh, -, s, hs0, hst, S, ⟨hSP, hsup⟩, hSs⟩ :=
        crossing_source_with D hd hh ht hy hsrc hX (j := (tr.state y i).fg.hmax - 1)
          (by have := (chain Hx hHxt).1; omega) (by omega)
      have hES := source hs0 hst hE hSs
      have hPS := ((compatible_of_anc_left hU hES hSP).resolve_left fun h => by
        have := (height _ _ (lift _ _ h hPt)).1
        omega).trans hES
      obtain ⟨W, hW, hWt, hSW⟩ := frozen S hPS hsup
      have hEW := (height _ _ (lift _ _ (hES.trans hSW) hWt)).1
      exact ⟨W, hW, hPS.trans hSW, viable W (by omega)⟩
  rcases vote_viable_at_with D hy hc hcaches (Or.inl (hs ▸ hK2)) with h | h
  · exact Or.inl (hs ▸ h)
  · exact Or.inr (Anc.antisymm hU h (hFℓ ▸ hFP) ▸ .refl)

/-- The selected inner cut induction: every restored honest vote extends the
protected prefix, by root cover or the earlier slot's carried batch; the vote is viable by the
selected G4 (`viable_at_vote`). -/
theorem outage_s5_inner_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInvWith D i) :
    ∀ k ≤ i, ∀ y e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  have hrun := D.hrun
  have hΔ := sp.toParams.hΔ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hki y e hv hrs
  obtain ⟨q, hs⟩ : ∃ q, e.msg.slot = q + 1 := ⟨e.msg.slot - 1, by omega⟩
  have hrq : D.r ≤ q := by omega
  have hinvk := hinv.mono hki
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.mp hv
  have hd := hrun.time_nonneg k
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.mp hc.1⟩
  have hsl := (SleepyKernel.castAt_spec_at hrun D.acRun hy hc).2.1
  obtain ⟨⟨Hd, hHd, hHdr, hFHd⟩, htk'⟩ := SleepyKernel.cast_head_fcRoot_at hrun D.acRun hy hc
  have hΦU := (SleepyKernel.frameIn_at hrun D.acRun hy hc.1).2
  have hFℓ : ℓ.frame.F = (tr.state y k).fg.F := by
    rw [SleepyKernel.frame_of_projAC_at hrun hy hc.1]; rfl
  have hL := readPoint_liveLockBlocks_compatible_at_with D hinvk hy hc (by omega) .refl
  have htk1 := (AC.ts_le_iff_le_slot sp hd (q + 1 : Nat)).mpr (by omega)
  have hts := AC.ts_succ (sp := sp) q
  rw [hs] at htk'
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by linarith [D.hr.1, ts_le_ts (sp := sp) hrq]
  rcases (hinvk.caches_at_call le_rfl hy hcallk).1 with hFP | hPF
  swap
  · exact ⟨Hd, hΦU hHd, hHdr, hPF.trans (hFℓ ▸ hFHd.mono hΦU)⟩
  have hcarry : ∀ SX : Set (Fin sp.n), (∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' →
      e'.msg.slot = q → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) →
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e q
        {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = q} := by
    refine fun SX hall => carryAt_after_at_with D (hS y) hg hy hc hs ?_
    rintro v ⟨x, hx, j, e', hve, rfl, hvs⟩
    obtain ⟨Hd, hHd, hHdr, hPHd⟩ := hall x hx j e' hve hvs
    exact ⟨x, j, e', hve, rfl, hvs, Hd, hHd, hHdr, hFℓ ▸ hFP.trans hPHd⟩
  have hviab : ∀ {x j e'}, HVoteAt tr H x j e' → e'.msg.slot = q →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P → AC.ViableAtVote ℓ e (q + 1) D.P :=
    fun hve hvs hext =>
      viable_at_vote D hinvk hy (hS y) hc hs hg hFP ⟨_, _, _, hve, hvs.le, hext⟩
  rcases hrq.lt_or_eq with hrq' | rfl
  · have hall : ∀ x j e', j < k → HVoteAt tr H x j e' → e'.msg.slot = q →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P := fun x j e' hjk hve hvs =>
      ih j hjk (by omega) x e' hve (by omega)
    have hBK := D.hBK (tr.time k) ⟨y, k, hy, hcallk, le_rfl⟩
    have hcount := faults_lt_voters_with D hBK (s := q) (d := tr.time k)
      (Nat.zero_le _) (by linarith) le_rfl (by linarith)
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨_, j, e', hve, hvs⟩ := votersAt_iff.mp hx
    exact vote_extends_of_batch_at_with D hBK (Nat.zero_le _) hy hc hs le_rfl
      (hviab hve hvs (hall x j e' (vote_cut_lt_with D hve hvs htk1).2 hve hvs)) hall
      (by
        have h := hcarry Set.univ fun x _ j e' hve hvs =>
          hall x j e' (vote_cut_lt_with D hve hvs htk1).2 hve hvs
        simpa only [Set.mem_univ, true_and] using h) hL
  · have hσ := D.hσ
    have hrk := D.hrk
    have hrK := ts_le_ts (sp := sp) hrk.2
    have hjr := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r by omega)
    have hkz : tr.time k ≤ D.z := D.hzc _ (by linarith) ⟨y, k, hy, hcallk, le_rfl⟩
    have hall : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∀ j e', HVoteAt tr H x j e' →
        e'.msg.slot = D.r → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P :=
      fun x hx j e' hve hvs =>
        hinvk.votes x j (vote_cut_lt_with D hve hvs htk1).2 e' hve (by omega) (by omega)
          (Or.inr hx.2)
    have hcallr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
        sp.ts D.r + sp.Δ ≤ tr.time i := ⟨y, k, hy, hcallk, by linarith⟩
    have hco := D.hopponentsK D.r (by omega) hrk.2 ⟨y, k, hy, hcallk, by linarith⟩
    have hSXv : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∃ j e', HVoteAt tr H x j e' ∧
        e'.msg.slot = D.r := by
      intro x hx
      obtain ⟨haw, hjn⟩ := restored_holder_ready D hx.2 hcallr
      obtain ⟨j, e', hve, hvs, _⟩ := vote_of_awake_joined_at_with D
        (hrun.antitone (D.hzc _ (by linarith) hcallr) (D.hA₀ hx.2)) hx.1 haw hjn
      exact ⟨j, e', hve, hvs⟩
    have hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time k) → e'.msg.slot = D.r →
        x ∈ D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := by
      intro x j e' hve _ hvs
      have hjk := (vote_cut_lt_with D hve hvs htk1).2
      obtain ⟨hxj, ℓ', hcj⟩ := hVoteAt_iff.mp hve
      have hslot := (SleepyKernel.castAt_spec_at hrun D.acRun hxj hcj).2.1
      have htj := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) D.r).mpr (by omega)
      refine ⟨hvs ▸ (D.facts.hGate _ (hrun.time_nonneg j) x hxj j
        (fun _ hk => hrun.time_mono hk.le) _).1
          (SleepyKernel.mayVote_of_castAt_at hrun D.acRun hxj hcj), ?_⟩
      by_cases hxz : x ∈ H D.z
      · exact (D.hawake x (tr.time j) (by linarith [D.ha])
          ((hrun.time_mono hjk.le).trans hkz) hxz
          (hrun.awake_of_call x j hxj ⟨_, projAC_callAt.mp hcj.1⟩)).imp_right Or.inr
      · exact Or.inr (Or.inl hxz)
    have hcount : (D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W))).ncard <
        2 * (D.K.committee D.r ∩ D.A₀).ncard := by
      rw [Set.inter_union_distrib_left]
      have := Set.ncard_union_le (D.K.committee D.r ∩ D.A₀)
        (D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W))
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hco).ne'
    obtain ⟨j, e', hve, hvs⟩ := hSXv x hx
    exact vote_extends_of_counted_batch_at_with D hy hc hs
      (hviab hve hvs (hall x hx j e' hve hvs)) (fun x hx => hrun.antitone hkz (D.hA₀ hx.2))
      hSXv hall hW (fun x hx => ⟨hx.1, Or.inr (Or.inl fun hxz => hx.2 (hrun.antitone hkz hxz))⟩)
      hcount (hcarry (D.K.committee D.r ∩ D.A₀) hall) hL

/-- Compatibility after the lock lifetime follows from the restored vote walk. -/
theorem outage_s5_step_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInvWith D i) {y : Fin sp.n}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H y i e)
    (hs : D.j₀ + sp.k < e.msg.slot) : VoteCompat (tr.HonestBlocksAt H) e.msg D.P := by
  have hrk := D.hrk
  exact (outage_s5_inner_at_with D hS i hinv i le_rfl y e hv (by omega)).voteCompat

/-- All restored honest votes extend the protected prefix. -/
theorem restored_votes_extend_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i) :
    ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P :=
  fun y k e hv hs => outage_s5_inner_at_with D hS k (hinv k) k le_rfl y e hv hs

end Consensus.Goldilocks.Compose.Growing

end
