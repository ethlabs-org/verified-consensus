module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.ArmingSteps
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload)
open Blocks Shape

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **An armed ready source** on a node trace: the confirmed read `tip` of `y` at cut `i` and
clock `T`, a held origin above it (genesis, or an origin within `T` of a label `σ` more than `k`
labels before `j₀`), S-vote, and O1 at `j₀ − 1` and `j₀` for the holders `A₀`, when the gate is
within `hor`. -/
structure OutageArming (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (j₀ : Nat)
    (hor : Time) (A₀ : Set (Fin sp.n)) (y : Fin sp.n) (i : Nat) (T : Time) where
  tip : AC.Blk sp.n (List (FG.Att sp.n))
  origin : AC.Blk sp.n (List (FG.Att sp.n))
  σ : Nat
  /-- `tip` is the confirmed read of `y` at cut `i`, at clock `T`. -/
  tip_eq : tip = Regimes.readAfter tr y i T
  /-- The tip and the origin are held while honest, the tip below the origin. -/
  tip_held : tip ∈ tr.HonestBlocksAt H
  origin_held : origin ∈ tr.HonestBlocksAt H
  tip_anc : Anc (tr.HonestBlocksAt H) tip origin
  /-- Genesis tip (`origin := tip`), or an origin within `T`. -/
  armed : (tip.root = sp.genesisRoot ∧ origin = tip) ∨
    (OriginWithin tr H origin σ T ∧ σ + sp.k < j₀)
  /-- S-vote. -/
  votes : ∀ x k e, HVoteAt tr H x k e → σ < e.msg.slot → e.msg.slot ≤ j₀ →
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg origin
  /-- O1 at `j₀ − 1`. -/
  lockPrev : ∀ w ∈ A₀, origin.root ≠ sp.genesisRoot → sp.ts j₀ + 2 * sp.Δ ≤ hor →
    ∃ c ℓ, AC.UpdateAt tr.projAC w c (j₀ - 1) ℓ ∧
      (Anc (tr.HonestBlocksAt H) origin (tr.state w c).fg.F ∨
       ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc origin L ∧
         (⟨L.root, j₀ - 1, f, j₀ - 1 + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks)
  /-- O1 at `j₀`, given (F), (VA) outside root cover and (N) at the first `j₀` update. -/
  lockCover : ∀ w ∈ A₀, origin.root ≠ sp.genesisRoot → sp.ts j₀ + 6 * sp.Δ ≤ hor →
    ∃ c ℓ, AC.UpdateAt tr.projAC w c j₀ ℓ ∧
      (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k j₀ ℓ') ∧
      (Compatible (tr.HonestBlocksAt H) (tr.state w c).fg.F origin →
       (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F origin →
         ℓ.frame.AncestorCandidate origin) →
       (∀ x ∈ A₀, ∀ j e, HVoteAt tr H x j e → e.msg.slot = j₀ + 1 → j < c →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg origin) →
       Anc (tr.HonestBlocksAt H) origin (tr.state w c).fg.F ∨
       (∃ L f, ℓ.frame.Anc origin L ∧
          (⟨L.root, j₀, f, j₀ + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks))

/-- **Arming on a node trace**, on any execution law with a tick calendar, from store geometry
through `hor` and the Sleepy invariants through `min b₀ hor` and through `T`: a source honest at
its read `(i, T)` is armed from pre-start service, committee bounds through `hor`, the window
`[a, z]` and the holders `A₀` (awake throughout the window, retained at `z`, the rest of the
validators honest at `z` and awake in the window being the opponents `W`, outnumbered inside the
band committees). The Sleepy invariant up to `min b₀ hor` gives the tip on the chain of the
origins within `T`, S-vote, and O1 at `j₀ − 1` (`armed_lock_formed_with`) and at `j₀`
(`armed_lock_cover_with`, with the opponents `(H z)ᶜ ∪ W`). -/
theorem outage_arming_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {T b₀ hor a z : Time} {A₀ W : Set (Fin sp.n)}
    (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀)
    (hcall : ∀ x k, tr.IsCall x k → tr.time k ≤ hor)
    (store : ∀ b ≤ hor, Generic.HeldStoreGeometry b tr H)
    (service : SleepyServiceBefore tr H sp.Δ b₀)
    (hinv : SleepyInvariantUpTo tr H (min b₀ hor)) (hinvT : SleepyInvariantUpTo tr H T)
    (hBK : ∀ b ≤ hor, CommitteeBoundsFrom tr H K 0 b)
    (haj : a ≤ sp.ts ((coverLabel sp b₀ : Int) - sp.k))
    (hzj : ∀ d ≤ 6 * sp.Δ, sp.ts (coverLabel sp b₀) + d ≤ hor → sp.ts (coverLabel sp b₀) + d ≤ z)
    (hz : z ≤ hor) (hA₀ : A₀ ⊆ H z)
    (hawake : ∀ x ∈ A₀, ∀ u, a ≤ u → u ≤ z → tr.awake x u)
    (hclass : ∀ x u, a ≤ u → u ≤ z → x ∈ H z → tr.awake x u → x ∈ A₀ ∪ W)
    (hopp : ∀ m, coverLabel sp b₀ ≤ m → m ≤ coverLabel sp b₀ + sp.k → sp.ts m ≤ hor → b₀ ≤ hor →
      2 * (K.committee m ∩ ((H z)ᶜ ∪ W)).ncard < sp.committeeSize)
    {y : Fin sp.n} {i : Nat} (hR : Consensus.Goldilocks.Generic.HonestReadPoint tr H hor y i T) :
    Nonempty (OutageArming tr H (coverLabel sp b₀) hor A₀ y i T) := by
  classical
  obtain ⟨hy, ⟨hi, -⟩, hT0, hTh⟩ := hR
  have hΔ := sp.toParams.hΔ
  have hk2 := sp.two_le_k
  have hhor : 0 ≤ hor := hT0.trans hTh
  have hTs : T ≤ b₀ := by
    have : (0 : Time) ≤ (4 * sp.k + 6) * sp.Δ := by positivity
    linarith
  have hTb : T ≤ min b₀ hor := le_min hTs hTh
  have hsvc := service.mono (min_le_left b₀ hor)
  have hBKh := hBK hor le_rfl
  obtain ⟨htipU, hchain⟩ : Regimes.readAfter tr y i T ∈ tr.HonestBlocksAt H ∧
      OnOriginChainWithin tr H (Regimes.readAfter tr y i T) T :=
    SleepyKernel.confirmed_read_on_chain_at hU (store T hTh) hinvT hT0 hi le_rfl hy T
  by_cases htg : (Regimes.readAfter tr y i T).root = sp.genesisRoot
  · -- a genesis tip: every vote of a node honest at its cast extends it
    refine ⟨⟨_, _, 0, rfl, htipU, htipU, .refl, Or.inl ⟨htg, rfl⟩,
      fun x k e hve _ _ => ?_, fun w _ hg => absurd htg hg, fun w _ hg => absurd htg hg⟩⟩
    obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hve
    obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := SleepyKernel.cast_head_fcRoot_at run acRun hx ⟨hcx, hex⟩
    have hHdt : Hd ∈ (tr.state x k).fg.tree := by
      rw [SleepyKernel.frame_of_projAC_at run hx hcx] at hHd
      exact hHd.1
    have hg := SleepyKernel.genesis_anc_at (store hor le_rfl) (run.time_nonneg k)
      (hcall x k ⟨_, Compose.projAC_callAt.1 hcx⟩) (fun _ hq => run.time_mono hq.le) hx hHdt
    refine ⟨Hd, (SleepyKernel.frameIn_at run acRun hx hcx).2 hHd, hHdr, ?_⟩
    rw [hU.1 htipU hg.1 htg]
    exact hg.2
  obtain ⟨C, σ, hCw, htC⟩ := (onOriginChainWithin_iff.1 hchain).resolve_left htg
  have hCU : C ∈ tr.HonestBlocksAt H := by
    by_cases he : Regimes.readAfter tr y i T = C
    · exact he ▸ htipU
    · exact (htC.mem he).2
  have hσT : sp.ts σ ≤ T := by
    obtain ⟨x, k, CV, -, hkT, ⟨ℓ, hu, -⟩ | ⟨ℓ, A', -, hs, -⟩⟩ := originWithin_iff.1 hCw
    · have ht : tr.time k = sp.ts σ + 6 * sp.Δ := hu.2.2.1
      linarith
    · exact ((AC.ts_le_iff_le_slot sp (run.time_nonneg k) σ).2 (by
        have hs' : sp.slot (tr.time k) = σ := hs
        rw [hs'])).trans hkT
  obtain ⟨hσk, hkj⟩ := Compose.armed_label_lt hT0 hlag hσT
  have hCb := hCw.mono hTb
  obtain ⟨hg₁, hg₂⟩ := Compose.coverLabel_gates (sp := sp) (b₀ := b₀) (by
    have : (0 : Time) ≤ (4 * sp.k + 4) * sp.Δ := by positivity
    linarith)
  have hts1 : sp.ts ((coverLabel sp b₀ : Int) - sp.k) ≤
      sp.ts ((coverLabel sp b₀ : Int) - sp.k + 1) :=
    (AC.ts_le_iff _).2 (by omega)
  have hjI : ((coverLabel sp b₀ - 1 : Nat) : Int) = (coverLabel sp b₀ : Int) - 1 := by omega
  have hjk : sp.ts ((coverLabel sp b₀ : Int) - sp.k) ≤ sp.ts (coverLabel sp b₀) :=
    (AC.ts_le_iff _).2 (by omega)
  refine ⟨⟨_, C, σ, rfl, htipU, hCU, htC, Or.inr ⟨hCw, hσk⟩,
    fun x k e hve hσe hej => ?_, fun w hw hCg hhz => ?_, fun w hw hCg hhz => ?_⟩⟩
  · -- S-vote
    obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hve
    have hvt := (SleepyKernel.cast_head_fcRoot_at run acRun hx ⟨hcx, hex⟩).2
    have hts := (AC.ts_le_iff sp).2 (show (e.msg.slot : Int) ≤ coverLabel sp b₀ by
      exact_mod_cast hej)
    have hkh : tr.time k ≤ hor := hcall x k ⟨_, Compose.projAC_callAt.1 hcx⟩
    exact hinv.vote_extends C σ hCb x k e hve
      (le_min (by change tr.time k ≤ _ at hvt; linarith) hkh) hσe
  · -- O1 at `j₀ − 1`
    have hsz := hzj (2 * sp.Δ) (by linarith) hhz
    have hsz' : sp.ts ((coverLabel sp b₀ - 1 : Nat) : Int) + 6 * sp.Δ =
        sp.ts (coverLabel sp b₀) + 2 * sp.Δ := by
      rw [hjI]; simp only [AC.ACParams.ts]; ring
    have h1 : sp.k ≤ coverLabel sp b₀ - 1 := by omega
    have h2 : σ + sp.k ≤ coverLabel sp b₀ - 1 := by omega
    have h3 : a ≤ sp.ts (((coverLabel sp b₀ - 1 : Nat) : Int) - sp.k + 1) := by
      rw [hjI, show (coverLabel sp b₀ : Int) - 1 - sp.k + 1 = (coverLabel sp b₀ : Int) - sp.k by
        ring]
      exact haj
    exact armed_lock_formed_with run calendar acRun hU hKB (store _ (min_le_right _ _)) hinv hsvc
      hBKh hCb hCU hCg
      (hA₀ hw) hz (fun u hu₁ hu₂ => hawake w hw u hu₁ hu₂)
      (s := coverLabel sp b₀ - 1) h1 h2 h3 (hsz' ▸ hsz) (hsz' ▸ le_min hg₁ hhz)
  · -- O1 at `j₀`
    have hsz := hzj (6 * sp.Δ) le_rfl hhz
    have h1 : sp.k ≤ coverLabel sp b₀ := by omega
    have h2 : σ + sp.k ≤ coverLabel sp b₀ := by omega
    have hF : (H (sp.ts (coverLabel sp b₀) + 6 * sp.Δ))ᶜ ⊆ (H z)ᶜ ∪ W :=
      fun x hx => Or.inl fun hxz => hx (run.antitone hsz hxz)
    have hsh : b₀ ≤ hor := by linarith
    have hq1 : sp.ts ((coverLabel sp b₀ + 1 : Nat) : Int) ≤ hor := by
      have h := hhz
      simp only [AC.ACParams.ts] at h ⊢; push_cast; linarith
    exact armed_lock_cover_with run calendar acRun hU (store hor le_rfl) hKB hinv hsvc hBKh hCb hCg
      (hA₀ hw) hz (fun u hu₁ hu₂ => hawake w hw u hu₁ hu₂)
      (s := coverLabel sp b₀) h1 h2 (haj.trans hts1) hsz
      (le_min hg₁ (by linarith)) hhz A₀ _ hF
      (hopp _ (by omega) (by omega) hq1 hsh)
      fun x j e hve hx hes hjt => by
        by_cases hxz : x ∈ H z
        · obtain ⟨hxj, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hve
          have hxs := (SleepyKernel.castAt_spec_at run acRun hxj ⟨hcx, hex⟩).2.1
          have hjs : sp.ts ((coverLabel sp b₀ + 1 : Nat) : Int) ≤ tr.time j :=
            (AC.ts_le_iff_le_slot _ (run.time_nonneg j) _).2 (by
              rw [← hes]; exact_mod_cast hxs.le)
          have hjk' : sp.ts ((coverLabel sp b₀ : Int) - sp.k) ≤
              sp.ts ((coverLabel sp b₀ + 1 : Nat) : Int) :=
            (AC.ts_le_iff _).2 (by omega)
          have haw := run.awake_of_call x j hxj ⟨_, Compose.projAC_callAt.1 hcx⟩
          rcases hclass x _ (by linarith) (hjt.trans hsz) hxz haw with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hxz)

end Consensus.Goldilocks.Compose.Growing

end
