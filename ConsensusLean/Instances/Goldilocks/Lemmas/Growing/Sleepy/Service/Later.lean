module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Adopt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: an update from slot `s` on adopts the proposal

After the update of any slot `s' ≥ s` (at `d = t_{s'} + 6Δ`) of a node honest then, through `b`, its
record names a block extending the proposal `P` of slot `s` (by a proposer honest at `t_s + Δ`), or
its `Σ.F` extends `P` (`later_update_adopts_at`), for any quorum rule under `FaultyFail`. Every
honest slot-`s'` vote extends `P` (`votes_extend_proposal_at`) and `P` is compatible with `Σ.F`, so
the slot-`s'` voters still honest at `d` outnumber the committee members compromised by `d` for `P`
(`update_adopts_extended_from`). No update of another node is needed.

`update_of_awake_joined_at`: a validator honest, awake and joined at `t_s + 6Δ` runs the update of
slot `s` there. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **A validator honest, awake and joined at `t_s + 6Δ` runs the update of slot `s` there** (the
static `update_of_awake_joined` on the prefix through `t_s + 6Δ`). -/
theorem update_of_awake_joined_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n}
    {s : Nat} (hx : x ∈ H (sp.ts s + 6 * sp.Δ)) (hw : tr.awake x (sp.ts s + 6 * sp.Δ))
    (hj : tr.JoinedAt x (sp.ts s + 6 * sp.Δ)) :
    ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ := by
  have hd : (0 : Time) ≤ sp.ts s + 6 * sp.Δ := by
    have := ts_natCast_nonneg (sp := sp) s
    linarith [sp.toParams.hΔ]
  obtain ⟨k, ℓ, hu⟩ := Compose.update_of_awake_joined (hrun.upTo hd) hx ⟨hw, le_rfl⟩
    (joinedAt_upTo hj)
  rw [RunTrace.upTo_projAC] at hu
  exact ⟨k, ℓ, ((AC.upTo_updateAt hrun.time_mono).1 hu).2⟩

/-- **A later update adopts a block `P` extended by its slot's honest votes** (`s' > slot P`),
under the service from `a ≤ t_{s'}` with its catch-up before `a + κ ≤ t_{s'} + 2Δ` and the counts
from `σ₀ ≤ s'`, charged at the update's cut `d = t_{s'} + 6Δ`: given that `P` is compatible with
`Σ.F`, that every honest slot-`s'` vote extends `P`, and that no result of the update is vetoed:
after the update, `Σ.F` extends `P`, or the record names a block of the update's frame extending
`P`. When `P ⪯ Σ.F`, the first disjunct holds; otherwise the slot-`s'` voters still honest at `d`
have votes extending `P`, held and resolved at the update, so `P` is in the frame with a strict
majority, the deepest majority block above `Σ.F` extends it, and the record moves to it or keeps a
deeper one. -/
theorem update_adopts_extended_from {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {P : AC.Blk sp.n (List (FG.Att sp.n))}
    {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀))
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b) (hσ₀ : σ₀ ≤ s')
    (ha : a ≤ sp.ts s') (hκ : a + κ ≤ sp.ts s' + 2 * sp.Δ)
    (hFc : Compatible (tr.HonestBlocksAt H) P (tr.state y k₀).fg.F)
    (hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s' →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hnv : ∀ C, AC.getConfirmation sp (tr.state y k₀).ac ℓ.frame s' = some C →
      ¬ AC.conflictsWithLock sp (tr.state y k₀).ac.locks ℓ.frame (tr.time k₀) C) :
    Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F ∨
      ∃ E ∈ ℓ.frame.tree, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) P E :=
  SleepyKernel.update_adopts_extended_from hrun stock_tickCalendar
    (goldilocks_ac_projection_from hrun hnc) (honestBlocksAt_coherent hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc b) hsync hKB hBK hy hu hb hσ₀ ha hκ hFc hext hnv

/-- **An update of any slot `s' ≥ s` adopts the proposal** of slot `s`, through `b`. -/
theorem later_update_adopts_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {y : Fin sp.n} {k₀ s' : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀)) (hss : s ≤ s')
    (hu : AC.UpdateAt tr.projAC y k₀ s' ℓ) (hb : tr.time k₀ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (k₀ + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) P E ∨
        Anc (tr.HonestBlocksAt H) P (tr.state y (k₀ + 1)).fg.F) := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time k₀ = sp.ts s' + 6 * sp.Δ := hu.2.2.1
  have hts := (AC.ts_le_iff sp).2 (show (s : Int) ≤ s' by exact_mod_cast hss)
  have hsb : sp.ts s + sp.Δ ≤ b := by linarith
  have hk : tr.time k = sp.ts s := by rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hPU := proposal_honest_at hrun hnc (hrun.antitone (by rw [hk]; linarith) hp) hP
  have h0 := hrun.time_nonneg k₀
  have hle : ∀ q < k₀ + 1, tr.time q ≤ tr.time k₀ := fun q hq => hrun.time_mono (by omega)
  have hle' : ∀ q < k₀, tr.time q ≤ tr.time k₀ := fun q hq => hrun.time_mono hq.le
  have hst := (SleepyKernel.stock_geometry hrun hnc b).cache y k₀ _ h0 hb hle' hy
  have hFc := (hinv.caches y k₀ _ h0 hle' hb hy).1.compatible_of_origins hrun hnc hPU
    (proposal_compatible_origins_at hrun hnc hsync hF hinv hp hP hPs hsb hKB hBK)
    (mem_honestBlocksAt hrun hy hst.1)
  rcases update_adopts_extended_from hrun hnc (hsync.toFrom hrun) hKB hBK hy hu hb
      (Nat.zero_le _) (ts_natCast_nonneg _)
      (by rw [zero_add]; exact add_nonneg (ts_natCast_nonneg _) (by linarith)) hFc
      (fun x j e hv hes => votes_extend_proposal_at hrun hnc hsync hF hinv hp hP hPs hsb hKB hBK
        s' hss x j e hv hes (by
          obtain ⟨hx, ℓx, hc⟩ := hVoteAt_iff.1 hv
          have h := (cast_head_fcRoot_at hrun hnc hx hc).2
          rw [hes] at h
          linarith))
      (fun C hC => result_not_vetoed_at hrun hnc hb0 hinv hy hu hb hC) with
    hPF | ⟨E, hE, hEr, hPE⟩
  · obtain ⟨E, hE, hEr, -⟩ := hinv.record y (k₀ + 1) _ h0 hle hb hy
    exact ⟨E, ⟨y, k₀ + 1, _, h0, hle, hy, hE⟩, hEr, Or.inr hPF⟩
  · exact ⟨E, (frameIn_at hrun hnc hy hu.1).2 hE, hEr, Or.inl hPE⟩

end Consensus.Goldilocks.Compose.Growing

end
