module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.LockVeto

public section

/-! # Optimistic inclusion: no live lock conflicts with the proposal

The proposal `P` of slot `s` by a proposer honest at `t_s + Δ` is compatible with every origin
within any horizon `b ≥ t_s + Δ` (`proposal_compatible_origins_at`), so at an optimistic check point
no live lock conflicts with `P` (`proposal_not_conflicts_point_at`): stored locks do not veto such a
block (`stored_lock_compatible`), and the read point's locks lie below stored ones or below the
call's own fast lock.

Every step is proved. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- **No live lock conflicts with the proposal at an optimistic check point** of a node honest then,
at a cut through `b ≥ t_s + Δ`, at a positive slot, when
the proposal is in the call's frame and the fast locks written by the call's own earlier checks
are compatible with it (`hbelow`). A receipt's point keeps the stored locks; an own vote's read
point holds locks below stored ones or below the call's own fast lock
(`readPoint_locks_provenance_strict`). -/
theorem proposal_not_conflicts_point_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hF : FaultyFail tr H b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) (hsb : sp.ts s + sp.Δ ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓ : ACLabel (goldilocksNode sp)}
    {A : AC.ACState sp.n} (hpt : AC.OptimisticPoint tr.projAC y j ℓ A) (hb : tr.time j ≤ b)
    (hPt : P ∈ ℓ.frame.tree) (hpos : 0 < sp.slot (tr.time j))
    (hbelow : ∀ D CV, AC.OptimisticLockAt tr.projAC y j (sp.slot (tr.time j)) D CV →
      Compatible (tr.HonestBlocksAt H) D P) (t : Time) :
    ¬ AC.conflictsWithLock sp A.locks ℓ.frame t P := by
  have hcoh := honestBlocksAt_coherent hrun hnc
  have hΦ := frameIn_at hrun hnc hy hpt.1
  have hst := stored_lock_compatible hrun hnc hb0 hinv hy hpt.1 hb
    (proposal_compatible_origins_at hrun hnc hsync hF hinv hp hP hPs hsb hKB hBK) hPt
  rw [← projAC_state_at hrun hy] at hst
  apply not_conflicts_of_compatible hrun hnc hΦ.1 hΦ.2 hPt _ t
  have hc := hpt.1
  obtain ⟨-, ⟨m, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨e, he, rfl⟩⟩ := hpt
  · rw [AC.admitVote_locks_eq]; exact hst
  · rw [AC.blockReceipt_locks]; exact hst
  rw [AC.admitVote_locks_eq]
  have hd := hrun.time_nonneg j
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ℓ e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  intro l' hl' B₀ hB₀ hB₀r
  obtain ⟨B', hB', hB'r, h⟩ :=
    AC.readPoint_locks_provenance_strict (acRun_upTo hrun hnc hd) hy hc' hpos l' hl'
  obtain rfl : B' = B₀ := hΦ.1.coherent.1 hB' hB₀ (hB'r.trans hB₀r.symm)
  -- compatibility with `P` passes to ancestors
  have down : ∀ {X Y}, Anc (tr.HonestBlocksAt H) X Y → Compatible (tr.HonestBlocksAt H) P Y →
      Compatible (tr.HonestBlocksAt H) P X := by
    rintro X Y hXY (h | h)
    · exact AC.anc_total hcoh h hXY
    · exact Or.inr (hXY.trans h)
  rcases h with ⟨l, hl, B, hB, hBr, hA⟩ | ⟨B, CV, ho, -, hA⟩
  · rw [projAC_upTo_state hrun le_rfl] at hl
    exact down (hA.mono hΦ.2) (hst l hl B hB hBr)
  · obtain ⟨-, ho⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp ho
    exact down (hA.mono hΦ.2) (hbelow B CV ho).symm

end Consensus.Goldilocks.Compose.Growing
