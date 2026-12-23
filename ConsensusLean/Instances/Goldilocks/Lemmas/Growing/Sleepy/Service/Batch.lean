module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the honest batch at an update

At the update of slot `s` (at `t_s + 6Δ`) of a node honest then, the batch is the slot-`s` votes of
the validators honest at their vote and still honest at the update (the voters
`VotersAt s (t_s + 6Δ)` of the update's count):

* `update_restarts_at`: the updater's restarts up to its update are at or before `t_s`;
* `honest_batch_at_update_from`: when every honest slot-`s` vote
  names a block `P` of the update's frame, each such vote is in the updater's pool, resolved before
  `t_s + 2Δ`, under the service from `a ≤ t_s` with its catch-up before `a + κ ≤ t_s + 2Δ`
  (`SleepyServiceFrom`; `SleepyKernel.honest_vote_at_update_by`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The restarts of a node honest at its update of slot `s` (joined), up to the update, are at or
before `t_s`. -/
theorem update_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {k₀ s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time k₀)) (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) :
    ∀ k ≤ k₀, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s := by
  intro k hk hrk
  have hd := hrun.time_nonneg k₀
  exact Compose.update_restarts (acRun_upTo hrun hnc hd).localRun hy
    ((AC.upTo_updateAt hrun.time_mono).2 ⟨le_rfl, hu⟩) k hk
    ((ACTrace.upTo_restartAt (tr := tr.projAC)).2 ⟨hrun.time_mono hk, hrk⟩)

/-- **The honest batch at an update, under service from `a`** (`SleepyServiceFrom`, with
`a ≤ t_s` and `a + κ ≤ t_s + 2Δ`): at the update of slot `s` of a node honest then, through `b`,
when every slot-`s` vote of a node honest at its vote names `P ∈ Φ`, every such vote of a
validator still honest at the update is in the updater's pool, resolved before `t_s + 2Δ`. -/
theorem honest_batch_at_update_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y : Fin sp.n} {k₀ s : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time k₀))
    (hu : AC.UpdateAt tr.projAC y k₀ s ℓ) (hb : tr.time k₀ ≤ b) (ha : a ≤ sp.ts s)
    (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (hPt : P ∈ ℓ.frame.tree)
    (hall : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → e.msg.head = P.root) :
    ∀ x j e, HVoteAt tr H x j e → x ∈ H (tr.time k₀) → e.msg.slot = s →
      e.msg ∈ (tr.projAC.state y k₀).pool s ∧
        AC.resolutionTime (tr.projAC.state y k₀) ℓ.frame e.msg <
          AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  intro x j e hv hxd hes
  have ht : tr.time k₀ = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have acRun := goldilocks_ac_projection_from hrun hnc
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at hrun acRun hy hu.1
  exact (SleepyKernel.honest_vote_at_update_by hrun acRun hsync hy hu
    (by linarith [sp.toParams.hΔ]) ha hκ (hHB hPt) ((hΦ.rooted.2 P hPt).mono hHB) hv hxd hes
    (hall x j e hv hes)).2

end Consensus.Goldilocks.Compose.Growing

end
