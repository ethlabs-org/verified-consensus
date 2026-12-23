module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Confirmed
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee

public section

/-! # The next result above a clean optimistic source, under growing faults

A clean optimistic source, written by a node honest at its write, above the finalized block of the
next update of a node honest at that update, is extended by its result.

The source's retention (`fast_source_votes_before_at`) makes every honest vote of the next slot
extend it, and an update whose slot's honest votes all extend a block above its finalized block
confirms a block above it (`SleepyKernel.update_confirms_extended_from`). -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

set_option linter.unusedVariables false in
/-- A clean optimistic source above the next update's finalized block is extended by that
update's result. -/
theorem optimistic_next_result_of_floor_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s j : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time j))
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b)
    {ell : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y j (s + 1) ell)
    (hjb : tr.time j ≤ b) (hgu : AC.gbar g + 4 * sp.Δ ≤ sp.ts (s + 1 : Nat))
    (hR : drainTime sp a ≤ sp.ts (s + 1 + 1 : Nat))
    (hFB : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    ∃ D DV, AC.ResultAt tr.projAC y j (s + 1) D DV ∧ Anc (tr.HonestBlocksAt H) B D := by
  have hΔ := sp.toParams.hΔ
  have hgz := ProtocolBlocks.lt_cutZ sp g
  have hk := sp.two_le_k
  have htime : tr.time j = sp.ts (s + 1 : Nat) + 6 * sp.Δ := hu.2.2.1
  have hbounds : Compose.Growing.CommitteeBoundsFrom tr H (Generic.dictOfTime sp cm) (s + 1)
      b := by
    refine ⟨fun m c hm h1 hcb _ => ?_, fun m c hm h0 hcb _ => ?_⟩
    all_goals have hcut := hp.clean_window_timing_at (s := m) (by omega) m (by omega)
    · exact KernelProof.faultBoundK_late_at hp (by linarith) (by linarith) (by linarith) h1 hcb
    · rw [hp.committeeFacts.hsize m]
      exact hp.committee_cs2_at (by linarith) (h0.trans hcb) (by linarith [AC.gbar_nonneg g]) hcb
  -- every slot-`s + 1` vote, cast by the update, extends the source
  have hext : ∀ z q e, Compose.Growing.HVoteAt tr H z q e → e.msg.slot = s + 1 →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
    intro z q e hv hes
    obtain ⟨hz, ellq, hcast⟩ := Compose.Growing.hVoteAt_iff.1 hv
    have hq := (Compose.Growing.cast_time_at hp.run hp.noColl hz hcast).2
    rw [hes] at hq
    exact hp.fast_source_votes_before_at hx (Or.inr hop) (by omega) hrb q (by linarith) z hz
      ellq e hcast (by omega)
  obtain ⟨D, hD, hBD⟩ := Compose.Growing.SleepyKernel.update_confirms_extended_from hp.run
    Compose.stock_tickCalendar
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl)
    (Compose.Growing.honest_blocks_coherent hp.run hp.noColl)
    (Compose.Growing.SleepyKernel.stock_geometry hp.run hp.noColl b)
    (Compose.Growing.sleepyServiceFrom_of_reset hp.run hp.sync.toAC hp.catchUp (by linarith))
    hp.committeeFacts hbounds hy hu hjb le_rfl (by linarith) (by linarith)
    (by rw [Outcome.frame_of_call hp.run hy hu.1] at hFB; exact hFB) hext
  rw [← Compose.Growing.projAC_state_at hp.run hy] at hD
  exact ⟨D, _, ⟨ell, hu, hD, rfl⟩, hBD⟩

end Consensus.Goldilocks.Healing.Growing

end
