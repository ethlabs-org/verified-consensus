module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HandoverStock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The held reset seed past the hand-over

The hand-over seed holds its reset seed `S` (a high origin written by `T`) in the frame of every
honest call at a time in `[t_{r−k−3}, T]` whose finalized block it extends. Past `T` no healthy
relay is needed: a node honest at a later call `c` was honest at `t_{r−k−3} ≤ T`, and awake then
(the reset premises keep every honest node awake on `[ḡ, T]`), so it ticks at `t_{r−k−3}`, an
earlier call `c₀` (`SleepyKernel.seeded_reader_called_at`). Its finalized block only grows, so `Σ.F`
at `c₀` is below `Σ.F` at `c`, hence below `S`, and the bounded field puts `S` in the frame at `c₀`.
The FG tree only grows along the node's run, so `S` is in the tree at `c`
(`SleepyKernel.held_seed_at_read`), and the frame there holds every tree block above its `Σ.F`.

* `Compose.Growing.seed_held_through_at`: the held seed through any `b ≥ T`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}

/-- **The held seed through `b ≥ T`**: the seed's high origin `S` is in the frame of every honest
call at a time in `[t_{r−k−3}, b]` whose `Σ.F` it extends. Up to `T` this is the seed's bounded
field. After `T`, the caller's tick at `t_{r−k−3}` is an earlier call whose `Σ.F` is below the
later one, hence below `S`; there `S` is in the frame, so in the FG tree, which only grows. -/
theorem seed_held_through_at (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {T : Time} {r σ : Nat}
    (hseed : HandoverCore tr H proposer dg g ΔF T r σ (cm := cm) (βK := βK)) {b : Time}
      (hTb : T ≤ b) :
    ∃ x i j B, Healing.Growing.HighOrigin tr H g x i j B ∧ tr.time i ≤ b ∧
      ∀ y c (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time c) →
        tr.projAC.CallAt y c ell → sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c → tr.time c ≤ b →
        Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree := by
  obtain ⟨x, i, j, B, hB, hiT, hheld⟩ := hseed.seedHeld
  refine ⟨x, i, j, B, hB, hiT.trans hTb, fun y c ell hy hcall hc0 _ hF => ?_⟩
  rcases le_or_gt (tr.time c) T with hcT | hTc
  · exact hheld y c ell hy hcall hc0 hcT hF
  -- after `T` the caller has ticked at `t_{r−k−3}`
  have hseed' := SleepyKernel.handoverCore_stock hseed
  have hdt : sp.ts (r + sp.k : Nat) ≤ tr.time c := by
    have h := ts_le_ts (sp := sp) hseed.timing.2.1
    rw [AC.ts_succ] at h
    linarith [hseed.timing.1, sp.toParams.hΔ]
  have hi : ∀ k < c, tr.time k ≤ tr.time c := fun _ hk => hrun.time_mono hk.le
  rw [frame_of_projAC_at hrun hy hcall] at hF ⊢
  exact frame_mem_of_tree_at hrun hnc (hrun.time_nonneg c) hy hi
    (SleepyKernel.held_seed_at_read hrun stock_tickCalendar hseed'
      (SleepyKernel.stock_geometry hrun hnc (tr.time c))
      (fun _ _ _ hy _ hc => frame_of_projAC_at hrun hy hc) hheld (hrun.time_nonneg c) le_rfl hi hy
      (SleepyKernel.seeded_reader_called_at hrun stock_tickCalendar hseed' hy hdt le_rfl) hF).1 hF

end Consensus.Goldilocks.Compose.Growing

end
