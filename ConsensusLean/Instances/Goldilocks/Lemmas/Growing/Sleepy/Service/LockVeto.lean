module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain

public section

/-! # Goldilocks under `Sleepy` with growing faults: stored locks do not veto origins

Every lock stored by a node honest at a call through `b` names a block on the chain of the origins
within `b` (S1), so the block of the call's frame at its root is compatible with every block that is
compatible with all those origins (`stored_lock_compatible`). So no live lock conflicts with such an
origin in the call's frame (`origin_not_conflicts_at`): the veto argument shared by the update's
result (`result_not_vetoed_at`) and the optimistic check (`proposal_not_conflicts_point_at`).

Every step is proved. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- No live lock of a set conflicts with a block `C` of a frame of blocks held while honest when the
blocks of the frame at the set's lock roots are compatible with `C`. -/
theorem not_conflicts_of_compatible {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hΦ : FrameOK Φ)
    (hHB : Φ.tree ⊆ tr.HonestBlocksAt H) {L : Set AC.Lock} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hCt : C ∈ Φ.tree)
    (h : ∀ l ∈ L, ∀ B ∈ Φ.tree, B.root = l.block → Compatible (tr.HonestBlocksAt H) C B)
    (t : Time) : ¬ AC.conflictsWithLock sp L Φ t C := by
  have hcoh := honestBlocksAt_coherent hrun hnc
  apply AC.not_conflictsWithLock_of_forall
  intro V hV
  obtain ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hV
  obtain ⟨hVt, hVB⟩ := AC.viableAncestor_anc hΦ hB₀
  have hVB' := hVB.mono hHB
  have hCV : Compatible (tr.HonestBlocksAt H) C (Φ.viableAncestor B₀) := by
    rcases h l hl B₀ hB₀ hB₀r with h | h
    · exact AC.anc_total hcoh h hVB'
    · exact Or.inr (hVB'.trans h)
  rcases hCV with h | h
  · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hcoh hΦ hHB hCt h hVt)
  · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hcoh hΦ hHB hVt h hCt)

/-- A block held while honest that is compatible with every origin within `b` is compatible with
every block on their chain. -/
theorem OnOriginChainWithin.compatible_of_origins {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr) {b : Time}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hCU : C ∈ tr.HonestBlocksAt H)
    (hC : ∀ O s, OriginWithin tr H O s b → Compatible (tr.HonestBlocksAt H) C O)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hB : OnOriginChainWithin tr H B b) : Compatible (tr.HonestBlocksAt H) C B := by
  have hU := honestBlocksAt_coherent hrun hnc
  rcases onOriginChainWithin_iff.1 hB with hg | ⟨O, s, hO, hBO⟩
  · rw [honestAt_eq_genesis hrun hU hBU hg]
    exact Or.inr (honestAt_genesis_anc hrun hCU).2
  · rcases hC O s hO with h | h
    · exact Anc.total hU h hBO
    · exact Or.inr (hBO.trans h)

/-- The block of a call's frame at the root of a lock stored by a node honest at the call, through
`b`, is compatible with every block of the frame that is compatible with the origins within `b`
(S1). -/
theorem stored_lock_compatible {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓ : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y j ℓ) (hb : tr.time j ≤ b) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hC : ∀ O s, OriginWithin tr H O s b → Compatible (tr.HonestBlocksAt H) C O)
    (hCt : C ∈ ℓ.frame.tree) :
    ∀ l ∈ (tr.state y j).ac.locks, ∀ B ∈ ℓ.frame.tree, B.root = l.block →
      Compatible (tr.HonestBlocksAt H) C B := by
  have hHB := (frameIn_at hrun hnc hy hc).2
  intro l hl B₀ hB₀ hB₀r
  obtain ⟨L, hL, hLr, hch⟩ := hinv.locks_at_cut hrun hb0 hy
    (fun k hk => (hrun.time_mono hk.le).trans hb) l hl
  obtain rfl : L = B₀ := (honestBlocksAt_coherent hrun hnc).1 (mem_honestBlocksAt hrun hy hL)
    (hHB hB₀) (hLr.trans hB₀r.symm)
  exact hch.compatible_of_origins hrun hnc (hHB hCt) hC (hHB hB₀)

/-- **No live lock of a node honest at a call conflicts with an origin within `b`** held in the
call's frame, at any time: every stored lock is on the origin chain (S1). -/
theorem origin_not_conflicts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hb0 : 0 ≤ b) (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ℓ : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y j ℓ) (hb : tr.time j ≤ b) {C : AC.Blk sp.n (List (FG.Att sp.n))}
    {s : Nat} (hCo : OriginWithin tr H C s b) (hCt : C ∈ ℓ.frame.tree) (t : Time) :
    ¬ AC.conflictsWithLock sp (tr.state y j).ac.locks ℓ.frame t C :=
  have hΦ := frameIn_at hrun hnc hy hc
  not_conflicts_of_compatible hrun hnc hΦ.1 hΦ.2 hCt
    (stored_lock_compatible hrun hnc hb0 hinv hy hc hb
      (fun O s' hO => hinv.origins_compatible C s O s' hCo hO) hCt) t

end Consensus.Goldilocks.Compose.Growing
