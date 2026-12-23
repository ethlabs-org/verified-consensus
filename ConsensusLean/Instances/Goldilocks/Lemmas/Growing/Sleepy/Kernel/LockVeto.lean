module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- No live lock of a set conflicts with a block `C` of a frame of blocks of a coherent set when the
blocks of the frame at the set's lock roots are compatible with `C`. -/
theorem not_conflicts_of_compatible (hU : Coherent (tr.HonestBlocksAt H))
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H)
    {L : Set AC.Lock} {C : (goldilocksNode sp).Blk} (hCt : C ∈ Φ.tree)
    (h : ∀ l ∈ L, ∀ B ∈ Φ.tree, B.root = l.block → Compatible (tr.HonestBlocksAt H) C B)
    (t : Time) : ¬ AC.conflictsWithLock sp L Φ t C := by
  apply AC.not_conflictsWithLock_of_forall
  intro X hX
  obtain ⟨l, hl, B, hB, hBr, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hX
  obtain ⟨hXt, hXB⟩ := AC.viableAncestor_anc hΦ hB
  have hXB := hXB.mono hΦU
  exact ((h l hl B hB hBr).elim (fun h => AC.anc_total hU h hXB) fun h => Or.inr (hXB.trans h)).imp
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hCt h hXt)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hXt h hCt)

/-- Historical locks suffice for the veto check at a selected honest call. -/
theorem origin_not_conflicts_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    (hb : tr.time i ≤ b) {C : (goldilocksNode sp).Blk} {s : Nat}
    (hCo : OriginWithin tr H C s b) (hCt : C ∈ ℓ.frame.tree) (t : Time) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame t C := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => run.time_mono hk.le
  have ht := run.time_nonneg i
  rw [frame_of_projAC_at run hy hc] at hCt ⊢
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H := fun _ => mem_honestBlocksAt run hy
  refine not_conflicts_of_compatible hU (store.frameOK y i _ ht hb hi hy) (fun _ h => sub h.1) hCt
    (fun l hl B hB hBr => ?_) t
  obtain ⟨L, hL, hLr, hchain⟩ := hinv.locks y i _ ht hi hb hy l hl
  obtain rfl : L = B := hU.1 (sub hL) (sub hB.1) (hLr.trans hBr.symm)
  have hg := genesis_anc_at store ht hb hi hy hCt.1
  exact chain_compatible hU hinv.origins_compatible (sub hCt.1) (sub hL) hg.1 hg.2
    (genesis_anc_at store ht hb hi hy hL).2 (Or.inr ⟨C, s, hCo, .refl⟩)
    (onOriginChainWithin_iff.mp hchain)

/-- A selected update's result is an origin at that same cut, so its locks cannot veto it. -/
theorem result_not_vetoed_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    (hinv : SleepyInvariantUpTo tr H b)
    {y : Fin sp.n} {i s : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hb : tr.time i ≤ b) {C : (goldilocksNode sp).Blk}
    (hC : AC.getConfirmation sp (tr.state y i).ac ℓ.frame s = some C) :
    ¬ AC.conflictsWithLock sp (tr.state y i).ac.locks ℓ.frame (tr.time i) C := by
  have hCo : OriginWithin tr H C s b := originWithin_iff.mpr
    ⟨y, i, _, hy, hb, Or.inl ⟨ℓ, hu, by rw [projAC_state_at run hy]; exact hC, rfl⟩⟩
  exact origin_not_conflicts_at run hU store hinv hy hu.1 hb hCo (AC.deepest_mem hC).1.1 _

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
