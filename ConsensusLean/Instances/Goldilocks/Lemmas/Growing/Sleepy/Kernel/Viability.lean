module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameWitness

public section

/-! # Held-origin viability from bounded store and row geometry

The geometry uses the actual honest-block universe and an explicit held
observation. Crossing rows are supplied by the selected replay, not by a
stock FG local run.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {b : Time}

/-- Compatibility with every entry below a higher held block is sufficient
for full-frame viability. All store facts are charged at the held observation. -/
theorem held_viable_of_left_entries
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B : (goldilocksNode sp).Blk}
    (hleft : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W → ((tr.state y i).fg.σ E.root).Th = E.root →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      Compatible (tr.HonestBlocksAt H) E B)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have cache := store.cache y i t ht htb hi hy
  have height := store.height y i t ht htb hi hy
  have chain := store.chain y i t ht htb hi hy
  have lift := store.lift_anc y i t ht htb hi hy
  have hΦ := store.frameOK y i t ht htb hi hy
  have hJ : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
    rcases store.J_self_entry y i t ht htb hi hy with ⟨hg, _⟩ | ⟨hh, he⟩
    · rw [hg]
      exact Or.inl (((store.genesis y i t ht htb hi hy).2.2.2.2 B hBt.1).mono sub)
    · obtain ⟨W, hW, hr, hw⟩ := cache.2.2.2.1
      obtain ⟨J, hJ, hJr, hJW, hcase⟩ := store.J_entry y i t ht htb hi hy W hW
      obtain rfl : J = (tr.state y i).fg.J :=
        coherent.1 (sub hJ) (sub cache.2.1) (hJr.trans hr)
      exact hleft _ hJ W hW hJW he (by have := (chain W hW).2.1; omega)
  -- every held block above `Σ.F` is in the frame, so it is its own witness
  refine (viable_of_frozen_witnesses coherent _ hΦ sub (fun _ _ h => (height _ _ h).1) lift
    cache.2.1 cache.2.2.1 (store.hj_lt_hmax y i t ht htb hi hy)
    (G := (· ∈ (tr.state y i).fg.tree)) hJ (fun _ _ => ⟨_, cache.2.1, .refl⟩) (fun htop => ?_)
    (fun _ => or_iff_not_imp_left.2 fun hle => ?_) subset_rfl
    (fun W hW X hXW => AC.mem_of_anc hXW hW) (fun D hD hFD => ⟨D, ⟨hD, lift _ _ hFD hD⟩, .refl⟩)
    fun _ => ⟨B, hBt, .refl⟩).symm.imp_left fun h =>
      ProtocolBlocks.Frame.anc_tree_of_anc_U coherent hΦ (fun _ h => sub h.1) hBt h hΦ.rooted.1
  · rcases store.J_self_entry y i t ht htb hi hy with ⟨_, hz⟩ | ⟨hh, _⟩
    · exact Or.inl (by have := (chain _ cache.2.1).1; omega)
    · exact Or.inr ⟨by omega, Or.inr .refl⟩
  · obtain ⟨W, hW, hWh⟩ := cache.2.2.2.2.2.1
    obtain ⟨E, hE, hEW, hEh, hET⟩ := store.entry_at_height y i t ht htb hi hy W hW
      ((tr.state y i).fg.hmax - 1) (by have := (chain B hBt.1).1; omega) (by omega)
    refine ⟨E, E, hE, hE, lift _ _
      ((hleft E hE W hW hEW hET (by omega)).resolve_left fun h => ?_) hE, hEh, .refl⟩
    have := (height E B (lift E B h hBt.1)).1
    omega

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
