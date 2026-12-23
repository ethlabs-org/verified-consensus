module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Foundation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Family

public section

/-! # Selected high-row source classification

The AC source split is shared by stock and selected execution. The finalized
fallback retains its actual report frame; no FG quorum or stock replay is used.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

/-- After the drain, a report source lies below an earlier lock write or is
the non-genesis finalized block of its actual report frame. -/
theorem selected_source_lock_after_drain_at
    {sp : ACParams} {tr : AC.GTrace sp (List (FG.Att sp.n))}
    {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))} {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H U tr ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {a : Time} {v : Fin sp.n} {j : Nat}
    {ell : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    {src : AC.Blk sp.n (List (FG.Att sp.n))} (hv : v ∈ H)
    (hΦ : FrameOK ell.frame) (hΦU : ell.frame.tree ⊆ U)
    (hto : (AC.acToFG sp (tr.state v j) ell.frame (tr.time j)).2 = some src)
    (hk : Healing.drainTime sp a ≤ tr.time j) :
    src ∈ ell.frame.tree ∧
      ((∃ c < j, ∃ l D, Healing.Growing.healedLockFloor sp a ≤ l ∧
        ((∃ CV, AC.FastLockAt tr v c l D CV) ∨ AC.SlowLockAt tr v c l D) ∧
        Anc U src D) ∨
        src = ell.frame.F ∧
          AC.highestLiveLock sp (tr.state v j).locks ell.frame (tr.time j) = none ∧
          src.root ≠ sp.genesisRoot) := by
  obtain ⟨hsrc, hlock | ⟨hnone, Dd, _, hdeep⟩⟩ :=
    AC.toFG_source_below_lock_or_finalized hΦ hto
  swap
  · exact ⟨hsrc.1, Or.inr
      ⟨hdeep.2.1.antisymm hΦ.coherent (hΦ.rooted.2 _ hsrc.1), hnone, hdeep.2.2.1⟩⟩
  obtain ⟨A, ⟨hAt, l, hl, hlA⟩, hsA⟩ := hlock
  have hwf := AC.locksWF_state hr hini hv j
  have hfloor := Healing.drain_live_locks hwf hk l hl
  obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := hl
  obtain ⟨hV, hVB⟩ := AC.viableAncestor_anc hΦ hB
  obtain rfl : A = ell.frame.viableAncestor B := hΦ.coherent.1 hAt hV hlA.symm
  have hsrcB := Anc.mono hΦU (hsA.trans hVB)
  refine ⟨hsrc.1, Or.inl ?_⟩
  cases hf : l.fast
  · obtain ⟨c, hcj, D, hsl, L, hL, hLr, hLD⟩ :=
      AC.slow_lock_provenance hr hini hv j l hl hf
    obtain rfl : L = B := hr.coherent.1 hL (hΦU hB) (hLr.trans hBr.symm)
    exact ⟨c, hcj, l.slot, D, hfloor, Or.inr hsl, hsrcB.trans hLD⟩
  · obtain ⟨c, hcj, D, CV, hfl, L, hL, hLr, hLD⟩ :=
      AC.fast_lock_provenance hr hini hv j l hl hf
    obtain rfl : L = B := hr.coherent.1 hL (hΦU hB) (hLr.trans hBr.symm)
    exact ⟨c, hcj, l.slot, D, hfloor, Or.inl ⟨CV, hfl⟩, hsrcB.trans hLD⟩

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

end Consensus.Goldilocks.Compose.Growing

end
