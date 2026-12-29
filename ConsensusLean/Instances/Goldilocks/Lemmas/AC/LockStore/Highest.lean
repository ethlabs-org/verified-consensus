module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic

public section

/-! # Characterising the anchor and live-lock conflicts -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type} {Φ : Frm sp.n FGP} {L : Set Lock} {t : Time}
  {C : Blk sp.n FGP}

/-- A conflict has a live lock block as a witness. -/
theorem exists_of_conflictsWithLock (h : conflictsWithLock sp L Φ t C) :
    ∃ B ∈ liveLockBlocks sp L Φ t, ¬ Compatible Φ.tree C B := by
  obtain ⟨B, hB, hn⟩ := h
  exact ⟨B, (deepest_mem hB).1, hn⟩

end Consensus.Goldilocks.AC

end
