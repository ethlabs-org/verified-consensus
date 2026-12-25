module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer

public section

/-! # Facts of the AC: the empty deepest set, the restart time

A leaf module: no module of the library imports it except where a proof uses one of its facts.

* `deepest_empty`: the empty set has no deepest block;
* `blockReceipt_restartTime`: a block receipt keeps the latest restart;
* `slot_of_neg`: a negative time is in slot `0`. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- The empty set has no deepest block. -/
theorem deepest_empty (Φ : Frm sp.n FGP) : deepest Φ (∅ : Set (Blk sp.n FGP)) = none := by
  unfold deepest
  split_ifs with h
  · obtain ⟨B, hB, -⟩ := h
    exact absurd hB (Set.notMem_empty B)
  · rfl

/-- A block receipt keeps the latest restart. -/
theorem blockReceipt_restartTime (A : ACState sp.n) (t : Time) (B : Blk sp.n FGP) :
    (blockReceipt sp A t B).restartTime = A.restartTime :=
  rfl

/-- A negative time is in slot `0`. -/
theorem slot_of_neg {t : Time} (ht : t < 0) : sp.slot t = 0 := by
  simp [ACParams.slot, Params.slotOf, Int.toNat_of_nonpos ht.le]

end Consensus.Goldilocks.AC

end
