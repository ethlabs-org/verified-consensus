module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Attest
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing, HR.4: the block a fast lock selects is held

`fastLock_mem`: the selected block is in the frame of the writing call. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Vote)

variable {sp : ACParams}
  {tr : GoldilocksTrace sp}

/-- The block a fast lock selects is in the frame of the writing call. -/
theorem fastLock_mem {x : Fin sp.n} {i s : Nat} {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (Vote sp.n)} (hfl : AC.FastLockAt tr.projAC x i s D CV) :
    ∃ ℓ, tr.projAC.CallAt x i ℓ ∧ D ∈ ℓ.frame.tree := by
  rcases hfl with ⟨ℓ, C, ⟨hc, -⟩, -, hsel, -⟩ | ⟨ℓ, A, hpt, -, hsel, -⟩
  · exact ⟨ℓ, hc, (AC.deepest_mem hsel).1.1.1⟩
  · exact ⟨ℓ, hpt.1, AC.optimisticSelect_mem_tree hsel⟩

end Consensus.Goldilocks.Healing

end
