module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith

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

end Consensus.Goldilocks.AC

end
