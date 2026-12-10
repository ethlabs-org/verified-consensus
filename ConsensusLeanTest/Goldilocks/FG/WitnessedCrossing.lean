module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
@[expose] public section

/-! # Witnessed timeout: a crossing with no row naming the entry

Under the witnessed rule a timeout at a chain's current height counts for its progress whatever
block it names (`ChainState.CountsAt`). So a block can leave height `h` on a progress quorum of
timeouts that all name another block: no row of the crossing names the chain's entry at `h`.

This is a fact about the raw FG transition only. It is not a counterexample on a local run to the
old frame conclusion (an honest source for the crossed entry): the instance is not a reachable
store of a run, its block is not gated (the named root `7` is in no `K`) and its row is not shown
to be honestly signed. It shows only that the transition gives no row naming the entry, which is
why the frame geometry reads the crossing row's named block (`FrameGeometry.frame_named_source_of`)
instead of the entry.

The instance: one validator (`n = 1`, so `q = 1`), `δ_t = 0`, genesis root `0`. From the initial
state (height `1`, entry `0`), the block of root `5` at slot `1` carries the single timeout
`(1, 7)` of validator `0`, naming root `7`. The transition accepts it and enters height `2`, and
its only row at height `1` names `7 ≠ 0`. -/

namespace Consensus.Goldilocks.Test.WitnessedCrossing

open FG

/-- One validator, `δ_t = 0`, genesis root `0`. -/
def gpW : FGParams := ⟨1, le_rfl, 0, 0⟩

/-- The timeout of validator `0` at height `1`, naming root `7`. -/
def aW : Att 1 := ⟨0, 1, 7, true, none⟩

/-- The block of root `5` at slot `1` carrying `aW`. -/
def BW : FGBlock 1 := ⟨5, 1, 0, [aW]⟩

/-- **A witnessed crossing names no entry.** The transition from the initial state accepts `BW`
and enters height `2`, while no row of `BW` at height `1` names the entry `0` of height `1`. -/
theorem crossing_without_entry_row :
    ∃ σ', gpW.stateTransition (ChainState.init gpW) BW = some σ' ∧
      σ'.h = (ChainState.init gpW).h + 1 ∧
      ∀ a ∈ BW.atts, a.h = (ChainState.init gpW).h → a.T ≠ (ChainState.init gpW).Th :=
  ⟨_, rfl, by decide, by decide⟩

end Consensus.Goldilocks.Test.WitnessedCrossing

end
