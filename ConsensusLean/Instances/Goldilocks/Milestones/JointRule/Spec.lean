module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Spec

@[expose] public section

/-! # Joint handover: a second way of changing the validator set

**Not certified and not trusted.** This policy is here to test how general the support for changing
validator sets is.

Normally one table tests a block. A *handover* starts at a block that advances the height, if the
chain has requests that the table does not apply: from the next block on, the old table and a new
one that applies every request up to that block both have to pass. Neither changes during the
handover, and requests that arrive meanwhile wait for the next one. The handover ends at the first
block that advances the height at which the chain itself, not a node, has finalized a block no
earlier than the one that started the handover. Then the new table alone remains. A block starts or
ends a handover, not both, so between two handovers one table alone tests at least one height.

Dynasties, in contrast, always ask for two quorums, and a table waits for one rotation before it is
used. What this policy gains is that one quorum is enough outside a handover. During a handover the
bound on faults must hold in both tables, and the proved deadline is the same as for dynasties. -/

namespace Consensus.Goldilocks.JointRule
open FG TableRule DynastyRule

/-- How many requests the old table and the new one apply, and the slot of the block that last
started or ended a handover. Outside a handover the two numbers are equal. -/
structure Handover where
  old : Nat
  new : Nat
  start : Nat

/-- The state after a block took the chain state from `σ` to `σ'`. -/
def Handover.step {n : Nat} (T : Handover) (σ σ' : ChainState n) : Handover :=
  if σ.h < σ'.h then
    if T.old = T.new then
      if T.new < (requests σ'.chain).length then ⟨T.new, (requests σ'.chain).length, σ'.s⟩ else T
    else if 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F then ⟨T.new, T.new, σ'.s⟩ else T
  else T

/-- **Joint handover.** -/
def joint : Mechanism := ⟨Handover, ⟨0, 0, 0⟩, Handover.step,
  fun T => if T.old = T.new then [T.new] else [T.old, T.new]⟩

end Consensus.Goldilocks.JointRule
end
