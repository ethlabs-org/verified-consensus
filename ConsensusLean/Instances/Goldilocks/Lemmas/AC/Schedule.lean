module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Base
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

/-! # Goldilocks AC: schedule arithmetic (F.1)

The facts about slots and slot times are shared with ePBS and live in
`ProtocolBlocks/Lemmas/AC/Schedule`. The available-chain proofs use these six in nearly every file,
so they can be named here as if they were declared in `Goldilocks.AC`. -/

namespace Consensus.Goldilocks.AC

export Consensus.ProtocolBlocks (ts_le_iff ts_lt_iff ts_le_iff_le_slot slot_of_mem slot_mono
  slot_arithmetic)

end Consensus.Goldilocks.AC

end
