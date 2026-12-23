module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset

public section

/-! # Suppliers of the HEAD-target inputs

Two run-level inputs of the HEAD-target assembly from their owners' lemmas: an early cast targets a
block of its own slot (`EarlyCastSlot`, `early_cast_target_slot`), and a target on a block of the
HEAD's own slot is PENDING (`CurrentSlotPending`, C-rows' `emitted_target_pending`). Both hold on
every valid run. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An early cast targets a block of its slot**, on every valid run: the emitted HEAD's target
names a block of the cast frame, and before the deadline that block is of the current slot
(`early_cast_target_slot`). -/
theorem earlyCastSlot_of_valid (hv : (epbsSystem ep V).Valid r) : EarlyCastSlot r := by
  refine earlyCastSlot_iff.mpr fun v j q h hq hqh hlt => ?_
  obtain ⟨-, -, hs, -⟩ := walkInput_of_head_cast r hv hq hqh
  exact early_cast_target_slot hv hq hqh (by rw [hs]; exact hlt)

/-- **A target on a block of the HEAD's own slot is PENDING**, on every valid run (C-rows'
`emitted_target_pending`). -/
theorem currentSlotPending_of_valid (hv : (epbsSystem ep V).Valid r) : CurrentSlotPending r :=
  currentSlotPending_iff.mpr fun _ _ hE _ hT hTr hs => emitted_target_pending hv hE hT hTr hs

end Consensus.EpbsGoldilocks

end
