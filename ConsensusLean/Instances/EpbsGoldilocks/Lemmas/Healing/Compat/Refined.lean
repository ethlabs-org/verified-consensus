module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Lemmas.Model.Laws

/-! # Honest children bind a status

In a clean run, every honest block whose parent is an honest block binds FULL or EMPTY to it: when a
node admits an item, it checks the header's `parentPayload` against the stored parent. -/

public section

namespace Consensus.EpbsGoldilocks

open FGProjection.RunCuts (HeldBlocks)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### Named inputs (refined) -/

/-- **Named input: honest beacon children bind a status.** Every honest block whose parent is an
honest block binds FULL or EMPTY to it (`ChildBinds`; the header's `parentPayload` is the parent's
bid digest or `none`). -/
def HonestChildBinds (r : (epbsSystem ep V).Run) : Prop :=
  ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
    ChildBinds B C .full ∨ ChildBinds B C .empty

theorem honestChildBinds_iff : HonestChildBinds r ↔
    ∀ B ∈ HonestBlocks r, ∀ C ∈ HonestBlocks r, C.parent = some B.root →
      ChildBinds B C .full ∨ ChildBinds B C .empty := Iff.rfl

/-- `HonestChildBinds` holds in every clean run (ChildBinds.lean: item admission checks the
header's `parentPayload` against the stored parent). -/
theorem honestChildBinds (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    HonestChildBinds r :=
  honestChildBinds_of_run hv hnc

end Consensus.EpbsGoldilocks

end
