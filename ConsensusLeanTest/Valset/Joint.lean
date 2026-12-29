module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.JointRule.Headline
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Headline
import ConsensusLean.Instances.Goldilocks.Lemmas.JointRule.Handover
import ConsensusLeanLayers.Slots.Policies

/-! # The joint handover: what its definition refuses, and what its headlines depend on

* `frozen`: nothing that happens during a handover changes its new table.
* `waits_for_finality`: a handover does not end before the chain has finalized a block of it.
* `one_change_per_block`: the block that ends a handover does not start the next one, even if
  requests wait. -/

public section
namespace Consensus.Goldilocks.JointRule.Test
open FG TableRule DynastyRule

variable {n : Nat} (T : Handover) (σ σ' : ChainState n)

theorem frozen (h : T.old ≠ T.new) : (T.step σ σ').new = T.new := by
  unfold Handover.step
  split_ifs <;> rfl

theorem waits_for_finality (h : T.old ≠ T.new) (hF : slotOf σ'.chain σ'.F < T.start) :
    T.step σ σ' = T := by
  unfold Handover.step
  split_ifs with _ h2
  · exact absurd h2.2 (by omega)
  · rfl
  · rfl

theorem one_change_per_block (h : T.old ≠ T.new) (hne : T.step σ σ' ≠ T) :
    joint.applied (T.step σ σ') = [T.new] := by
  unfold Handover.step at hne ⊢
  split_ifs at hne ⊢
  · simp [joint]
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- During a handover both tables test, outside it one does. -/
theorem tables_of_handover : joint.applied ⟨1, 3, 5⟩ = [1, 3] ∧ joint.applied ⟨3, 3, 5⟩ = [3] := by
  decide

end Consensus.Goldilocks.JointRule.Test

/-- Goldilocks with the joint handover is correct. -/
theorem Consensus.Goldilocks.JointRule.goldilocksJointCorrect :
    Consensus.Goldilocks.JointRule.GoldilocksJointCorrect :=
  Consensus.Layers.Slots.goldilocks_with Consensus.Goldilocks.JointRule.joint_handsOver (by decide)
    Consensus.Goldilocks.JointRule.joint_settles

/-- ePBS Goldilocks with the joint handover is correct. -/
theorem Consensus.EpbsGoldilocks.epbsJointCorrect : Consensus.EpbsGoldilocks.EpbsJointCorrect :=
  Consensus.Layers.Slots.epbs_with Consensus.Goldilocks.JointRule.joint_handsOver (by decide)
    Consensus.Goldilocks.JointRule.joint_settles

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 characters.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Goldilocks.JointRule.goldilocksJointCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.JointRule.goldilocksJointCorrect

/-- info: 'Consensus.EpbsGoldilocks.epbsJointCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.epbsJointCorrect
end
