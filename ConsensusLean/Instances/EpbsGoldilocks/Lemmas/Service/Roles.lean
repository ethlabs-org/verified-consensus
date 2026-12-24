module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit

public section

/-! # The AC's role flags never change

`mayHead` and `mayPtc` are set at initialisation from the node's role selection and no AC call
changes them (`step_roles`), so an emitted HEAD or PTC ballot is in a role that selects the
node. -/

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable (sp : ACParams)

/-- Same role flags. -/
def SameRoles {n : Nat} (A B : State n) : Prop := B.mayHead = A.mayHead ∧ B.mayPtc = A.mayPtc

theorem sameRoles_iff {n : Nat} (A B : State n) :
    SameRoles A B ↔ B.mayHead = A.mayHead ∧ B.mayPtc = A.mayPtc := Iff.rfl

/-- No AC call changes the role flags. -/
theorem step_roles (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) : SameRoles A ((epbsAC sp).step self A Φ t c).1 := by
  by_cases hc : c = .restart
  · subst hc; exact ⟨rfl, rfl⟩
  · exact Family.sameMay_iff.mp (Family.step_emits A Φ t self c hc).1

end AC

end Consensus.EpbsGoldilocks

end
