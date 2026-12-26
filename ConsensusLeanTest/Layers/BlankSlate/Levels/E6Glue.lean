module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E6
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E3Glue
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E4Glue

public section

/-! # E6: the obligations of E2, E3 and E4 are enough

No obligation of its own. -/

namespace Consensus.Slate.E6

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {w : Nat → V → Nat} {k l : Nat}

theorem safe (hc : E2.Counted V B w) (hl : E3.Lasting V B k l) (hlk : l ≤ k) : Safe V B w k l :=
  Protocol.safe (E3.slowForParts hc E4.two_laws hlk) (hl _ two hc E4.two_laws hlk)

theorem live (hc : E2.Counted V B w) (hl : E3.Lasting V B k l) (hf : E4.Followed V B)
    (hlk : l ≤ k) : Live V B w k l :=
  Protocol.live (E3.slowForParts hc E4.two_laws hlk) (hl _ two hc E4.two_laws hlk)
    fun r h => hf _ _ r hc h

theorem survives (hc : E2.Counted V B w) (hw : E3.Written V B k l) (hlk : l ≤ k) :
    Survives V B w k l :=
  Protocol.survives (E3.slowForParts hc E4.two_laws hlk) (List.mem_singleton.mpr rfl)
    E3.slowFor_complete rfl (hw _ two hc E4.two_laws hlk)

end Consensus.Slate.E6

end
