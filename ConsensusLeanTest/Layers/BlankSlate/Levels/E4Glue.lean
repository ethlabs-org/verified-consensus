module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E4Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Voting.BaseLaws

public section

/-! # E4: the obligations are enough -/

namespace Consensus.Slate.E4

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

omit [PartialOrder B] [OrderBot B] in
/-- Two proposers meet the laws of proposing. -/
theorem two_laws : ProposeLaws (two : Proposing V B) where
  viewLow _ _ _ := Set.subset_union_left
  viewHigh _ _ _ := Set.union_subset_union_right _ fun _ hx => hx.1
  cast _ _ _ _ := by
    rintro (⟨P, hP, h1, h2⟩ | ⟨-, h2⟩)
    · exact Or.inr ⟨P, hP, h1, h2⟩
    · exact Or.inl h2

theorem safe (hc : G1.Counted V B) (hl : G1.Lasting V B k) : Safe V B k :=
  Protocol.safe (slowParts hc two_laws) (hl unit two hc two_laws)

theorem live (hc : G1.Counted V B) (hl : G1.Lasting V B k) (hf : Followed V B) : Live V B k :=
  Protocol.live (slowParts hc two_laws) (hl unit two hc two_laws) fun r h => hf unit _ r hc h

theorem survives (hc : G1.Counted V B) (hw : G1.Written V B k) : Survives V B k :=
  Protocol.survives (slowParts hc two_laws) (List.mem_singleton.mpr rfl) slow_complete rfl
    (hw unit two hc two_laws)

end Consensus.Slate.E4

end
