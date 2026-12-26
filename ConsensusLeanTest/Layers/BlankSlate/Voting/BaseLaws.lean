module
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Laws
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Slow
public import ConsensusLeanTest.Layers.BlankSlate.Voting.OneProposer
public import ConsensusLeanTest.Layers.BlankSlate.Voting.Glue

public section

/-! # The slow lock and the one proposer meet their laws -/

namespace Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

omit [PartialOrder B] [OrderBot B] in
/-- One proposer meets the laws of proposing. -/
theorem one_laws : ProposeLaws (one : Proposing V B) where
  viewLow _ _ _ := Set.subset_union_left
  viewHigh _ _ _ := Set.union_subset_union_right _ fun _ hx => hx.1
  cast r s v H := by
    rintro (⟨P, hP, h1, h2⟩ | ⟨-, h2⟩)
    · exact Or.inr ⟨P, hP ▸ rfl, h1, h2⟩
    · exact Or.inl h2

omit [OrderBot B] in
/-- A slow lock rests on the result of its slot. -/
theorem slow_laws : KindLaws (slow k : LockKind V B) where
  rests _ _ j _ hk h := h.2 j (by have : 2 ≤ k := hk; omega) le_rfl

omit [OrderBot B] in
/-- A slow lock is written whenever due. -/
theorem slow_complete : (slow k : LockKind V B).Complete k := fun _ _ _ _ hres hk => ⟨hk, hres⟩

omit [OrderBot B] in
/-- The laws of the parts of a protocol with slow locks, from those of its counting and of its
proposing. -/
theorem slowParts {c : Counting V B} {p : Proposing V B} (hc : CountLaws c) (hp : ProposeLaws p) :
    (withSlow c p k).Parts where
  counting := hc
  proposing := hp
  kinds K hK := by
    obtain rfl := List.mem_singleton.mp hK
    exact ⟨slow_laws, le_rfl⟩

end Consensus.Slate.Voting

end
