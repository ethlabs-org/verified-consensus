module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Voting.BaseLaws

public section

/-! # G1: the obligations are enough -/

namespace Consensus.Slate.G1

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

omit [OrderBot B] in
/-- The laws of the three parts, from one obligation. -/
theorem parts (hc : Counted V B) : (paper V B k).Parts where
  counting := hc
  proposing := one_laws
  kinds K hK := by
    obtain rfl := List.mem_singleton.mp hK
    exact ⟨slow_laws, le_rfl⟩

theorem safe (hc : Counted V B) (hl : Lasting V B k) : Safe V B k :=
  Protocol.safe (parts hc) (hl unit one hc one_laws)

theorem live (hc : Counted V B) (hl : Lasting V B k) (hf : Followed V B) : Live V B k :=
  Protocol.live (parts hc) (hl unit one hc one_laws) fun r h => hf unit _ r hc h

theorem survives (hc : Counted V B) (hw : Written V B k) : Survives V B k :=
  Protocol.survives (parts hc) (List.mem_singleton.mpr rfl) slow_complete rfl
    (hw unit one hc one_laws)

end Consensus.Slate.G1

end
