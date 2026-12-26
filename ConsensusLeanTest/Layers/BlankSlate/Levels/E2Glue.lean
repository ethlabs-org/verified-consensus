module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Voting.BaseLaws

public section

/-! # E2: the obligations are enough -/

namespace Consensus.Slate.E2

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {w : Nat → V → Nat} {k : Nat}

theorem safe (hc : Counted V B w) (hl : G1.Lasting V B k) : Safe V B w k :=
  Protocol.safe (slowParts hc one_laws) (hl _ one hc one_laws)

theorem live (hc : Counted V B w) (hl : G1.Lasting V B k) (hf : G1.Followed V B) : Live V B w k :=
  Protocol.live (slowParts hc one_laws) (hl _ one hc one_laws) fun r h => hf _ _ r hc h

theorem survives (hc : Counted V B w) (hw : G1.Written V B k) : Survives V B w k :=
  Protocol.survives (slowParts hc one_laws) (List.mem_singleton.mpr rfl) slow_complete rfl
    (hw _ one hc one_laws)

end Consensus.Slate.E2

end
