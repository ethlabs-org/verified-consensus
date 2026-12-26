module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E7
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E3Glue

public section

/-! # E7: the link of G2 and the obligations of E2, E3 and G1 are enough

No obligation of its own: `G2.Linked` is stated for every lock kind and every way to count. -/

namespace Consensus.Slate.E7

open Consensus.Slate.Voting Consensus.Slate.G2

variable {V B : Type} [PartialOrder B] [OrderBot B] {w : Nat → V → Nat} {k l : Nat}

theorem safe (hk : Linked V B (slowFor k l) k l) (hc : E2.Counted V B w)
    (hl : E3.Lasting V B k l) (hlk : l ≤ k) : Safe V B w k l := fun e he =>
  Protocol.safe (E3.slowForParts hc one_laws hlk) (hl _ one hc one_laws hlk) (e.run l)
    (hk _ one e he)

theorem live (hk : Linked V B (slowFor k l) k l) (hc : E2.Counted V B w)
    (hl : E3.Lasting V B k l) (hf : G1.Followed V B) (hlk : l ≤ k) : Live V B w k l :=
  fun e he => Protocol.live (E3.slowForParts hc one_laws hlk) (hl _ one hc one_laws hlk)
    (fun r h => hf _ _ r hc h) (e.run l) (hk _ one e he)

theorem survives (hk : Linked V B (slowFor k l) k l) (hc : E2.Counted V B w)
    (hw : E3.Written V B k l) (hlk : l ≤ k) : Survives V B w k l := fun e he =>
  (Protocol.survives (E3.slowForParts hc one_laws hlk) (List.mem_singleton.mpr rfl)
    E3.slowFor_complete rfl (hw _ one hc one_laws hlk)) (e.run l) (hk _ one e he) trivial

end Consensus.Slate.E7

end
