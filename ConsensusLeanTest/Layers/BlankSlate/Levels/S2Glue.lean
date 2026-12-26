module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2Paper
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Glue

public section

/-! # S2: the link and the claims of G1 are enough -/

namespace Consensus.Slate.S2

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

theorem safe (hl : Linked V B (slow k) k k) (hd : Down V B) (h : G1.Safe V B k) : Safe V B k :=
  fun e he => h e.run (hl unit one hd e he)

theorem live (hl : Linked V B (slow k) k k) (hd : Down V B) (h : G1.Live V B k) : Live V B k :=
  fun e he => h e.run (hl unit one hd e he)

theorem survives (hl : Linked V B (slow k) k k) (hd : Down V B) (h : G1.Survives V B k) :
    Survives V B k := fun e he => h e.run (hl unit one hd e he) trivial

end Consensus.Slate.S2

end
