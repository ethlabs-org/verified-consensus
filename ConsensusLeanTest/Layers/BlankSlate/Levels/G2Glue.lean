module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Glue

public section

/-! # G2: the link and the claims of G1 are enough -/

namespace Consensus.Slate.G2

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

theorem safe (hl : Linked V B (slow k) k k) (h : G1.Safe V B k) : Safe V B k := fun e he =>
  h (e.run k) (hl unit one e he)

theorem live (hl : Linked V B (slow k) k k) (h : G1.Live V B k) : Live V B k := fun e he =>
  h (e.run k) (hl unit one e he)

theorem survives (hl : Linked V B (slow k) k k) (h : G1.Survives V B k) : Survives V B k :=
  fun e he => h (e.run k) (hl unit one e he) trivial

end Consensus.Slate.G2

end
