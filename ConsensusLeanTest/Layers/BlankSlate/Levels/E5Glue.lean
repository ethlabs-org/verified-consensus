module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E5
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E1Glue
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2Obligations

public section

/-! # E5: the obligations of E1, E2 and G1 are enough

No obligation of its own. -/

namespace Consensus.Slate.E5

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {w : Nat → V → Nat}
  {committee : Nat → Set V} {k n : Nat}

theorem headExists (hc : E2.Counted V B w) (h1 : E1.OnOneChain V B k n)
    (h2 : E1.HeadOfChain V B) (hn : n ≤ k) : HeadExists V B w committee k n :=
  fun r h fin v s votes =>
  h2 _ r hc h.tree fin v s (fun X Y => h1 _ one committee r hn h v (s + 1) X Y) votes

theorem safe (hc : E2.Counted V B w) (hn : n ≤ k) : Safe V B w committee k n :=
  Protocol.safeFromStart (E1.fastParts hc one_laws hn)

theorem live (hc : E2.Counted V B w) (hf : G1.Followed V B) (hn : n ≤ k) :
    Live V B w committee k n :=
  Protocol.liveFromStart (E1.fastParts hc one_laws hn) fun r h => hf _ _ r hc h

theorem survives (hc : E2.Counted V B w) (hw : E1.Written V B k n) (hn : n ≤ k) :
    Survives V B w committee k n :=
  Protocol.survives (E1.fastParts hc one_laws hn) (List.mem_cons_self) slow_complete rfl
    (hw _ one committee hc one_laws hn)

end Consensus.Slate.E5

end
