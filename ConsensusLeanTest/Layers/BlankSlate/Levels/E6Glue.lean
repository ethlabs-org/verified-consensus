module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E6Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E1Glue
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E2Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E3Glue
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E4Glue

public section

/-! # E6: the obligations are enough -/

namespace Consensus.Slate.E6

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {w : Nat → V → Nat} {committee : Nat → Set V}
  {k l n : Nat}

omit [OrderBot B] in
/-- The laws of the parts of a protocol with both kinds of lock. -/
theorem bothParts {c : Counting V B} {p : Proposing V B} (hc : CountLaws c) (hp : ProposeLaws p)
    (hn : n ≤ l) (hlk : l ≤ k) : (withBoth V B committee c p k l n).Parts where
  counting := hc
  proposing := hp
  kinds K hK := by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact (E3.slowForParts hc hp hlk).kinds _ (List.mem_singleton.mpr rfl)
    · obtain rfl := List.mem_singleton.mp hK
      exact ⟨E1.fast_laws, hn⟩

theorem headExists (hc : E2.Counted V B w) (h1 : OnOneChain V B k l n) (h2 : E1.HeadOfChain V B)
    (hn : n ≤ l) (hlk : l ≤ k) : HeadExists V B w committee k l n := fun r h fin v s votes =>
  h2 _ r hc h.tree fin v s (fun X Y => h1 _ two committee r hn hlk h v (s + 1) X Y) votes

theorem safe (hc : E2.Counted V B w) (hn : n ≤ l) (hlk : l ≤ k) : Safe V B w committee k l n :=
  Protocol.safeFromStart (bothParts hc E4.two_laws hn hlk)

theorem live (hc : E2.Counted V B w) (hf : E4.Followed V B) (hn : n ≤ l) (hlk : l ≤ k) :
    Live V B w committee k l n :=
  Protocol.liveFromStart (bothParts hc E4.two_laws hn hlk) fun r h => hf _ _ r hc h

theorem survives (hc : E2.Counted V B w) (hw : Written V B k l n) (hn : n ≤ l) (hlk : l ≤ k) :
    Survives V B w committee k l n :=
  Protocol.survives (bothParts hc E4.two_laws hn hlk) (List.mem_cons_self) E3.slowFor_complete rfl
    (hw _ two committee hc E4.two_laws hn hlk)

end Consensus.Slate.E6

end
