module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Voting.BaseLaws

public section

/-! # E1: the obligations are enough -/

namespace Consensus.Slate.E1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {k n : Nat}

omit [OrderBot B] in
/-- A fast lock rests on the result of its slot, by its definition. -/
theorem fast_laws {c : Counting V B} : KindLaws (fast c committee n) where
  rests _ _ _ _ _ := fun ⟨R, hR, hX, _⟩ => ⟨R, hR, hX⟩

omit [OrderBot B] in
/-- The laws of the parts of a protocol with slow and fast locks. -/
theorem fastParts {c : Counting V B} {p : Proposing V B} (hc : CountLaws c) (hp : ProposeLaws p)
    (hn : n ≤ k) : (withFast c p committee k n).Parts where
  counting := hc
  proposing := hp
  kinds K hK := by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨slow_laws, le_rfl⟩
    · obtain rfl := List.mem_singleton.mp hK
      exact ⟨fast_laws, hn⟩

theorem headExists (hc : G1.Counted V B) (h1 : OnOneChain V B k n) (h2 : HeadOfChain V B)
    (hn : n ≤ k) : HeadExists V B committee k n := fun r h fin v s votes =>
  h2 unit r hc h.tree fin v s (fun X Y => h1 unit one committee r hn h v (s + 1) X Y) votes

theorem safe (hc : G1.Counted V B) (hn : n ≤ k) : Safe V B committee k n :=
  Protocol.safeFromStart (fastParts hc one_laws hn)

theorem live (hc : G1.Counted V B) (hf : G1.Followed V B) (hn : n ≤ k) : Live V B committee k n :=
  Protocol.liveFromStart (fastParts hc one_laws hn) fun r h => hf unit _ r hc h

theorem survives (hc : G1.Counted V B) (hw : Written V B k n) (hn : n ≤ k) :
    Survives V B committee k n :=
  Protocol.survives (fastParts hc one_laws hn) (List.mem_cons_self) slow_complete rfl
    (hw unit one committee hc one_laws hn)

end Consensus.Slate.E1

end
