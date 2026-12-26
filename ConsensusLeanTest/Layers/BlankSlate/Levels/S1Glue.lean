module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.S1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E1Glue

public section

/-! # S1: the obligations are enough -/

namespace Consensus.Slate.S1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {k n : Nat}

/-- A lock that can be given up rests on a result as the lock it is made from. -/
theorem givingUp_laws {c : Counting V B} {p : Proposing V B} {K : LockKind V B}
    (h : KindLaws K) : KindLaws (givingUp c committee p K) where
  rests r v j X := h.rests r v j X

/-- The laws of the parts. -/
theorem parts {c : Counting V B} {p : Proposing V B} (hc : CountLaws c) (hp : ProposeLaws p)
    (hn : n ≤ k) : (withGivingUp c p committee k n).Parts where
  counting := hc
  proposing := hp
  kinds K hK := by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨givingUp_laws slow_laws, le_rfl⟩
    · obtain rfl := List.mem_singleton.mp hK
      exact ⟨givingUp_laws E1.fast_laws, hn⟩

theorem headExists (hc : G1.Counted V B) (h1 : OnOneChain V B k n) (h2 : E1.HeadOfChain V B)
    (hn : n ≤ k) : HeadExists V B committee k n := fun r h fin v s votes =>
  h2 unit r hc h.tree fin v s (fun X Y => h1 unit one committee r hn h v (s + 1) X Y) votes

theorem safe (hc : G1.Counted V B) (hn : n ≤ k) : Safe V B committee k n :=
  Protocol.safeFromStart (parts hc one_laws hn)

theorem live (hc : G1.Counted V B) (hf : G1.Followed V B) (hn : n ≤ k) : Live V B committee k n :=
  Protocol.liveFromStart (parts hc one_laws hn) fun r h => hf unit _ r hc h

theorem survives (hc : G1.Counted V B) (hw : Written V B k n) (hs : Stays V B k n) (hn : n ≤ k) :
    Survives V B committee k n :=
  Protocol.survives (parts hc one_laws hn) (List.mem_cons_self) (fun r => slow_complete r) rfl
    (hw unit one committee hc one_laws hn) (hs unit one committee hc one_laws)

end Consensus.Slate.S1

end
