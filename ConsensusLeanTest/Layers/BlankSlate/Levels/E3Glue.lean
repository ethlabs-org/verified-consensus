module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.E3Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Voting.BaseLaws

public section

/-! # E3: the obligations are enough -/

namespace Consensus.Slate.E3

open Consensus.Slate.Voting

variable {V B : Type} [PartialOrder B] [OrderBot B] {k l : Nat}

omit [OrderBot B] in
/-- The laws of the parts of a protocol with the slow lock that binds for `l` slots. -/
theorem slowForParts {c : Counting V B} {p : Proposing V B} (hc : CountLaws c)
    (hp : ProposeLaws p) (hlk : l ≤ k) : (withSlowFor c p k l).Parts where
  counting := hc
  proposing := hp
  kinds K hK := by
    obtain rfl := List.mem_singleton.mp hK
    exact ⟨⟨fun _ _ j _ h2 h => h.2 j (by have : 2 ≤ l := h2; omega) le_rfl⟩, le_rfl⟩

omit [OrderBot B] in
theorem slowFor_complete : (slowFor k l : LockKind V B).Complete k :=
  fun _ _ _ _ hres hk => ⟨hk, hres⟩

theorem safe (hc : G1.Counted V B) (hl : Lasting V B k l) (hlk : l ≤ k) : Safe V B k l :=
  Protocol.safe (slowForParts hc one_laws hlk) (hl unit one hc one_laws hlk)

theorem live (hc : G1.Counted V B) (hl : Lasting V B k l) (hf : G1.Followed V B) (hlk : l ≤ k) :
    Live V B k l :=
  Protocol.live (slowForParts hc one_laws hlk) (hl unit one hc one_laws hlk)
    fun r h => hf unit _ r hc h

theorem survives (hc : G1.Counted V B) (hw : Written V B k l) (hlk : l ≤ k) : Survives V B k l :=
  Protocol.survives (slowForParts hc one_laws hlk) (List.mem_singleton.mpr rfl) slowFor_complete
    rfl (hw unit one hc one_laws hlk)

end Consensus.Slate.E3

end
