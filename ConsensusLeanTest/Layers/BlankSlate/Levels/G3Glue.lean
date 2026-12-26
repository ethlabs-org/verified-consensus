module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G3Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Finality.Glue

public section

/-! # G3: the obligations are enough -/

namespace Consensus.Slate.G3

open Consensus.Slate.Voting Consensus.Slate.Finality Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

omit [OrderBot B] in
theorem accountable (hq : Crossed V B) : Accountable V B := fun f hf =>
  Finality.accountable (hq f) hf

theorem agrees (hh : HonestInQuorum V) (hl : LocksAgree V B k) : Agrees V B k := by
  rintro r f honest hF hhon m e v s C O hsm hC b ⟨h, T⟩ hb
  obtain ⟨-, -, -, hL, -⟩ := hF.finality.finalize b h T hb
  obtain ⟨w, hw, hwS⟩ := hh honest _ hhon hL
  obtain ⟨t, ht⟩ := hF.fromLocks b h T w hw hwS
  exact hl r hF.chain m e v s C O hsm hC w t T ht

end Consensus.Slate.G3

end
