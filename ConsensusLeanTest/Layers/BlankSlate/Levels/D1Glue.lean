module
public import ConsensusLeanTest.Layers.BlankSlate.Levels.D1Obligations
public import ConsensusLeanTest.Layers.BlankSlate.Levels.G3Glue
public import ConsensusLeanTest.Layers.BlankSlate.Carry.Glue

public section

/-! # D1: the obligations are enough

The claims of the chain come from the glue of the carrying family, used as it is. -/

namespace Consensus.Slate.D1

open Consensus.Slate.Voting Consensus.Slate.Carry

variable {V B : Type} [PartialOrder B] [OrderBot B] {k : Nat}

theorem safe (h1 : Stepped V B k) (h2 : Rested V B k) (h3 : Lasting V B k) : Safe V B k :=
  fun e honest h hf _ => safeAt (h1 e honest h hf.finalVoted hf.foundAllowed) (h2 e honest h)
    fun _ => h3 e honest h hf

theorem live (h1 : Stepped V B k) (h2 : Rested V B k) (h3 : Lasting V B k) (h5 : Led V B k) :
    Live V B k := fun e honest h hf _ =>
  liveAt (h1 e honest h hf.finalVoted hf.foundAllowed) (h2 e honest h) (fun _ => h3 e honest h hf)
    (h5 e honest h hf.foundAllowed hf.sameFrame)

theorem survives (h1 : Stepped V B k) (h2 : Rested V B k) (h4 : Outaged V B k) : Survives V B k :=
  fun e honest h hf => Carry.survives (h1 e honest h hf.finalVoted hf.foundAllowed)
    (h2 e honest h) (h4 e honest h hf.finalVoted hf.votedPasses)

omit [OrderBot B] in
theorem accountable (hq : G3.Crossed V B) : Accountable V B := G3.accountable hq

theorem agrees (hh : G3.HonestInQuorum V) (hl : LocksAgree V B k) : Agrees V B k := by
  rintro e honest hF hf hhon m o v s C O hsm hC b ⟨h, T⟩ hb
  obtain ⟨-, -, -, hL, -⟩ := hF.finality.finalize b h T hb
  obtain ⟨w, hw, hwS⟩ := hh honest _ hhon hL
  obtain ⟨t, ht⟩ := hF.fromLocks b h T w hw hwS
  exact hl e honest hF hf m o v s C O hsm hC w t T ht

end Consensus.Slate.D1

end
