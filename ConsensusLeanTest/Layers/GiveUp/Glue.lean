module
public import ConsensusLeanTest.Layers.FastLocks.Glue
public import ConsensusLeanTest.Layers.GiveUp.Level
public import ConsensusLeanTest.Layers.GiveUp.Obligations

public section

/-! # The obligations give the claims with locks that can be given up -/

namespace Consensus.Layers.GiveUp

open Chain Paper FastLocks

theorem claims (f : FastWorks) (h : ChainWorks) (hn : NumbersCount) (hl : SlowLocks)
    (hf : SlowFair) (ho : OneProposal) (hg : GivingUpLowers) (hk : GivingUpKeeps) {V B : Type}
    [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} (hc : c ≤ k) : Claims V B k c :=
  fun committee r => f.claims h hl hf (hn V) (fun _ _ => Nat.add_le_add_left hc _) (ho V B).1
    (ho V B).2 r (hg V B _ _ committee) fun few hr => hk V B _ r _ committee (hn V) hr few

end Consensus.Layers.GiveUp
end
