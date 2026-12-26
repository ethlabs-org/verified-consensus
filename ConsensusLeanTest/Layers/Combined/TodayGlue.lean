module
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue
public import ConsensusLeanTest.Layers.Combined.TodayObligations
public import ConsensusLeanTest.Layers.Framed.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Obligations

public section

/-! # The claims of today's Goldilocks on paper follow from the laws of its parts -/

namespace Consensus.Layers.Today

open Chain Framed Paper FastLocks GiveUp TwoProposers

theorem claims (w : LimitsWork) (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin)
    (hn : NumbersCount) (hl : SlowLocks) (hF : SlowFair) (ho : TwoProposals) (hg : GivingUpLowers)
    (hk : GivingUpKeeps) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    Claims V B k c := by
  intro committee rank r g justified K honest R
  obtain ⟨l1, l2, l3, l4⟩ := locks_laws h f ha hl hF hg hk (B := B) _ committee k c (hn V)
  have g := w.claims h (hn V) R.ranks l1 l2 (ho V B).1 (ho V B).2 R.finality R.enough _
    (w.domains V B _ r R.chain R.tied.knows).1 R.chain R.tied
      fun few q => have ⟨h1, h2⟩ := l4 _ r rfl R.chain few q; ⟨h1, l3, h2⟩
  exact ⟨g.safe, g.survives, g.final, fun few => ⟨(g.all few).1, fun v s S H hH =>
    ((g.all few).2 v s S H hH).imp_right (And.imp_left fun _ => trivial)⟩⟩

end Consensus.Layers.Today
end
