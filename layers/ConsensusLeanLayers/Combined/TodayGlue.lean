module
public import ConsensusLeanLayers.Combined.TodayLocksGlue
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Combined.TodayObligations
public import ConsensusLeanLayers.Framed.Glue
public import ConsensusLeanLayers.TwoProposers.Obligations

public section

/-! # The claims of today's Goldilocks on paper follow from the laws of its parts -/

namespace Consensus.Layers.Today

open Chain Framed Paper FastLocks GiveUp TwoProposers

theorem backedClaims (w : LimitsWork) (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin)
    (hn : NumbersCount) (hl : SlowLocks) (hF : SlowFair) (ho : TwoProposals) (hg : GivingUpLowers)
    (hk : GivingUpKeeps) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    BackedClaims V B k c := by
  intro committee rank r g justified K enough R
  obtain ⟨l1, l2, l3, l4⟩ := locks_laws h f ha hl hF hg hk (B := B) _ committee k c (hn V)
  have g := w.guarantees h (hn V) R.ranks l1 l2 (ho V B).1 (ho V B).2 R.finality id _
    (w.domains V B _ r R.chain R.tied.knows).1 R.chain R.tied
      fun few q => have ⟨h1, h2⟩ := l4 _ r rfl R.chain few q; ⟨h1, l3, h2⟩
  exact ⟨g.safe, g.live, g.survives, g.final, g.heads, fun few v s S H hH =>
    (g.stops few v s S H hH).imp_right (And.imp_left (And.imp_left fun _ => trivial))⟩

/-- A fixed set is a case of this. -/
theorem claims_of_backed {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
    (h : BackedClaims V B k c) : Claims V B k c := by
  intro committee rank r f justified K honest R
  have g := h committee rank r f justified K _ R.toBacked
  exact ⟨g.safe, g.live, g.survives, g.final, fun few => g.heads (R.finality.binds few),
    fun few => g.stops (R.finality.binds few)⟩

theorem claims (w : LimitsWork) (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin)
    (hn : NumbersCount) (hl : SlowLocks) (hF : SlowFair) (ho : TwoProposals) (hg : GivingUpLowers)
    (hk : GivingUpKeeps) {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    Claims V B k c := claims_of_backed (backedClaims w h f ha hn hl hF ho hg hk)

end Consensus.Layers.Today
end
