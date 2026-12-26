module
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue
public import ConsensusLeanTest.Layers.Combined.TodayWeightsObligations
public import ConsensusLeanTest.Layers.Framed.Glue
public import ConsensusLeanTest.Layers.TwoProposers.Obligations
public import ConsensusLeanTest.Layers.Weights.Obligations

public section

/-! # The claims of today's Goldilocks with weights follow from the laws of its parts -/

namespace Consensus.Layers.TodayWeights

open Chain Finality Framed Paper FastLocks GiveUp TwoProposers

/-- If honest validators weigh more than a third in one weighting of a block, no votes are enough
for the block without an honest one. -/
theorem needs_honest (hn : Weights.WeightsCount) {V B : Type} [Finite V] {sets : B → Set (V → Nat)}
    {honest : Set V}
    (h : ∀ T, (sets T).Nonempty → ∃ u ∈ sets T, 3 * weight u honestᶜ < 2 * weight u Set.univ) :
    ∀ T S, ValidatorSet.twoThirdsOfEach sets T S → (S ∩ honest).Nonempty := by
  intro T S ⟨h1, h2⟩
  obtain ⟨u, hu, h3⟩ := h T h1
  by_contra hne
  have h4 : weight u S ≤ weight u honestᶜ :=
    (hn V fun _ => u).mono 0 S _ fun x hx hh => hne ⟨x, hx, hh⟩
  have := h2 u hu
  omega

theorem claims (w : LimitsWork) (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin)
    (hn : Weights.WeightsCount) (hl : SlowLocks) (hF : SlowFair) (ho : TwoProposals)
    (hg : GivingUpLowers) (hk : GivingUpKeeps) (hd : NoDispute) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro u sets committee rank r g justified K honest R
  obtain ⟨l1, l2, l3, l4⟩ := Today.locks_laws h f ha hl hF hg hk (B := B) _ committee k c (hn V u)
  have g := w.guarantees h (hn V u) R.ranks l1 l2 (ho V B).1 (ho V B).2 R.finality
    (needs_honest hn R.enough)
    (few := Overlap g sets ∧ FewOffend g sets) (fun few b b' i T T' =>
      hd V B g sets R.finality few.1 few.2 (i + 1) i (Nat.lt_succ_self i) b b' T T') _
    (w.domains V B _ r R.chain R.tied.knows).1 R.chain R.tied
      fun few q => have ⟨h1, h2⟩ := l4 _ r rfl R.chain few q; ⟨h1, l3, h2⟩
  exact ⟨g.safe, g.survives, g.final, fun few => ⟨(g.all few).1, fun v s S H hH =>
    ((g.all few).2 v s S H hH).imp_right (And.imp_left fun _ => trivial)⟩⟩

/-- Of two conflicting finalized blocks, the chain of the higher one left the height of the lower
one with another block. -/
theorem accountable (hd : NoDispute) {V B : Type} [Finite V] [PartialOrder B] :
    Accountable V B := by
  rintro f sets hf ho ⟨b, b', ⟨h, T⟩, ⟨h', T'⟩, hT, hT', hn⟩ hF
  have key : ∀ {b b' h h' T T'}, f.final b = some (h, T) → f.final b' = some (h', T') → h ≤ h' →
      OneChain T T' := by
    intro b b' h h' T T' hT hT' hh
    obtain ⟨g1, -⟩ := hf.finalize b h T hT
    obtain ⟨g2, g3, g4, -⟩ := hf.finalize b' h' T' hT'
    obtain ⟨X, hX, -, hq⟩ := hf.leave b' h g1 (by omega)
    obtain rfl := hd V B f sets hf ho hF (h + 1) h (Nat.lt_succ_self h) b b' T X hT hq
    exact hf.tree _ _ _ hX g4
  rcases le_total h h' with hh | hh
  · exact hn (key hT hT' hh)
  · exact hn (key hT' hT hh).symm

end Consensus.Layers.TodayWeights
end
