module
public import ConsensusLeanLayers.Combined.TodayLocksGlue
public import ConsensusLeanLayers.Combined.TodayWeightsObligations
public import ConsensusLeanLayers.Framed.Glue
public import ConsensusLeanLayers.TwoProposers.Obligations
public import ConsensusLeanLayers.Weights.Obligations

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

/-- With few offenders nothing is disputed. -/
theorem no_dispute (hn : Weights.WeightsCount) (hd : FirstDispute) {V B : Type} [Finite V]
    [PartialOrder B] {f : Record V B} {sets : B → Set (V → Nat)}
    (hf : f.Rules (ValidatorSet.twoThirdsOfEach sets)) (ho : Overlap f sets)
    (few : FewOffend f sets) (h : Nat) : Undisputed f (ValidatorSet.twoThirdsOfEach sets) h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro i hi b b' T T' hT hT'
  by_contra hne
  obtain ⟨u, ⟨hu, -⟩, h1⟩ := hd V B f sets hf ho b b' i T T' hne hT hT' (ih i hi)
  have h2 := few b i T (hf.finalize b i T hT).2.2.2.1 u hu
  have h3 := (hn V fun _ => u).mono 0
    ({v | (v, i, T) ∈ f.finalizing b} ∩ {v | (v, i, T') ∈ f.leaving b'}) (offenders f i) fun x hx =>
      ⟨b, b', T, T', hne, hx.1, hx.2⟩
  omega

/-- So finality does not rule itself out. -/
theorem binds (hn : Weights.WeightsCount) (hd : FirstDispute) {V B : Type} [Finite V]
    [PartialOrder B] {f : Record V B} {sets : B → Set (V → Nat)}
    (hf : f.Rules (ValidatorSet.twoThirdsOfEach sets)) (ho : Overlap f sets)
    (few : FewOffend f sets) : f.Binds :=
  hf.binds_of (justified := fun _ => none) fun b b' i T T' hT hT' =>
    no_dispute hn hd hf ho few (i + 1) i (Nat.lt_succ_self i) b b' T T' hT hT'.2.1

theorem claims (w : LimitsWork) (h : ChainWorks) (f : FastWorks) (ha : AddsUpWithin)
    (hn : Weights.WeightsCount) (hl : SlowLocks) (hF : SlowFair) (ho : TwoProposals)
    (hg : GivingUpLowers) (hk : GivingUpKeeps) (hd : FirstDispute) {V B : Type} [Finite V]
    [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro u sets committee rank r g justified K honest R
  obtain ⟨l1, l2, l3, l4⟩ := Today.locks_laws h f ha hl hF hg hk (B := B) _ committee k c (hn V u)
  have g := w.guarantees h (hn V u) R.ranks l1 l2 (ho V B).1 (ho V B).2 R.finality
    (few := Overlap g sets ∧ FewOffend g sets) (fun few => binds hn hd R.finality few.1 few.2) _
    (w.domains V B _ r R.chain R.tied.knows).1 R.chain
    (R.tied.toBacked (needs_honest hn R.enough))
      fun few q => have ⟨h1, h2⟩ := l4 _ r rfl R.chain few q; ⟨h1, l3, h2⟩
  exact ⟨g.safe, g.live, g.survives, g.final, g.heads, fun few v s S H hH =>
    (g.stops few v s S H hH).imp_right (And.imp_left (And.imp_left fun _ => trivial))⟩

/-- Of two conflicting finalized blocks, the chain of the higher one left the height of the lower
one with another block. So there is a dispute, and also a lowest one. -/
theorem accountable (hd : FirstDispute) {V B : Type} [Finite V] [PartialOrder B] :
    Accountable V B := by
  rintro f sets hf ho ⟨b, b', ⟨h, T⟩, ⟨h', T'⟩, hT, hT', hn⟩
  have key : ∀ {b b' h h' T T'}, f.final b = some (h, T) → f.final b' = some (h', T') → h ≤ h' →
      ¬ OneChain T T' → ¬ ∀ i, Undisputed f (ValidatorSet.twoThirdsOfEach sets) i := by
    intro b b' h h' T T' hT hT' hh hn hall
    obtain ⟨g1, -⟩ := hf.finalize b h T hT
    obtain ⟨g2, g3, g4, -⟩ := hf.finalize b' h' T' hT'
    obtain ⟨X, hX, -, hq⟩ := hf.leave b' h g1 (by omega)
    obtain rfl := hall (h + 1) h (Nat.lt_succ_self h) b b' T X hT hq
    exact hn (hf.tree _ _ _ hX g4)
  have some : ¬ ∀ i, Undisputed f (ValidatorSet.twoThirdsOfEach sets) i :=
    (le_total h h').elim (fun hh => key hT hT' hh hn) fun hh => key hT' hT hh fun h => hn h.symm
  by_contra hno
  refine some fun i => ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hj c c' X X' hX hX'
  by_contra hne
  exact hno ⟨c, c', j, X, X', hne, hX, hX', ih j hj,
    hd V B f sets hf ho c c' j X X' hne hX hX' (ih j hj)⟩

end Consensus.Layers.TodayWeights
end
