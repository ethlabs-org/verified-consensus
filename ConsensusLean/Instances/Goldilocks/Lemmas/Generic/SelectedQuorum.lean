module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1

public section

/-! # Selected quorum facts at actual observations

A certificate retains the configuration and height at which its test counted.
Cache extraction needs only one honest signer; supplying an honest quorum and
sharing signers use the stronger live budget. Compatibility covers any two
counted certificates at the same height, regardless of certificate kind.
-/

namespace Consensus.Goldilocks.Generic

/-- Run-local certificate suppliers for quorum-parametric row kernels. -/
structure SelectedQuorumFacts {P : Params} {A : NodeAC P} {ι : Type}
    (K : QuorumFamily ι P.n) (tr : RunTrace A) (H : Time → Set (Fin P.n)) where
  H_antitone : Antitone H
  Counted : Fin P.n → Nat → ι → Finset (Fin P.n) → Nat → Nat → Prop
  CacheBudget : ι → Time → Prop
  LiveBudget : ι → Time → Prop
  cache_mono : ∀ cfg t t', CacheBudget cfg t → t' ≤ t → CacheBudget cfg t'
  live_mono : ∀ cfg t t', LiveBudget cfg t → t' ≤ t → LiveBudget cfg t'
  counted_quorum : ∀ y i cfg Q root j, Counted y i cfg Q root j → (K.model cfg).Q Q
  cache_quorum : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk),
      X.root = P.genesisRoot ∨ ∃ cfg Q j, Counted y i cfg Q X.root j ∧
        ∀ v ∈ Q, ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
          a.val = v ∧ a.T = X.root
  cache_honest : ∀ y i cfg Q root j t, Counted y i cfg Q root j → CacheBudget cfg t →
    ∃ v ∈ Q, v ∈ H t
  honest_supply : letI := Classical.propDecidable; ∀ cfg t, LiveBudget cfg t →
    (K.model cfg).Q (Finset.univ.filter (fun v => v ∈ H t))
  compat : ∀ y i t z k u cfg Q r j cfg' Q' r' d,
    0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    (∀ horizon ∈ tr.observationHorizon, t ≤ horizon) →
    0 ≤ u → (∀ q < k, tr.time q ≤ u) → z ∈ H u →
    (∀ horizon ∈ tr.observationHorizon, u ≤ horizon) →
    Counted y i cfg Q r j → Counted z k cfg' Q' r' j →
      LiveBudget cfg d → LiveBudget cfg' d → K.Compat cfg cfg'
  share : ∀ cfg cfg' t Q Q', K.Compat cfg cfg' → LiveBudget cfg t → LiveBudget cfg' t →
    (K.model cfg).Q Q → (K.model cfg').Q Q' → ∃ v ∈ Q ∩ Q', v ∈ H t

/-- Crossing suppliers retain accepted certificates and held rows without
exposing the replay implementation to the healing kernels. Both certificates
are counted at the same semantic height, not necessarily the pre-step height. -/
structure SelectedCrossingFacts {P : Params} {A : NodeAC P} {ι : Type}
    {K : QuorumFamily ι P.n} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    (facts : SelectedQuorumFacts K tr H) where
  finalized : ∀ y i t z k u,
    0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    0 ≤ u → (∀ q < k, tr.time q ≤ u) → z ∈ H u →
    ∀ X F W : A.Blk,
    X ∈ (tr.state y i).fg.tree → F.root = ((tr.state y i).fg.σ X.root).F →
    W ∈ (tr.state z k).fg.tree →
    ((tr.state y i).fg.σ X.root).hF < ((tr.state z k).fg.σ W.root).h →
    (∀ Y ∈ (tr.state z k).fg.tree, (tr.state z k).fg.Anc Y W → Y.root ≠ F.root) →
    ∃ R cfg cfg' Q Q',
      facts.Counted y i cfg Q ((tr.state y i).fg.σ X.root).F
        ((tr.state y i).fg.σ X.root).hF ∧
      facts.Counted z k cfg' Q' R ((tr.state y i).fg.σ X.root).hF ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ (tr.state y i).fg.tree,
          (tr.state y i).fg.Anc Y X ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ (tr.state z k).fg.tree,
          (tr.state z k).fg.Anc Y W ∧ b ∈ Y.fgPayload) ∧
          a.val = v ∧ FG.slashable a b
  justified : ∀ y i t z k u,
    0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    0 ≤ u → (∀ q < k, tr.time q ≤ u) → z ∈ H u →
    ∀ B B' : A.Blk,
    B ∈ (tr.state y i).fg.tree → B' ∈ (tr.state z k).fg.tree →
    ((tr.state y i).fg.σ B.root).hj = ((tr.state z k).fg.σ B'.root).hj →
    ((tr.state y i).fg.σ B.root).J ≠ ((tr.state z k).fg.σ B'.root).J →
    ∃ cfg cfg' Q Q',
      facts.Counted y i cfg Q ((tr.state y i).fg.σ B.root).J
        ((tr.state y i).fg.σ B.root).hj ∧
      facts.Counted z k cfg' Q' ((tr.state z k).fg.σ B'.root).J
        ((tr.state y i).fg.σ B.root).hj ∧
      ∀ v ∈ Q ∩ Q',
        ∃ a, (∃ Y ∈ (tr.state y i).fg.tree,
          (tr.state y i).fg.Anc Y B ∧ a ∈ Y.fgPayload) ∧
        ∃ b, (∃ Y ∈ (tr.state z k).fg.tree,
          (tr.state z k).fg.Anc Y B' ∧ b ∈ Y.fgPayload) ∧
          a.val = v ∧ FG.slashable a b

end Consensus.Goldilocks.Generic
end
