module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameSourceGeometry

public section

/-! # Goldilocks under `Sleepy`: honest sources of a crossing

The actual-store geometry is generic in the AC (`Compose/Run/FrameSourceGeometry`). These
facades supply the FG projection of the Goldilocks run and retain the established vocabulary.
The frame geometry imports this module privately. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

section Geometry

variable {ini} (hrun : GoldilocksRun proposer dg H tr ini)
  (hnc : NoCollRun dg tr)
  (hf : 2 * Hᶜ.ncard < sp.n)
  {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A crossing quorum has an honest attestation, whose source satisfies `G`. -/
theorem frame_crossing_source_of [sp.toParams.fg.StockRule]
    (hrun : GoldilocksRun proposer dg H tr ini)
    (_hnc : NoCollRun dg tr) (hf : 2 * Hᶜ.ncard < sp.n) (hy : y ∈ H)
    {h₀ : Nat} (hsrc : RowsAbove tr H G y i h₀)
    {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y i).fg.tree) {j : Nat} (hj0 : h₀ ≤ j) (hj1 : 1 ≤ j)
    (hj2 : j < ((tr.state y i).fg.σ W.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W ∧
      ((tr.state y i).fg.σ E.root).h = j ∧ ((tr.state y i).fg.σ E.root).Th = E.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D E.root := by
  have hs := hsrc.toFrameGeometry
  obtain ⟨E, hE, hEW, hEh, hET, D, hD, hDs⟩ :=
    FrameGeometry.frame_crossing_source_of hrun.toLocalRun hf hy hs hW hj0 hj1 hj2
  exact ⟨E, hE, hEW, hEh, hET, D, hD, isHonestSource_iff.2 (FrameGeometry.isHonestSource_iff.1 hDs)⟩

end Geometry

end Consensus.Goldilocks.Compose

end
