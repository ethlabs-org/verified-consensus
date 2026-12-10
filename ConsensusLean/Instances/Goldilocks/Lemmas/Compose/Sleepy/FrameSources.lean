module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameNamed

public section

/-! # Goldilocks under `Sleepy`: the named block of a crossing and the justification's source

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

include hrun hnc hf hy in
/-- **Fact N** (`FrameGeometry.frame_named_source_of`): below a held block `W` above height
`j ≥ 1` lies its entry at `j`, and an honest crossing row at `j` names a block `N` of `y`'s `K`
at height `j`, held when it extends `Σ.F`, with a source satisfying `G` above it. -/
theorem frame_named_source_of {h₀ : Nat} (hsrc : RowsFrom tr H G y i h₀)
    {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y i).fg.tree) {j : Nat} (hj0 : h₀ ≤ j) (hj1 : 1 ≤ j)
    (hj2 : j < ((tr.state y i).fg.σ W.root).h) :
    ∃ E ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc E W ∧
      ((tr.state y i).fg.σ E.root).h = j ∧ ((tr.state y i).fg.σ E.root).Th = E.root ∧
      ∃ N ∈ (tr.state y i).fg.keptSet, ((tr.state y i).fg.keptσ N.root).h = j ∧
        ((tr.state y i).fg.keptσ N.root).Th = N.root ∧
        (Anc (tr.state y i).fg.keptSet (tr.state y i).fg.F N → N ∈ (tr.state y i).fg.tree) ∧
        N ∈ tr.HonestBlocks H ∧
        ∃ D, G D ∧ IsHonestSource tr H D N.root ∧ Anc (tr.HonestBlocks H) N D := by
  obtain ⟨E, hE, hEW, hEh, hET, N, hN, hNh, hNT, hNt, hNU, D, hD, hDs, hND⟩ :=
    FrameGeometry.frame_named_source_of hrun.toLocalRun hnc hf hy hsrc.toFrameGeometry hW hj0
      hj1 hj2
  exact ⟨E, hE, hEW, hEh, hET, N, hN, hNh, hNT, hNt, hNU, D, hD,
    isHonestSource_iff.2 (FrameGeometry.isHonestSource_iff.1 hDs), hND⟩

include hrun hnc hf hy in
/-- **The named block above a held block** (`FrameGeometry.frame_named_above`): below a block `W`
above `j`, for a block `B` of the frame lower than `j` and compatible with every source, the named
block of the honest crossing row at `j` is held, above `B`, at height `j` and entering it, with a
source above it. -/
theorem frame_named_above {h₀ : Nat} (hsrc : RowsFrom tr H G y i h₀)
    {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : W ∈ (tr.state y i).fg.tree) {j : Nat} (hj0 : h₀ ≤ j) (hj1 : 1 ≤ j)
    (hj2 : j < ((tr.state y i).fg.σ W.root).h) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (Node.frame (tr.state y i)).tree) (hBj : ((tr.state y i).fg.σ B.root).h < j)
    (hGB : ∀ D, G D → Compatible (tr.HonestBlocks H) D B) :
    ∃ N ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc B N ∧
      ((tr.state y i).fg.σ N.root).h = j ∧ ((tr.state y i).fg.σ N.root).Th = N.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D N.root ∧ Anc (tr.HonestBlocks H) N D := by
  obtain ⟨N, hN, hBN, hNh, hNT, D, hD, hDs, hND⟩ :=
    FrameGeometry.frame_named_above hrun.toLocalRun hnc hf hy hsrc.toFrameGeometry hW hj0 hj1
      hj2 hB hBj hGB
  exact ⟨N, hN, hBN, hNh, hNT, D, hD,
    isHonestSource_iff.2 (FrameGeometry.isHonestSource_iff.1 hDs), hND⟩

include hrun hnc hf hy in
/-- **The justification has an honest source**: at `h_j ≥ 1`, `Σ.J` is an entry block of height
`h_j`, and an honest attestation of its target quorum has a source satisfying `G`. -/
theorem justified_honest_source_of (hsrc : RowsAbove tr H G y i (tr.state y i).fg.hj)
    (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D (tr.state y i).fg.J.root := by
  have hs := hsrc.toFrameGeometry
  obtain ⟨hh, hT, D, hD, hDs⟩ := FrameGeometry.justified_honest_source_of
    hrun.toLocalRun (projFG_localRun hrun hnc) hf hy hs hj
  exact ⟨hh, hT, D, hD, isHonestSource_iff.2 (FrameGeometry.isHonestSource_iff.1 hDs)⟩

include hrun hnc hf hy in
/-- `justified_honest_source_of` with the sources keyed on the rows' heights. -/
theorem justified_honest_source_from (hsrc : RowsFrom tr H G y i (tr.state y i).fg.hj)
    (hj : 1 ≤ (tr.state y i).fg.hj) :
    ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root ∧
      ∃ D, G D ∧ IsHonestSource tr H D (tr.state y i).fg.J.root := by
  obtain ⟨hh, hT, D, hD, hDs⟩ := FrameGeometry.justified_honest_source_from
    hrun.toLocalRun (projFG_localRun hrun hnc) hf hy hsrc.toFrameGeometry hj
  exact ⟨hh, hT, D, hD, isHonestSource_iff.2 (FrameGeometry.isHonestSource_iff.1 hDs)⟩

end Geometry

end Consensus.Goldilocks.Compose

end
