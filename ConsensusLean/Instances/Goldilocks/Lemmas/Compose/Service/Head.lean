module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count

public section

/-! # Goldilocks AC: the head reaches the record, and the confirmed tip is the record

The fork-choice half of A1.6, at one AC state and a well-formed frame. `ac_head` walks the viable
tree from the anchor (the deepest of the live lock blocks and `F`) with the latest view. It
ends at a descendant of a block `R` of the tree when the anchor is compatible with `R` and either
`R` is at or below the anchor, or `R` is in the viable tree and a strict majority of the latest
view's voters support it (`anc_acHead`): on the path from the anchor to `R`, the child towards `R`
extends `F` (the anchor is at least as deep as `F`), is eligible by majority, and is
the best child, since a validator that supports a sibling cannot support it (the view's support is
among its votes, and a non-equivocator has one vote). When the head extends the record's block,
`ac_confirmed` is that block (`acConfirmed_eq`); when the tree holds no block named by the record,
it is `Φ.F` (`acConfirmed_eq_F`). -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- **The head reaches `R`.** At a well-formed frame, `ac_head(𝒜, Φ, t)` extends `R ∈ Φ.tree`
when the anchor is compatible with `R`, and `R` is at or below the anchor, or `R` is in the
viable tree and a strict majority of the latest view's voters support it. -/
theorem anc_acHead {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time}
    {R : Blk sp.n FGP} (hR : R ∈ Φ.tree) (hcomp : Compatible Φ.tree (getAnchor sp A Φ t) R)
    (hsup : Φ.Anc R (getAnchor sp A Φ t) ∨ (R ∈ Φ.viableTree Φ.tree ∧
      (voters (latestView sp A Φ t).1.votes).ncard <
        2 * (supporters Φ (latestView sp A Φ t).1 (latestView sp A Φ t).2 R).ncard)) :
    Φ.Anc R (acHead sp A Φ t) := by
  set V := (latestView sp A Φ t).1
  set s := (latestView sp A Φ t).2
  set a := getAnchor sp A Φ t
  have hvt : Φ.viableTree Φ.tree ⊆ Φ.tree := Frame.viableTree_subset
  have haT : a ∈ Φ.tree := getAnchor_mem hΦ.rooted.1 A t
  have hfa : Φ.Anc Φ.F a := finalized_anc_getAnchor hΦ A t
  change Φ.Anc R (getHead sp A Φ t (Φ.viableTree Φ.tree) V s)
  rw [getHead_eq_ghost]
  by_cases hRa : Φ.Anc R a
  · exact hRa.trans (anc_ghost hvt _ haT)
  have haR := hcomp.resolve_right hRa
  obtain ⟨hRv, hmaj⟩ := hsup.resolve_left hRa
  refine anc_ghost_of_best hΦ.coherent hvt (hΦ.finite.subset hvt) hR _ haR
    (Set.ncard_le_ncard (fun X hX => hX.1.1) hΦ.finite) fun X haX hXR hne => ?_
  obtain rfl | ⟨Y, hXY, hYR⟩ := Relation.ReflTransGen.cases_head_iff.1 hXR
  · exact absurd rfl hne
  obtain ⟨W, hW, hWv, hRW⟩ := Frame.viableTree_witness hRv
  have hYv : Y ∈ Φ.viableTree Φ.tree := Frame.mem_viableTree_iff.mpr
    ⟨hXY.2.1, (hfa.trans haX).tail hXY, W, hW, hWv, hYR.trans hRW⟩
  have hsub : V.support ⊆ V.votes := by
    intro v hv
    simp only [V, latestView, voteView, voteViewList, View.ofLists, Set.mem_ofPred_eq,
      List.mem_filter] at hv ⊢
    exact hv.1
  exact ⟨Y, isBest_of_majority hΦ hsub hvt subset_rfl subset_rfl hmaj hYv hXY.2.2 hYR, hYR⟩

/-- **The confirmed tip is the record** when the head extends the block `R` of the tree named by
`latest_confirmed`. -/
theorem acConfirmed_eq {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time}
    {R : Blk sp.n FGP} (hR : R ∈ Φ.tree) (hr : R.root = A.latestConfirmed)
    (hH : Φ.Anc R (acHead sp A Φ t)) : acConfirmed sp A Φ t = R := by
  have hl : lookup Φ A.latestConfirmed = some R := hr ▸ lookup_of_mem hΦ hR
  have hCR := (acConfirmed_lower hΦ A t).2.1
  rw [hl, Option.getD_some] at hCR
  refine Anc.antisymm hΦ.coherent hCR ?_
  set S := {X | X ∈ Φ.tree ∧ Φ.Anc X R ∧ (Φ.Anc X (acHead sp A Φ t) ∨ True)}
  have hS : S ⊆ Φ.tree := fun _ hX => hX.1
  have hRS : R ∈ S := ⟨hR, .refl, Or.inl hH⟩
  obtain ⟨D, hD⟩ := exists_deepest hΦ hS ⟨R, hRS⟩
  have hC : acConfirmed sp A Φ t = D := by
    unfold acConfirmed
    simp only [hl, Option.getD_some]
    change (deepest Φ S).getD Φ.F = D
    rw [hD, Option.getD_some]
  exact hC ▸ anc_deepest hΦ hS (fun B hB C hC => anc_total hΦ.coherent hB.2.1 hC.2.1) hD R hRS

/-- **The confirmed tip falls back to `Φ.F`** when the tree holds no block named by
`latest_confirmed`. -/
theorem acConfirmed_eq_F {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {t : Time}
    (hr : ¬ InTree Φ A.latestConfirmed) : acConfirmed sp A Φ t = Φ.F := by
  have hl : lookup Φ A.latestConfirmed = none := by
    unfold lookup
    exact dite_eq_right hr
  obtain ⟨hC, hCF, -⟩ := acConfirmed_lower hΦ A t
  rw [hl, Option.getD_none] at hCF
  exact Anc.antisymm hΦ.coherent hCF (hΦ.rooted.2 _ hC)

end Consensus.Goldilocks.AC

end
