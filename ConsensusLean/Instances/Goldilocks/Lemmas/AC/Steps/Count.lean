module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

public section

/-! # Goldilocks AC: the best child from a transferred majority

The counting step of the vote transfer (Goldfish's argument, claims A1.8): if a set `SX` of
validators are supporters of `C` in a view whose support is among its votes, and the view's
voters are among `VX` with `|VX| < 2|SX|`, then every child `Cx ⪯ C` of a block `X` is
eligible (its score is a strict majority of the voters) and the best eligible child of `X`
(any other child's supporters are disjoint from `Cx`'s, so its score is strictly smaller). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- Two children of one block in a coherent tree that are compatible are equal. -/
private theorem eq_of_compatible_siblings {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {X D Cx : Blk sp.n FGP} (hD : D ∈ Φ.tree) (hCx : Cx ∈ Φ.tree)
    (hpD : D.parent = some X.root) (hpC : Cx.parent = some X.root)
    (h : Compatible Φ.tree D Cx) : D = Cx := by
  have key : ∀ {B B' : Blk sp.n FGP}, B ∈ Φ.tree → B.parent = some X.root →
      B'.parent = some X.root → Φ.Anc B B' → B = B' := by
    intro B B' hB hpB hpB' hBB'
    by_contra hne
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hBB' with rfl | ⟨Y, hBY, e⟩
    · exact hne rfl
    · -- `Y` is the tree parent of `B'`, which has the root of `B`'s parent
      have hY : Y.root = X.root := Option.some.inj (e.2.2.symm.trans hpB')
      have hYB : Y.slot < B.slot := hΦ.coherent.2 Y e.1 B hB (hpB.trans (congrArg some hY.symm))
      have := (Anc.slot_le hΦ.coherent hBY).1
      omega
  exact h.elim (key hD hpD hpC) fun h => (key hCx hpC hpD h).symm

/-- Distinct children of one block have disjoint supporters. -/
private theorem supporters_disjoint {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {V : View sp.n}
    (hsupp : V.support ⊆ V.votes) {σ : Int} {X D Cx : Blk sp.n FGP} (hD : D ∈ Φ.tree)
    (hCx : Cx ∈ Φ.tree) (hpD : D.parent = some X.root) (hp : Cx.parent = some X.root)
    (hne : D ≠ Cx) : Disjoint (supporters Φ V σ D) (supporters Φ V σ Cx) := by
  rw [Set.disjoint_left]
  rintro i ⟨hi, x, hx, hval, -, hxD⟩ ⟨-, x', hx', hval', -, hxC⟩
  obtain rfl : x = x' := by
    by_contra hxx
    exact hi ⟨x, hsupp hx, x', hsupp hx', hxx, hval, hval'⟩
  exact hne (eq_of_compatible_siblings hΦ hD hCx hpD hp (compatible_of_ancR hΦ hxD hxC))

/-- The cover count of `isBest_of_cover` from the cruder count that charges every equivocator
against `SX`. -/
theorem cover_sdiff_lt {α : Type} [Finite α] {SX E W : Set α}
    (h3 : E.ncard + (W \ SX).ncard < SX.ncard) : (W \ (SX ∪ E)).ncard < (SX \ E).ncard := by
  have := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Set.subset_union_left (t := E)) :
    W \ (SX ∪ E) ⊆ W \ SX)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard SX E (Set.toFinite _)
  have := Set.ncard_le_ncard (Set.inter_subset_right : SX ∩ E ⊆ E)
  omega

/-- **The best child, from a cover.** If every member of `SX` supports `C` or equivocates, and the
voters outside `SX` that do not equivocate are fewer than the members of `SX` that do not, then
every child `Cx ⪯ C` of a block `X` is eligible and the best eligible child of `X` (Goldfish's
score counts the equivocators for every block). -/
theorem isBest_of_cover {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {V : View sp.n}
    (hsupp : V.support ⊆ V.votes) {σ : Int} {t : Time} {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) {C : Blk sp.n FGP} {SX : Set (Fin sp.n)}
    (h1 : SX ⊆ supporters Φ V σ C ∪ equivocators V.votes)
    (h3 : (voters V.votes \ (SX ∪ equivocators V.votes)).ncard <
      (SX \ equivocators V.votes).ncard)
    {X Cx : Blk sp.n FGP} (hCx : Cx ∈ T) (hp : Cx.parent = some X.root) (hCxC : Φ.Anc Cx C) :
    IsBest sp (headScore sp Φ V σ)
      {B | B ∈ T ∧ B.parent = some X.root ∧ headEligible sp Φ t V σ B} Cx := by
  have hsC : SX ⊆ supporters Φ V σ Cx ∪ equivocators V.votes :=
    h1.trans (Set.union_subset_union_left _ ((supporters_antitone sp) FGP Φ V σ Cx C hCxC))
  -- the non-equivocating members of `SX` support `Cx`
  have hscore : (SX \ equivocators V.votes).ncard ≤ (supporters Φ V σ Cx).ncard :=
    Set.ncard_le_ncard fun i hi => (hsC hi.1).resolve_right hi.2
  have hvoters : (voters V.votes).ncard ≤ (supporters Φ V σ Cx).ncard +
      (equivocators V.votes).ncard + (voters V.votes \ (SX ∪ equivocators V.votes)).ncard := by
    refine (Set.ncard_le_ncard (t := supporters Φ V σ Cx ∪ equivocators V.votes ∪
      (voters V.votes \ (SX ∪ equivocators V.votes))) fun i hi => ?_).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    by_cases hiE : i ∈ equivocators V.votes
    · exact Or.inl (Or.inr hiE)
    by_cases hiS : i ∈ SX
    · exact Or.inl (Or.inl ((hsC hiS).resolve_right hiE))
    · exact Or.inr ⟨hi, fun h => h.elim hiS hiE⟩
  refine ⟨⟨hCx, hp, Or.inr (Or.inr ?_)⟩, fun D hD hne => Or.inl ?_⟩
  · simp only [headScore]
    omega
  -- `D`'s supporters are non-equivocating voters outside `SX`
  have hdisj := supporters_disjoint (σ := σ) hΦ hsupp (hT hD.1) (hT hCx) hD.2.1 hp hne
  have hDs : supporters Φ V σ D ⊆ voters V.votes \ (SX ∪ equivocators V.votes) :=
    fun i hi => ⟨let ⟨_, x, hx, hval, _⟩ := hi; ⟨x, hsupp hx, hval⟩,
      Or.rec (fun hiS => (hsC hiS).elim (Set.disjoint_left.1 hdisj hi) hi.1) hi.1⟩
  have := Set.ncard_le_ncard hDs
  simp only [headScore]
  omega

/-- **The best child.** -/
theorem isBest_of_majority {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {V : View sp.n}
    (hsupp : V.support ⊆ V.votes) {σ : Int} {t : Time} {T : Set (Blk sp.n FGP)}
    (hT : T ⊆ Φ.tree) {C : Blk sp.n FGP} {SX VX : Set (Fin sp.n)}
    (h1 : SX ⊆ supporters Φ V σ C) (h2 : voters V.votes ⊆ VX) (h3 : VX.ncard < 2 * SX.ncard)
    {X Cx : Blk sp.n FGP} (hCx : Cx ∈ T) (hp : Cx.parent = some X.root) (hCxC : Φ.Anc Cx C) :
    IsBest sp (headScore sp Φ V σ)
      {B | B ∈ T ∧ B.parent = some X.root ∧ headEligible sp Φ t V σ B} Cx := by
  refine isBest_of_cover hΦ hsupp hT (h1.trans Set.subset_union_left) ?_ hCx hp hCxC
  have hSX : SX ⊆ voters V.votes := fun i hi =>
    let ⟨_, x, hx, hval, _⟩ := h1 hi
    ⟨x, hsupp hx, hval⟩
  rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun i hi hE => (h1 hi).1 hE)]
  have := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Set.subset_union_left
    (t := equivocators V.votes)) : voters V.votes \ (SX ∪ equivocators V.votes) ⊆ _ \ SX)
  have := Set.ncard_sdiff_add_ncard_of_subset hSX
  have := Set.ncard_le_ncard h2
  omega

end Consensus.Goldilocks.AC

end
