module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

/-! # Transfer through the old status split

As in the beacon cover argument, a carried signature can count as a wildcard on both
sides; only a non-equivocating signer can give the winning side a strict edge. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem node_eq {a b : Node} (hr : a.root = b.root) (hs : a.status = b.status) :
    a = b := by
  cases a; cases b; congr

private theorem slot_le_of_extends {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (h : Extends Φ a b)
    {A : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = a.root) :
    ∃ B ∈ Φ.tree, B.root = b.root ∧ A.slot ≤ B.slot := by
  induction h with
  | refl => exact ⟨A, hA, ha, le_rfl⟩
  | @tail x y _ he ih =>
    obtain ⟨B, hB, hBx, hAB⟩ := ih
    obtain ⟨C, hC, hCx, he | he⟩ := he
    · obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨C, hC, he.2.1.symm, hAB⟩
    · obtain ⟨_, D, hD, hDy, hCD⟩ := he
      obtain rfl := hRoot hC hB (hCx.trans hBx.symm)
      exact ⟨D, hD, hDy, hAB.trans hCD.2.1.le⟩

private theorem rank_lt_of_edge {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (hab : RefinedEdge Φ a b) :
    Confirmation.rank Φ a < Confirmation.rank Φ b := by
  let ancestors (x : Node) := {B ∈ Φ.tree | Extends Φ ⟨B.root, .pending⟩ x}
  have hFin : (ancestors b).Finite := hTree.subset Set.inter_subset_left
  have hsub : ancestors a ⊆ ancestors b := fun _ h => ⟨h.1, h.2.tail hab⟩
  change 2 * (ancestors a).ncard + _ < 2 * (ancestors b).ncard + _
  obtain ⟨A, hA, hAa, he | he⟩ := hab
  · have h := Set.ncard_le_ncard hsub hFin
    simp only [he.1, he.2.2, ite_true, ite_false]
    omega
  · obtain ⟨hb, B, hB, hBb, hAB⟩ := he
    have hStrict : ancestors a ⊂ ancestors b := by
      refine Set.ssubset_iff_exists.mpr ⟨hsub, B, ⟨hB, ?_⟩, ?_⟩
      · suffices (⟨B.root, .pending⟩ : Node) = b from this ▸ Relation.ReflTransGen.refl
        exact node_eq hBb hb.symm
      · intro h
        obtain ⟨D, hD, hDa, hBD⟩ := slot_le_of_extends hRoot h.2 hB rfl
        obtain rfl := hRoot hD hA (hDa.trans hAa.symm)
        exact (not_lt_of_ge hBD) hAB.2.1
    have hlt := Set.ncard_lt_ncard hStrict hFin
    simp only [hb, ite_true]
    split <;> omega

private theorem rank_lt_of_extends {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (h : Extends Φ a b)
    (hne : a ≠ b) : Confirmation.rank Φ a < Confirmation.rank Φ b := by
  induction h with
  | refl => contradiction
  | @tail x _ _ he ih =>
    have hstep := rank_lt_of_edge hTree hRoot he
    by_cases h : a = x
    · rwa [h]
    · exact (ih h).trans hstep

/-- The stock optimistic count pays the cover margin when equivocal signers are strictly
below half the assigned committee. At equality the arithmetic permits a score tie, which
does not guarantee transfer of EMPTY. -/
theorem optimistic_cover_margin (S K E : Finset (Fin n)) (hOpt : 3 * K.card ≤ 4 * S.card)
    (hFault : 2 * E.card < K.card) : K.card + E.card < 2 * S.card := by
  omega

private theorem filter_eq_of_mem_iff {α : Type} {p q : α → Prop} {s : Finset α}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a ∈ s, p a ↔ q a) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := Finset.filter_congr h

end Consensus.EpbsGoldilocks

end
