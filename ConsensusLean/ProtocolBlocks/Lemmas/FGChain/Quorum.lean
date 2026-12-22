module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGSafety
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! # Goldilocks FG: quorum intersection (G1.1)

Two sets of at least `q = ⌈2n/3⌉` validators meet in at least `2q − n ≥ n/3` of them. The counting
is done once over arbitrary weights (`weighted_quorum_intersection`); the stock count is its
instance at unit weights, and the dynasty snapshots use it at their frozen weights. -/

namespace Consensus.Goldilocks.FG

/-- Two sets holding at least `⌈2W/3⌉` each of the total weight `W` share at least
`2⌈2W/3⌉ − W` of it. -/
theorem weighted_quorum_intersection {V : Type} [Fintype V] [DecidableEq V] (w : V → Nat)
    (A B : Finset V) (ha : (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ A, w v)
    (hb : (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ B, w v) :
    2 * ((2 * ∑ v, w v + 2) / 3) - ∑ v, w v ≤ ∑ v ∈ A ∩ B, w v := by
  have hu : ∑ v ∈ A ∪ B, w v ≤ ∑ v, w v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hi : ∑ v ∈ A ∪ B, w v + ∑ v ∈ A ∩ B, w v = ∑ v ∈ A, w v + ∑ v ∈ B, w v :=
    Finset.sum_union_inter
  omega

/-- Under the budget `3 · w(F) < W`, two sets holding at least `⌈2W/3⌉` each share a member
outside `F`. -/
theorem weighted_quorum_share {V : Type} [Fintype V] [DecidableEq V] (w : V → Nat)
    (F A B : Finset V) (hf : 3 * ∑ v ∈ F, w v < ∑ v, w v)
    (ha : (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ A, w v)
    (hb : (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ B, w v) :
    ∃ v ∈ A ∩ B, v ∉ F := by
  by_contra h
  have hsub : A ∩ B ⊆ F := fun v hv => by
    by_contra hvf
    exact h ⟨v, hv, hvf⟩
  have hi : ∑ v ∈ A ∩ B, w v ≤ ∑ v ∈ F, w v := Finset.sum_le_sum_of_subset hsub
  have := weighted_quorum_intersection w A B ha hb
  omega

/-- Under the budget `3 · w(F) < W`, the complement of `F` holds at least `⌈2W/3⌉`. -/
theorem weighted_honest_quorum {V : Type} [Fintype V] [DecidableEq V] (w : V → Nat)
    (F : Finset V) (hf : 3 * ∑ v ∈ F, w v < ∑ v, w v) :
    (2 * ∑ v, w v + 2) / 3 ≤ ∑ v ∈ Finset.univ \ F, w v := by
  have he : ∑ v ∈ Finset.univ \ F, w v + ∑ v ∈ F, w v = ∑ v, w v :=
    Finset.sum_sdiff (Finset.subset_univ F)
  omega

/-- **G1.1.** -/
theorem quorum_intersection (gp : FGParams) : QuorumIntersection gp := by
  intro S₁ S₂ h₁ h₂
  have card (S : Finset (Fin gp.n)) : ∑ _v ∈ S, (1 : Nat) = S.card :=
    (Finset.card_eq_sum_ones S).symm
  have hn : (Finset.univ : Finset (Fin gp.n)).card = gp.n :=
    Finset.card_univ.trans (Fintype.card_fin _)
  have hq : gp.q = (2 * gp.n + 2) / 3 := rfl
  have h := weighted_quorum_intersection (fun _ => 1) S₁ S₂
    (by simp only [card, hn]; omega) (by simp only [card, hn]; omega)
  simp only [card, hn] at h
  exact ⟨by omega, by omega⟩

end Consensus.Goldilocks.FG

end
