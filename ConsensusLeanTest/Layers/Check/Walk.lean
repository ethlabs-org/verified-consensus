module
public import ConsensusLeanTest.Layers.Check.Guide
public import ConsensusLeanTest.Layers.Walk.Obligations
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lemmas

public section

/-! # A check of the obligations of the level with the walk

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Walk

open Chain Relation

theorem walkReads : WalkReads := by
  intro V B _ _ size rank known Λ b r P hc hk h
  have sees : ∀ {v s} {S : Votes V B}, S ⊆ r.knownVotes b v s → ∀ {C}, Majority size s S S C → ∀ D ≤ C, D ∈ known v (s + 1) := by
    intro v s S hS C hC D hD
    obtain ⟨x, X, hX, hCX⟩ := voter hc hC
    exact hk.below _ _ X (hk.voted v s x X (hS hX)) D (hD.trans hCX)
  refine ⟨⟨fun _ _ => ⊥, fun _ _ => True, fun _ _ => Or.inl rfl, fun _ _ _ => trivial, fun v s R C hR hC => ?_, fun s v hv C hC _ => (h.results s v hv C).1 hC,
    fun v s L S H ⟨X, hX, hw, _⟩ Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw), fun s v hv L H ⟨X, hX, hw, he⟩ C hC hCL _ => ?_⟩, ⟨fun _ _ => rfl, fun _ _ => trivial⟩, ?_⟩
  · by_cases hv : v ∈ r.awake s
    · exact Or.inl ((h.results s v hv C).2 ⟨R, hR, hC⟩)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  · have : OneChain C X := hX.1.elim (fun h => h ▸ Or.inr bot_le) (hCL X)
    exact this.elim (·.trans (walk_le hw)) fun hle => walk_le
      (walkPasses V B size rank _ _ s _ X C H hc h.tree (hk.finite v _) hle hC (fun D _ hD => sees Set.subset_union_right hC D hD) hw he).2
  · intro s v hv w hw S al _ Has h0 _ _ L L' hL hL' H ⟨X, hX, h1, h2⟩ H' ⟨X', hX', h1', h2'⟩
    change ReflTransGen (byScore _ _ _ _ _ _).Step X' H' at h1'
    change (byScore _ _ _ _ _ _).children H' = ∅ at h2'
    rw [← al.byScore] at h1' h2'
    have hS : S ⊆ r.knownVotes b v s := (h.keeps s v hv 4 5 (by omega)).trans Set.subset_union_left
    have mX : Majority size s S S X := hX.1.elim (fun h => h ▸ h0) (hL X)
    have mX' : Majority size s S S X' := hX'.1.elim (fun h => h ▸ h0) (hL' X')
    obtain ⟨C, hC, h3, h4⟩ : ∃ C, Majority size s S S C ∧ X ≤ C ∧ X' ≤ C := (share hc h.tree mX mX').elim (fun h => ⟨X', mX', h, le_rfl⟩) fun h => ⟨X, mX, le_rfl, h⟩
    refine walksMeet V B size rank (known v (s + 1)) (known w (s + 1)) Set.univ Set.univ s S X X' C H H' hc h.tree (hk.finite v _) (hk.finite w _) h3 h4 hC (fun D _ hD => sees hS hC D hD)
      (fun D _ hD => sees Set.subset_union_right (al.majority ▸ hC) D hD) trivial trivial (fun D _ hD => ?_) h1 h2 h1' h2'
    -- those that voted twice are fewer than half, so somebody else voted for `D`
    obtain ⟨x, ⟨Y, hY, hDY⟩, ho⟩ : (support S S D).Nonempty := by
      by_contra hn
      have a5 := score_eq (s := s) (votes := S) hc D
      rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a5
      have a6 := score_eq (s := s) (votes := S) hc C
      have a7 := hc.mono s (votedTwice S ∪ support S S C) (heard S) (by rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩) <;> exact ⟨X, hX⟩)
      have hD : size s (heard S) < 2 * score size s S D := hD
      unfold Majority at hC
      change score size s S C ≤ _ at a7
      omega
    have k1 : D ∈ known v (s + 1) := hk.below _ _ Y (hk.voted v s x Y (hS hY)) D hDY
    have k2 : D ∈ known w (s + 1) := hk.below _ _ Y (hk.voted w s x Y (Or.inr ((al.2 x (once_iff.2 ho) Y).1 hY))) D hDY
    exact ⟨⟨fun _ => k2, fun _ => k1⟩, fun _ => trivial, fun _ => trivial⟩

theorem walkHeads : WalkHeads := by
  classical
  intro V B _ _ _ size rank known Λ b r P hi hk ht hl fin v s votes
  have flock : (P.binds r v s votes).Finite := by
    have h : ∀ u j, {X | ∃ R, r.result u j = some R ∧ X ≤ R}.Finite := fun u j => by
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine ((Set.finite_singleton ⊥).union ((Set.finite_Iio s).biUnion fun j _ => Set.finite_iUnion fun u => h u j)).subset fun X hX => ?_
    rcases hl v s X (Or.inr ⟨votes, hX⟩) with h | ⟨j, hj, u, hu⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨u, hu⟩))
  obtain ⟨X, hX⟩ := greatest (flock.insert ⊥) ⟨_, Or.inl rfl⟩ (by
    rintro X (rfl | hX) Y (rfl | hY)
    exacts [Or.inl le_rfl, Or.inl bot_le, Or.inr bot_le, ht v s votes X hX Y hY])
  obtain ⟨H, h1, h2⟩ := ends (g := byScore size rank (known v (s + 1)) Set.univ s votes) (hk.finite v _) hi X
  exact ⟨H, X, hX, h1, h2⟩

end Consensus.Layers.Walk
end
