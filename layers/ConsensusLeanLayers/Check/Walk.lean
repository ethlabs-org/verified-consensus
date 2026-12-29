module
public import ConsensusLeanLayers.Check.Guide
public import ConsensusLeanLayers.Walk.Obligations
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

/-- With the block of a vote that it uses, a node has all blocks below. -/
theorem sees {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} (h : r.Follows P) (hk : Knows r.has) {v s} {S : Look V B}
    (hS : S = r.look v s 4 (4 * s + 4) ∨ S = r.view P.ballot v s) {x X} (hX : (x, X) ∈ S.resolved) {D} (hD : D ≤ X) : D ∈ r.has v S.time := by
  refine hk.below _ _ X ?_ D hD
  rcases hS with rfl | rfl
  · exact hX.2.1
  · rcases hX with hX | ⟨_, ⟨_, _, hX, _⟩, he⟩
    · exact h.stores v _ _ (by change 4 * s + 3 ≤ 4 * s + 5; omega) hX.2.1
    · rw [he] at hX; exact hX

/-- A block for which enough votes count, above one with a majority of single votes, has a vote. -/
theorem counted_vote {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {s : Nat} {S : Look V B} (hsub : S.resolved ⊆ S.all) (hc : Counts size) {C D : B}
    (hC : Majority size s S.resolved S.all C) (hD : size s (heard S.all) < 2 * score size s S D) : ∃ x X, (x, X) ∈ S.resolved ∧ D ≤ X ∧ x ∉ votedTwice S.all := by
  obtain ⟨x, ⟨X, hX, h⟩, ho⟩ : (support S.resolved S.all D).Nonempty := by
    by_contra hn
    have a5 := score_eq (s := s) (S := S) hc D
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a5
    have a6 := score_eq (s := s) (S := S) hc C
    have a7 := hc.mono s (votedTwice S.all ∪ support S.resolved S.all C) (heard S.all) (by
      rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩)
      exacts [⟨X, hX⟩, ⟨X, hsub hX⟩])
    unfold Majority at hC
    change score size s S C ≤ _ at a7
    omega
  exact ⟨x, X, hX, h, once_iff.2 ho⟩

/-- In a good slot a block for which enough votes count at a proposer has a vote, whatever else has one: those who voted twice alone are too few. -/
theorem good_vote {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run V B} (hc : Counts P.size) (h : r.Follows P) {s : Nat} (hs : r.OnTime P.toCount s) {p : V} (hp : p ∈ r.up s 4) {D : B}
    (hD : P.size s (heard (r.look p s 4 (4 * s + 4)).all) < 2 * score P.size s (r.look p s 4 (4 * s + 4)) D) :
    ∃ x X, (x, X) ∈ (r.look p s 4 (4 * s + 4)).resolved ∧ D ≤ X ∧ x ∉ votedTwice (r.look p s 4 (4 * s + 4)).all := by
  set S := r.look p s 4 (4 * s + 4)
  by_contra hn
  have e : support S.resolved S.all D = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨Y, hY, h3⟩, h4⟩ => hn ⟨x, Y, hY, h3, once_iff.2 h4⟩
  rw [score_eq hc, e, hc.empty] at hD
  have h4 : votedTwice S.all ⊆ r.others s \ r.voters s := fun x ⟨X, Y, hX, hY, hne⟩ =>
    have g := h.genuine p s 4 x X hX
    have hv : x ∉ r.voters s := fun hv => hne ((g.2 hv).trans ((h.genuine p s 4 x Y hY).2 hv).symm)
    ⟨g.1.resolve_left hv, hv⟩
  have h5 := hc.union s (votedTwice S.all) (r.voters s)
  rw [show votedTwice S.all ∩ r.voters s = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x hx => (h4 hx.1).2 hx.2, hc.empty] at h5
  have h6 := hc.mono s (votedTwice S.all ∪ r.voters s) (heard S.all) (Set.union_subset (fun x ⟨X, _, hX, _⟩ => ⟨X, hX⟩) fun x hx =>
    ⟨_, h.keeps s 4 (by omega) p hp 2 (by omega) (hs.arrive x hx p (h.before s 2 4 (by omega) hp))⟩)
  have h7 := hc.mono s _ _ (h4.trans Set.sdiff_subset)
  have h8 := hs.majority
  omega

theorem walkReads : WalkReads := by
  intro V B _ _ size rank Λ b r P hc hk h
  refine ⟨⟨fun _ _ => True, fun _ _ _ => True, fun _ _ => Or.inl rfl, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun v s R C hR hC => ?_, fun s v hv C hC _ _ => (h.results s v hv C).1 hC,
    fun _ _ _ _ => bot_le, fun _ _ => Or.inr ⟨rfl, rfl⟩, fun v s L S H ⟨X, hX, hw, _⟩ => ⟨bot_le, fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw)⟩, fun s v C S hS L H ⟨X, hX, hw, he⟩ hC hCL _ => ?_⟩,
    ⟨fun _ _ => rfl, fun _ _ => trivial, fun _ _ _ => trivial⟩, ?_⟩
  · exact (h.results s v (awake_of h hR) C).2 ⟨R, hR, hC⟩
  · have : OneChain C X := hX.1.elim (fun h => h ▸ Or.inr bot_le) (hCL X)
    replace hS := hS.imp And.right fun h => h.2.1
    have hsub : S.resolved ⊆ S.all := by rcases hS with rfl | rfl; exacts [look_sub, view_sub]
    obtain ⟨x, Y, hY, hCY⟩ := voter hc hC
    exact this.elim (·.trans (walk_le hw)) fun hle => walk_le
      (walkPasses V B size rank _ _ s _ X C H hsub hc h.tree (hk.finite v _) hle hC (fun D _ hD => sees h hk hS hY (hD.trans hCY)) hw he).2
  · intro s v hv w hw S _ _ al _ Has h0 _ _ L L' hL hL' H ⟨X, hX, h1, h2⟩ _ _ _
    refine ⟨trivial, fun H' ⟨X', hX', h1', h2'⟩ => ?_⟩
    have mX : Has X := hX.1.elim (fun h => h ▸ h0) (hL X)
    have mX' : Has X' := hX'.1.elim (fun h => h ▸ h0) (hL' X')
    obtain ⟨C, hC, h3, h4⟩ : ∃ C, Has C ∧ X ≤ C ∧ X' ≤ C := (mX.wins.one look_sub hc h.tree mX'.wins).elim (fun h => ⟨X', mX', h, le_rfl⟩) fun h => ⟨X, mX, le_rfl, h⟩
    -- both have a block that a resolved vote of one is for
    have both : ∀ {x Y D}, (x, Y) ∈ S.resolved → x ∉ votedTwice S.all → D ≤ Y → D ∈ r.has v S.time ∧ D ∈ r.has w (r.view P.ballot w s).time := fun {x Y D} hY hx hD =>
      ⟨sees h hk (Or.inl rfl) hY hD, sees h hk (Or.inr rfl) (((al.2 x hx Y).2 ⟨bot_le, bot_le⟩).1 hY) hD⟩
    obtain ⟨x, Y, hY, hCY, hx⟩ := hC.wins.supporter hc
    refine walksMeet V B size rank _ _ Set.univ Set.univ s S _ X X' C H H' look_sub view_sub ⟨al.1, fun x hx X => ⟨(al.2 x hx X).1, fun _ => (al.2 x hx X).2 ⟨bot_le, bot_le⟩⟩⟩
      hc h.tree (hk.finite v _) (hk.finite w _) h3 h4 hC (fun D _ hD => (both hY hx (hD.trans hCY)).1)
      (fun D _ hD => (both hY hx (hD.trans hCY)).2) trivial trivial (fun D _ hD => ?_) h1 h2 h1' h2'
    obtain ⟨x, Y, hY, hDY, hx⟩ := counted_vote look_sub hc hC hD
    exact ⟨fun _ => (both hY hx hDY).1, fun _ _ => (both hY hx hDY).2, fun _ => trivial, fun _ => trivial⟩

theorem walkHeads : WalkHeads := by
  classical
  intro V B _ _ _ size rank Λ b r P hi hk ht hl fin v s S _
  have flock : (P.binds r v s S).Finite := by
    have h : ∀ u j, {X | ∃ R, r.result u j = some R ∧ X ≤ R}.Finite := fun u j => by
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine ((Set.finite_singleton ⊥).union ((Set.finite_Iio s).biUnion fun j _ => Set.finite_iUnion fun u => h u j)).subset fun X hX => ?_
    rcases hl v s X (Or.inr (Or.inl ⟨S, hX⟩)) with h | ⟨j, hj, u, hu⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨u, hu⟩))
  obtain ⟨X, hX⟩ := greatest (flock.insert ⊥) ⟨_, Or.inl rfl⟩ (by
    rintro X (rfl | hX) Y (rfl | hY)
    exacts [Or.inl le_rfl, Or.inl bot_le, Or.inr bot_le, ht v s S X hX Y hY])
  obtain ⟨H, h1, h2⟩ := ends (g := byScore size rank (r.has v S.time) Set.univ s S) (hk.finite v _) (Guide.tells hi) X
  exact ⟨H, X, hX, h1, h2⟩

end Consensus.Layers.Walk
end
