module
public import ConsensusLeanTest.Layers.Steps.Check.Chain
public import ConsensusLeanTest.Layers.Steps.Finality.Obligations
public import ConsensusLeanTest.Layers.Steps.ValidatorSet.Obligations
public import ConsensusLeanTest.Layers.Steps.Epbs.Obligations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A check of the smaller obligations: finality, weights, ePBS

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps

open Chain

section Weight
variable {V : Type} [Finite V] (w : V → Nat)
theorem weight_eq (A : Set V) : weight w A = ∑ v ∈ A.toFinite.toFinset, w v := by
  unfold weight
  exact finsum_mem_eq_finite_toFinset_sum _ _
theorem weight_mono {A A' : Set V} (h : A ⊆ A') : weight w A ≤ weight w A' := by
  rw [weight_eq, weight_eq]
  exact Finset.sum_le_sum_of_subset (by simpa using h)
theorem weight_union (A A' : Set V) : weight w (A ∪ A') + weight w (A ∩ A') = weight w A + weight w A' :=
  finsum_mem_union_inter A.toFinite A'.toFinite
theorem weight_empty : weight w ∅ = 0 := finsum_mem_empty
end Weight

namespace Finality
theorem conflictShows : ConflictShows := by
  intro V B _ f enough h ⟨b, b', p, p', hb, hb', hne⟩
  wlog hle : p.1 ≤ p'.1 generalizing b b' p p'
  · exact this b' b p' p hb' hb (fun h => hne h.symm) (Nat.le_of_not_le hle)
  obtain ⟨h1, -, -, hl, hq⟩ := h.finalize b p.1 p.2 hb
  obtain ⟨-, hlt, hT', -, -⟩ := h.finalize b' p'.1 p'.2 hb'
  obtain ⟨T, hT, hq'⟩ := h.leave b' p.1 h1 (hle.trans_lt hlt)
  have hd : p.2 ≠ T := fun e => hne (h.tree _ _ _ (e ▸ hT) hT')
  exact ⟨b, b', p.1, p.2, T, _, _, hl, hq', hq, hq', fun v hv => ⟨b, b', p.1, p.2, T, hd, hv.1, hv.2⟩⟩
theorem twoThirdsMeet : TwoThirdsMeet := by
  intro V _ S S' h h'
  have h2 := Set.ncard_union_add_ncard_inter S S'
  have h3 := Set.ncard_le_card (S ∪ S')
  omega
theorem locksStay : LocksStay := by
  intro V B _ _ _ P r k hold life hk c hl hB hb hs h m e v s C O hsm hC u t X hX
  obtain ⟨all, -, -⟩ := hs m e v s C O hsm hC
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  obtain ⟨j, h1, h2, ⟨R', hR', hXR⟩, hi⟩ := hB m e O u t X hX
  rcases Nat.lt_or_ge m j with hmj | hjm
  · obtain ⟨i, h3, h4, hi⟩ := hi hmj
    exact hi C (all i (by omega))
  · rcases Nat.lt_trichotomy s j with hsj | rfl | hjs
    · exact all_result h c (O.before j hjm) (all j hsj) hR' hXR
    · exact results_chain h c (O.before s hjm) hR hR' hCR hXR
    · exact (all_result h c (O.before s (by omega)) (follow0 h c hl hb (n := s)
        (fun i _ => O.before i (by omega)) j s hjs le_rfl hR' hXR) hR hCR).symm
end Finality

theorem ValidatorSet.weightsMeet : ValidatorSet.WeightsMeet := by
  intro V _ w S S' A h h' hA
  have h1 := weight_union w S S'
  have h2 := weight_mono w (Set.subset_univ (S ∪ S'))
  have h3 := weight_mono w hA
  omega

namespace Epbs
variable {B : Type} [PartialOrder B] {onPayload : B → Prop}
theorem le_withPayload (has : Set B) (H : Place onPayload) : H ≤ withPayload has H := by
  unfold withPayload
  split
  · exact Or.inl ⟨rfl, fun _ => rfl⟩
  · exact le_rfl
theorem payloadBallot_ok : PayloadBallot := by
  intro V B _ _ onPayload has
  refine ⟨⟨fun s v S H X hS h => ?_, fun s v Q => ?_⟩, fun s hs p v H Q X h1 h2 => ?_⟩
  · rcases h with ⟨Q, rfl, hQ, rfl⟩ | ⟨_, rfl⟩
    · exact (le_withPayload _ H).trans (hQ ▸ (hS Q rfl).le)
    · exact le_withPayload _ H
  · ext x; simp [payloadBallot]
  · rcases h2 with ⟨Q', h, _, rfl⟩ | ⟨h, _⟩
    · rw [Set.singleton_eq_singleton_iff.1 h]
    · exact absurd (hs p v ▸ h1) (h Q rfl)
/-- Places form a tree if blocks do. -/
theorem places_tree (h : Tree B) : Tree (Place onPayload) := by
  have key : ∀ {a b c : Place onPayload}, a ≤ c → b ≤ c → a.block < b.block → a ≤ b := by
    intro a b c ha hb hab
    refine Or.inr ⟨hab, fun hp => ?_⟩
    have hbc : b.block ≤ c.block := hb.elim (fun h => h.1.le) fun h => h.1.le
    rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (h1 ▸ hab) hbc.not_gt
    · obtain ⟨d, h3, h4, h5⟩ := h2 hp
      refine ⟨d, h3, (h d b.block c.block h4 hbc).elim id fun h => ?_, h5⟩
      exact (h.eq_or_lt.elim (fun e => e.ge) fun h => absurd h (h3.2 hab))
  intro a b c ha hb
  have ha' : a.block ≤ c.block := ha.elim (fun h => h.1.le) fun h => h.1.le
  have hb' : b.block ≤ c.block := hb.elim (fun h => h.1.le) fun h => h.1.le
  rcases h _ _ _ ha' hb' with hab | hab <;> rcases hab.eq_or_lt with e | hlt
  · cases hp : a.paid
    · exact Or.inl (Or.inl ⟨e, by simp [hp]⟩)
    · cases hq : b.paid
      · exact Or.inr (Or.inl ⟨e.symm, by simp [hq]⟩)
      · exact Or.inl (Or.inl ⟨e, fun _ => hq⟩)
  · exact Or.inl (key ha hb hlt)
  · cases hp : a.paid
    · exact Or.inl (Or.inl ⟨e.symm, by simp [hp]⟩)
    · cases hq : b.paid
      · exact Or.inr (Or.inl ⟨e, by simp [hq]⟩)
      · exact Or.inl (Or.inl ⟨e.symm, fun _ => hq⟩)
  · exact Or.inr (key hb ha hlt)
end Epbs
end Consensus.Layers.Steps
end
