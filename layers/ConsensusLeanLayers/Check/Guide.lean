module
public import ConsensusLeanLayers.Chain.GuideObligations
public import ConsensusLeanLayers.Check.Chain
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lemmas

public section

/-! # A check of the obligations of walks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Chain

open Relation

section
variable {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {rank : B → Nat} {s : Nat} {S : Look V B}

theorem majority_mono (hc : Counts size) {E S : Votes V B} {C D : B} (h : C ≤ D) (hD : Majority size s E S D) : Majority size s E S C := by
  have := hc.mono s _ _ (show support E S D ⊆ support E S C from fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, h.trans hx⟩, ho⟩)
  unfold Majority at hD ⊢
  omega

theorem size_disjoint (hc : Counts size) {A A' : Set V} (h : A ∩ A' = ∅) : size s (A ∪ A') = size s A + size s A' := by
  have := hc.union s A A'
  rw [h, hc.empty] at this
  exact this

theorem twice_once (C : B) : votedTwice S.all ∩ support S.resolved S.all C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨X, Y, hX, hY, hn⟩, _, ho⟩ => hn (ho X Y hX hY)

theorem score_eq (hc : Counts size) (C : B) : score size s S C = size s (votedTwice S.all) + size s (support S.resolved S.all C) :=
  size_disjoint hc (twice_once C)

/-! ### Blocks that win

All proofs about votes use this one notion. A majority wins, and so does a block that three quarters of a committee back. -/

/-- **`C` wins**: its supporters count more than all others who voted once. -/
@[expose] def Wins (size : Nat → Set V → Nat) (s : Nat) (S : Look V B) (C : B) : Prop :=
  size s (heard S.all) < size s (votedTwice S.all) + 2 * size s (support S.resolved S.all C)

theorem _root_.Consensus.Layers.Chain.Majority.wins {C : B} (h : Majority size s S.resolved S.all C) : Wins size s S C := by
  unfold Majority at h; unfold Wins; omega

/-- **Who may have voted twice is counted only here.** Each of `A` supports `C` in this look, or voted twice in it. Then `C` wins if `A` is more than half, with those counted once more who voted twice. -/
theorem wins_of (hc : Counts size) {C : B} (A : Set V) (hA : ∀ x ∈ A, x ∉ votedTwice S.all → ∃ X, (x, X) ∈ S.resolved ∧ C ≤ X)
    (h : size s (heard S.all) + size s (A ∩ votedTwice S.all) < 2 * size s A) : Wins size s S C := by
  have h1 := hc.mono s A (A ∩ votedTwice S.all ∪ support S.resolved S.all C) fun x hx => (Classical.em (x ∈ votedTwice S.all)).imp (⟨hx, ·⟩) fun hn => ⟨hA x hx hn, once_iff.1 hn⟩
  have h2 := size_union_le hc s (A ∩ votedTwice S.all) (support S.resolved S.all C)
  have h3 := hc.mono s (A ∩ votedTwice S.all) _ Set.inter_subset_right
  unfold Wins; omega

namespace Wins

theorem mono (hc : Counts size) {C D : B} (hD : Wins size s S D) (h : C ≤ D) : Wins size s S C := by
  have := hc.mono s (support S.resolved S.all D) (support S.resolved S.all C) fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, h.trans hx⟩, ho⟩
  unfold Wins at *; omega

/-- One of the supporters, that voted once. -/
theorem supporter (hc : Counts size) {C : B} (hC : Wins size s S C) : ∃ x X, (x, X) ∈ S.resolved ∧ C ≤ X ∧ x ∉ votedTwice S.all := by
  by_contra hn
  have h : support S.resolved S.all C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨X, hX, hC⟩, ho⟩ => hn ⟨x, X, hX, hC, once_iff.2 ho⟩
  have h1 := hc.mono s (votedTwice S.all) (heard S.all) fun x ⟨X, _, hX, _⟩ => ⟨X, hX⟩
  rw [Wins, h, hc.empty] at hC
  omega

/-- It has more than half by the count of a walk. -/
theorem enough (hc : Counts size) {C : B} (hC : Wins size s S C) : size s (heard S.all) < 2 * score size s S C := by
  rw [score_eq hc]; unfold Wins at hC; omega

/-- What supports two blocks that share no supporter, and who voted twice, are not more than were heard. -/
theorem parts (hsub : S.resolved ⊆ S.all) (hc : Counts size) {C D : B} (h : support S.resolved S.all C ∩ support S.resolved S.all D = ∅) :
    size s (votedTwice S.all) + (size s (support S.resolved S.all C) + size s (support S.resolved S.all D)) ≤ size s (heard S.all) := by
  rw [← size_disjoint hc h, ← size_disjoint hc (by rw [Set.inter_union_distrib_left, twice_once, twice_once, Set.union_empty])]
  refine hc.mono s _ _ ?_
  rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩ | ⟨⟨X, hX, _⟩, _⟩)
  exacts [⟨X, hX⟩, ⟨X, hsub hX⟩, ⟨X, hsub hX⟩]

/-- **Two blocks that win in one look are on one chain.** -/
theorem one (hsub : S.resolved ⊆ S.all) (hc : Counts size) (ht : Tree B) {C D : B} (hC : Wins size s S C) (hD : Wins size s S D) : OneChain C D := by
  obtain ⟨x, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support S.resolved S.all C ∩ support S.resolved S.all D).Nonempty := by
    by_contra hn
    have := parts (s := s) hsub hc (Set.not_nonempty_iff_eq_empty.1 hn)
    unfold Wins at hC hD; omega
  exact ht _ _ X hCX (hv X Y (hsub hX) (hsub hY) ▸ hDY)

/-- It counts more than any other child of the block before it. -/
theorem most (hsub : S.resolved ⊆ S.all) (hc : Counts size) (ht : Tree B) {H D D' : B} (hD : H ⋖ D) (hD' : H ⋖ D') (hne : D' ≠ D) (hw : Wins size s S D) :
    score size s S D' < score size s S D := by
  have h := parts (S := S) (s := s) hsub hc (C := D) (D := D') <| Set.eq_empty_of_forall_notMem fun x ⟨⟨⟨X, hX, h1⟩, ho⟩, ⟨Y, hY, h2⟩, _⟩ => hne <| by
    obtain rfl := ho X Y (hsub hX) (hsub hY)
    rcases ht _ _ _ h1 h2 with h | h
    · exact ((h.lt_or_eq).resolve_left fun h => hD'.2 hD.1 h).symm
    · exact (h.lt_or_eq).resolve_left fun h => hD.2 hD'.1 h
  rw [score_eq hc, score_eq hc]
  unfold Wins at hw
  omega

theorem alike {T : Set B} {S S' : Look V B} (al : Alike T S S') {C : B} (hT : ∀ X, C ≤ X → X ∈ T) (h : Wins size s S C) : Wins size s S' C := by
  unfold Wins at *; rwa [← alike_all al, ← al.1, ← al.support hT]

end Wins

/-- The child of `H` towards `C`. -/
theorem cover {H C : B} (hf : {D | H < D ∧ D ≤ C}.Finite) (h : H < C) : ∃ D, H ⋖ D ∧ D ≤ C := by
  obtain ⟨D, hD⟩ := hf.exists_minimal ⟨C, h, le_rfl⟩
  exact ⟨D, ⟨hD.1.1, fun D' h1 h2 => absurd (hD.2 ⟨h1, h2.le.trans hD.1.2⟩ h2.le) h2.not_ge⟩, hD.1.2⟩

theorem voter (hc : Counts size) {E S : Votes V B} {C : B} (hC : Majority size s E S C) : ∃ x X, (x, X) ∈ E ∧ C ≤ X := by
  by_contra hn
  have h : support E S C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨X, hX⟩, _⟩ => hn ⟨x, X, hX⟩
  rw [Majority, h, hc.empty] at hC
  omega

/-- One of the supporters, that voted once. -/
theorem supporter (hc : Counts size) {E S : Votes V B} {C : B} (hC : Majority size s E S C) : ∃ x X, (x, X) ∈ E ∧ C ≤ X ∧ x ∉ votedTwice S := by
  by_contra hn
  have h : support E S C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨X, hX, hC⟩, ho⟩ => hn ⟨x, X, hX, hC, once_iff.2 ho⟩
  rw [Majority, h, hc.empty] at hC
  omega

/-- A walk does not notice which two votes of a validator were seen. -/
theorem Alike.score {T : Set B} {S S' : Look V B} (h : Alike T S S') {C : B} (hC : ∀ X, C ≤ X → X ∈ T) : score size s S C = score size s S' C := by
  unfold Chain.score; rw [h.1, h.support hC]

end

section
variable {B : Type} [PartialOrder B] {g g' : Guide B}

theorem step_unique {H D D' : B} (h : g.Step H D) (h' : g.Step H D') : D = D' := by
  by_contra hne
  rcases h.2 D' h'.1 (Ne.symm hne) with a | a <;> rcases h'.2 D h.1 hne with b | b <;> omega

theorem walk_le {H D : B} (h : ReflTransGen g.Step H D) : H ≤ D := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.1.1.le

/-- If each block below `C` has a step towards `C`, the walk passes `C`. -/
theorem passes {X H C : B} (step : ∀ Y, X ≤ Y → Y < C → ∃ D ≤ C, g.Step Y D) (h : ReflTransGen g.Step X H) (he : g.children H = ∅) (hX : X ≤ C) :
    ReflTransGen g.Step X C ∧ ReflTransGen g.Step C H := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases hX.eq_or_lt with rfl | hlt
    · exact ⟨.refl, .refl⟩
    · obtain ⟨D, -, hD⟩ := step H le_rfl hlt
      exact (he ▸ hD.1 : D ∈ (∅ : Set B)).elim
  | head hs hr ih =>
    rcases hX.eq_or_lt with rfl | hlt
    · exact ⟨.refl, .head hs hr⟩
    · obtain ⟨D, hDC, hD⟩ := step _ le_rfl hlt
      obtain rfl := step_unique hD hs
      have := ih (fun Y hY => step Y (hs.1.1.1.le.trans hY)) hDC
      exact ⟨.head hs this.1, this.2⟩

theorem ends_unique {X H H' : B} (h : ReflTransGen g.Step X H) (h' : ReflTransGen g'.Step X H') (he : g.children H = ∅) (he' : g'.children H' = ∅)
    (same : ∀ Y, X ≤ Y → g.children Y = g'.children Y) (hs : ∀ Y D, X ≤ Y → (g.Step Y D ↔ g'.Step Y D)) : H = H' := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases h'.cases_head with rfl | ⟨D, hD, _⟩
    · rfl
    · exact (he ▸ (same _ le_rfl ▸ hD.1 : D ∈ g.children H) : D ∈ (∅ : Set B)).elim
  | @head Y Z hs1 hr ih =>
    rcases h'.cases_head with rfl | ⟨D, hD, hr'⟩
    · exact (he' ▸ (same _ le_rfl ▸ hs1.1 : Z ∈ g'.children Y) : Z ∈ (∅ : Set B)).elim
    · obtain rfl := step_unique hs1 ((hs _ _ le_rfl).2 hD)
      exact ih hr' (fun W hW => same W (hs1.1.1.1.le.trans hW)) fun W D hW => hs W D (hs1.1.1.1.le.trans hW)

/-- The guide sets any two children of a block apart. -/
@[expose] def Guide.Tells (g : Guide B) : Prop := ∀ H, ∀ D ∈ g.children H, ∀ D' ∈ g.children H, g.score D = g.score D' → g.rank D = g.rank D' → D = D'
theorem Guide.tells (hr : g.rank.Injective) : g.Tells := fun _ _ _ _ _ _ h => hr h

theorem best (hf : g.cross.Finite) (hr : g.Tells) {H : B} (h : (g.children H).Nonempty) : ∃ D, g.Step H D := by
  have hc : (g.children H).Finite := hf.subset fun _ h => h.2.1
  obtain ⟨D, hD, hmax⟩ := Set.exists_max_image _ g.score hc h
  obtain ⟨D', ⟨hD', hs⟩, hmin⟩ := Set.exists_min_image {D' ∈ g.children H | g.score D' = g.score D} g.rank (hc.subset fun _ h => h.1) ⟨D, hD, rfl⟩
  refine ⟨D', hD', fun E hE hne => ?_⟩
  rcases (hmax E hE).lt_or_eq with h1 | h1
  · exact Or.inl (h1.trans_eq hs.symm)
  · exact Or.inr ⟨h1.trans hs.symm, lt_of_le_of_ne (hmin E ⟨hE, h1⟩) fun e => hne (hr H E hE D' hD' (h1.trans hs.symm) e.symm)⟩

theorem ends (hf : g.cross.Finite) (hr : g.Tells) (X : B) : ∃ H, ReflTransGen g.Step X H ∧ g.children H = ∅ := by
  have key : ∀ n X, {D | D ∈ g.cross ∧ X < D}.ncard ≤ n → ∃ H, ReflTransGen g.Step X H ∧ g.children H = ∅ := by
    intro n
    induction n with
    | zero =>
      intro X hn
      refine ⟨X, .refl, Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_⟩
      have h0 := (Set.ncard_eq_zero (hf.subset fun _ h => h.1)).1 (Nat.le_zero.1 hn)
      exact (h0 ▸ (⟨hD.2.1, hD.1.1⟩ : D ∈ {D | D ∈ g.cross ∧ X < D}) : D ∈ (∅ : Set B)).elim
    | succ n ih =>
      intro X hn
      rcases (g.children X).eq_empty_or_nonempty with h | h
      · exact ⟨X, .refl, h⟩
      · obtain ⟨D, hD⟩ := best hf hr h
        have hlt : {D' | D' ∈ g.cross ∧ D < D'}.ncard < {D' | D' ∈ g.cross ∧ X < D'}.ncard :=
          Set.ncard_lt_ncard ⟨fun D' h => ⟨h.1, hD.1.1.1.trans h.2⟩, fun h => lt_irrefl D (h ⟨hD.1.2.1, hD.1.1.1⟩).2⟩ (hf.subset fun _ h => h.1)
        obtain ⟨H, h1, h2⟩ := ih D (by omega)
        exact ⟨H, .head hD h1, h2⟩
  exact key _ X le_rfl
end

/-- **The walk passes each block that wins**, and goes on from there. -/
theorem wins_passes {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {rank : B → Nat} {cross stop : Set B} {s : Nat} {S : Look V B} {X C H : B} (hsub : S.resolved ⊆ S.all) (hc : Counts size) (ht : Tree B) (hf : cross.Finite) (hX : X ≤ C)
    (hC : Wins size s S C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) : let w := byScore size rank cross stop s S
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H := by
  intro w h he
  refine passes (fun Y hY hlt => ?_) h he hX
  obtain ⟨D, hcov, hDC⟩ := cover (hf.subset fun D (h : Y < D ∧ D ≤ C) => hk D (hY.trans_lt h.1) h.2) hlt
  have hD := hC.mono hc hDC
  exact ⟨D, hDC, ⟨hcov, hk D (hY.trans_lt hcov.1) hDC, fun _ => hD.enough hc⟩, fun D' hD' hne => Or.inl (hD.most hsub hc ht hcov hD'.1 hne)⟩

theorem walkPasses : WalkPasses := fun _ _ _ _ _ _ _ _ _ _ _ _ hsub hc ht hf hX hC => wins_passes hsub hc ht hf hX hC.wins

/-- **A walk takes the steps of another** from `C` on, also where neither may stop yet: votes count the same from there on, both may stop at the same blocks of the first walk, and what else the second may cross the first may cross too. No block needs enough votes. -/
theorem climb {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {rank : B → Nat} {cross cross' stop stop' : Set B} {s : Nat} {S S' : Look V B} {C H : B} :
    let w := byScore size rank cross stop s S
    let w' := byScore size rank cross' stop' s S'
    Alike {D | C ≤ D} S S' → (∀ D, C ≤ D → D ≤ H → (D ∈ stop ↔ D ∈ stop')) → (∀ D, C < D → D ∈ cross → D ≤ H → D ∈ cross') →
      (∀ Y D, C ≤ Y → Y ≤ H → Y ⋖ D → D ∈ cross' → (Y ∈ stop → w.counts D) → D ∈ cross) →
        ReflTransGen w.Step C H → w.children H = ∅ → ReflTransGen w'.Step C H ∧ w'.children H = ∅ := by
  intro w w' al hs on off h1 he
  have sc : ∀ {D}, C ≤ D → w.score D = w'.score D := fun hD => al.score fun _ h => hD.trans h
  have ct : ∀ {D}, C ≤ D → (w.counts D ↔ w'.counts D) := fun {D} hD => by
    change size s (heard S.all) < 2 * w.score D ↔ size s (heard S'.all) < 2 * w'.score D
    rw [sc hD, alike_all al]
  have sub : ∀ {Y}, C ≤ Y → Y ≤ H → w'.children Y ⊆ w.children Y := fun {Y} hCY hYH D ⟨a, b, c⟩ =>
    have hc := fun h => (ct (hCY.trans a.1.le)).2 (c ((hs _ hCY hYH).1 h))
    ⟨a, off Y D hCY hYH a b hc, hc⟩
  have key : ∀ {Y}, C ≤ Y → ReflTransGen w.Step Y H → ReflTransGen w'.Step Y H ∧ w'.children H = ∅ := by
    intro Y hCY h1
    induction h1 using ReflTransGen.head_induction_on with
    | refl => exact ⟨.refl, Set.subset_eq_empty (sub hCY le_rfl) he⟩
    | @head Y Z hs1 hr ih =>
      have lt : C < Z := hCY.trans_lt hs1.1.1.1
      have hZH := walk_le hr
      have hYH := hs1.1.1.1.le.trans hZH
      refine ⟨.head ⟨⟨hs1.1.1, on Z lt hs1.1.2.1 hZH, fun h => (ct lt.le).1 (hs1.1.2.2 ((hs Y hCY hYH).2 h))⟩, fun D hD hne => ?_⟩ (ih lt.le).1, (ih lt.le).2⟩
      have := hs1.2 D (sub hCY hYH hD) hne
      rwa [sc (hCY.trans hD.1.1.le), sc lt.le] at this
  exact key le_rfl h1

/-- A block between two others of a walk is on it. -/
theorem on_walk {B : Type} [PartialOrder B] {g : Guide B} (ht : Tree B) {Z X H : B} (h : ReflTransGen g.Step Z H) (h1 : Z ≤ X) (h2 : X ≤ H) : ReflTransGen g.Step X H := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rw [le_antisymm h2 h1]
  | @head Y Z' hs hr ih =>
    rcases h1.eq_or_lt with rfl | h1
    · exact .head hs hr
    · refine ih ((ht _ _ H (walk_le hr) h2).elim id fun h3 => ?_)
      exact (h3.lt_or_eq.elim (fun h4 => absurd h4 (hs.1.1.2 h1)) fun h4 => h4.ge)

/-- A walk takes the steps of another, from `C` on, if from there on the votes count the same. -/
theorem walkAlong {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {rank : B → Nat} {cross cross' stop stop' : Set B} {s : Nat} {S S' : Look V B} {C H : B} :
    let w := byScore size rank cross stop s S
    let w' := byScore size rank cross' stop' s S'
    Alike {D | C ≤ D} S S' → C ∈ stop → C ∈ stop' →
      (∀ D, C < D → w.counts D → (D ∈ cross' → D ∈ cross) ∧ (D ∈ cross → D ≤ H → D ∈ cross') ∧ (D ∈ cross → D ∈ stop) ∧ (D ∈ cross' → D ∈ stop')) →
        ReflTransGen w.Step C H → w.children H = ∅ → ReflTransGen w'.Step C H ∧ w'.children H = ∅ := by
  intro w w' al hs hs' same h1 he
  have sc : ∀ {D}, C ≤ D → w.score D = w'.score D := fun hD => al.score fun _ h => hD.trans h
  have ct : ∀ {D}, C ≤ D → (w.counts D ↔ w'.counts D) := fun {D} hD => by
    change size s (heard S.all) < 2 * w.score D ↔ size s (heard S'.all) < 2 * w'.score D
    rw [sc hD, alike_all al]
  have key : ∀ {Y}, C ≤ Y → Y ∈ stop → Y ∈ stop' → ReflTransGen w.Step Y H → ReflTransGen w'.Step Y H ∧ w'.children H = ∅ := by
    intro Y hCY hs hs' h1
    have sub : ∀ {Y}, C ≤ Y → Y ∈ stop' → w'.children Y ⊆ w.children Y := by
      intro Y hCY hs' D ⟨a, b, c⟩
      have hc := (ct (hCY.trans a.1.le)).2 (c hs')
      exact ⟨a, (same D (hCY.trans_lt a.1) hc).1 b, fun _ => hc⟩
    induction h1 using ReflTransGen.head_induction_on with
    | refl => exact ⟨.refl, Set.subset_eq_empty (sub hCY hs') he⟩
    | @head Y Z hs1 hr ih =>
      have lt : C < Z := hCY.trans_lt hs1.1.1.1
      have hc := hs1.1.2.2 hs
      obtain ⟨a, b, c, d⟩ := same Z lt hc
      have hZ := b hs1.1.2.1 (walk_le hr)
      have hs2 : w'.Step Y Z := by
        refine ⟨⟨hs1.1.1, hZ, fun _ => (ct lt.le).1 hc⟩, fun D hD hne => ?_⟩
        have := hs1.2 D (sub hCY hs' hD) hne
        rwa [sc (hCY.trans hD.1.1.le), sc lt.le] at this
      obtain ⟨h2, h3⟩ := ih lt.le (c hs1.1.2.1) (d hZ)
      exact ⟨.head hs2 h2, h3⟩
  exact key le_rfl hs hs' h1

theorem walksMeet : WalksMeet := by
  intro V B _ size rank cross cross' stop stop' s S S' X X' C H H' w w' hsub hsub' al hc ht hf hf' hX hX' hC hk hk' hs hs' same h he h' he'
  have hC' := (al.majority fun _ h => h).1 hC
  obtain ⟨h1, h2⟩ := walkAlong al hs hs' same (walkPasses V B size rank cross stop s S X C H hsub hc ht hf hX hC hk h he).2 he
  exact ends_unique h1 (walkPasses V B size rank cross' stop' s S' X' C H' hsub' hc ht hf' hX' hC' hk' h' he').2 h2 he' (fun _ _ => rfl) fun _ _ _ => Iff.rfl

theorem walkEnds_of {B : Type} [PartialOrder B] {w : Guide B} {X : B} (hf : w.cross.Finite) (hr : w.Tells) (hX : X ∈ w.cross)
    (hway : ∀ D ∈ w.cross, ∃ W ∈ w.stop, D ≤ W ∧ ∀ E, D ≤ E → E ≤ W → E ∈ w.cross) : ∃ H, ReflTransGen w.Step X H ∧ w.children H = ∅ ∧ H ∈ w.stop ∧ H ∈ w.cross := by
  obtain ⟨H, h1, h2⟩ := ends hf hr X
  have hH : H ∈ w.cross := by
    rcases h1.cases_tail with rfl | ⟨Y, -, h⟩
    · exact hX
    · exact h.1.2.1
  refine ⟨H, h1, h2, ?_, hH⟩
  by_contra hs
  obtain ⟨W, hW, hle, hb⟩ := hway H hH
  obtain ⟨D, hcov, hDW⟩ := cover (hf.subset fun D (h : H < D ∧ D ≤ W) => hb D h.1.le h.2) (hle.lt_of_ne fun e => hs (e ▸ hW))
  exact (h2 ▸ (⟨hcov, hb D hcov.1.le hDW, fun h => absurd h hs⟩ : D ∈ w.children H) : D ∈ (∅ : Set B)).elim

theorem walkEnds : WalkEnds := fun _ _ _ _ hf hr => walkEnds_of hf (Guide.tells hr)

theorem greatest {B : Type} [PartialOrder B] {S : Set B} (hf : S.Finite) (hn : S.Nonempty) (ho : ∀ X ∈ S, ∀ Y ∈ S, OneChain X Y) : ∃ X, IsGreatest S X := by
  obtain ⟨X, hX⟩ := hf.exists_maximal hn
  exact ⟨X, hX.1, fun Y hY => (ho Y hY X hX.1).elim id fun h => hX.2 hY h⟩

theorem simpleIsWalk : SimpleIsWalk := by
  intro V B _ _ _ size rank locks s S H hsub hc ht fin hl ho
  obtain ⟨X, hX⟩ : ∃ X, IsGreatest (insert ⊥ locks) X := by
    refine greatest (hl.insert _) ⟨⊥, Or.inl rfl⟩ ?_
    rintro X (rfl | hX) Y (rfl | hY)
    exacts [Or.inl le_rfl, Or.inl bot_le, Or.inr bot_le, ho X hX Y hY]
  let g := bySupport size rank s S
  have step : ∀ {C}, Majority size s S.resolved S.all C → ∀ Y, Y < C → ∃ D ≤ C, g.Step Y D := by
    intro C hC Y hY
    obtain ⟨D, hcov, hDC⟩ := cover ((fin C).subset fun D (h : Y < D ∧ D ≤ C) => h.2) hY
    have hm := majority_mono hc hDC hC
    refine ⟨D, hDC, ⟨hcov, trivial, fun _ => hm⟩, fun D' hD' hne => absurd ?_ hne⟩
    rcases (hD'.2.2 trivial).wins.one hsub hc ht hm.wins with h | h
    · exact h.eq_of_not_lt fun h => hcov.2 hD'.1.1 h
    · exact (h.eq_of_not_lt fun h => hD'.1.2 hcov.1 h).symm
  have up : ∀ {Y}, ReflTransGen g.Step X Y → Y = X ∨ Majority size s S.resolved S.all Y := fun h => h.cases_tail.imp (fun h => h) fun ⟨_, _, h⟩ => h.1.2.2 trivial
  constructor
  · intro hH
    have hXH : X ≤ H := hX.1.elim (fun h => h ▸ bot_le) (hH.aboveLocks X)
    have he : g.children H = ∅ := Set.eq_empty_iff_forall_notMem.2 fun D ⟨h1, _, h2⟩ => h1.1.not_ge
      (hH.aboveMajorities D (h2 trivial) fun Y hY => Or.inr ((hH.aboveLocks Y hY).trans h1.1.le))
    refine ⟨X, hX, ?_, he⟩
    rcases hXH.eq_or_lt with rfl | hlt
    · exact .refl
    have hm : Majority size s S.resolved S.all H := by
      rcases hH.isOne with rfl | h | h
      · exact absurd hlt not_lt_bot
      · exact absurd hlt (hX.2 (Or.inr h)).not_gt
      · exact h
    -- walk up to `H`
    have key : ∀ n Y, {D | Y < D ∧ D ≤ H}.ncard ≤ n → Y ≤ H → ReflTransGen g.Step Y H := by
      intro n
      induction n with
      | zero =>
        intro Y hn hY
        rcases hY.eq_or_lt with rfl | hlt
        · exact .refl
        · have h0 := (Set.ncard_eq_zero ((fin H).subset fun D (h : Y < D ∧ D ≤ H) => h.2)).1 (Nat.le_zero.1 hn)
          exact (h0 ▸ (⟨hlt, le_rfl⟩ : H ∈ {D | Y < D ∧ D ≤ H}) : H ∈ (∅ : Set B)).elim
      | succ n ih =>
        intro Y hn hY
        rcases hY.eq_or_lt with rfl | hlt
        · exact .refl
        · obtain ⟨D, hD, hs⟩ := step hm Y hlt
          have hlt : {E | D < E ∧ E ≤ H}.ncard < {E | Y < E ∧ E ≤ H}.ncard :=
            Set.ncard_lt_ncard ⟨fun E h => ⟨hs.1.1.1.trans h.1, h.2⟩, fun h => lt_irrefl D (h ⟨hs.1.1.1, hD⟩).1⟩ ((fin H).subset fun _ h => h.2)
          exact .head hs (ih D (by omega) hD)
    exact key _ X le_rfl hXH
  · rintro ⟨X', hX', hw, he⟩
    obtain rfl := hX'.unique hX
    refine ⟨fun Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw), fun C hC hCL => ?_, ?_⟩
    · have : OneChain C X' := hX.1.elim (fun h => h ▸ Or.inr bot_le) (hCL X')
      exact this.elim (·.trans (walk_le hw)) fun h => walk_le (passes (fun Y _ => step hC Y) hw he h).2
    · rcases up hw with h | h
      · exact h ▸ hX.1.imp id Or.inl
      · exact Or.inr (Or.inr h)

/-! ### Two examples -/

inductive Fork | g | a | b
  deriving DecidableEq

namespace Fork

instance : PartialOrder Fork where
  le x y := x = g ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z := by rintro (rfl | rfl) h; exacts [Or.inl rfl, h]
  le_antisymm x y := by rintro (rfl | rfl) (h | h) <;> simp_all
instance : OrderBot Fork where
  bot := g
  bot_le _ := Or.inl rfl
instance : Fintype Fork := ⟨{g, a, b}, fun x => by cases x <;> decide⟩
instance : DecidableRel (α := Fork) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x = g ∨ x = y))
instance : DecidableRel (α := Fork) (· < ·) := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))
instance : DecidableRel (α := Fork) (· ⋖ ·) := fun x y => inferInstanceAs (Decidable (x < y ∧ ∀ ⦃c⦄, x < c → ¬ c < y))

/-- One vote for each side, and one validator that votes for both. -/
def votes : Votes (Fin 3) Fork := {(0, a), (1, b), (2, a), (2, b)}
def three : Look (Fin 3) Fork := ⟨votes, votes, 0⟩

theorem half (C : Fork) (hC : C ≠ g) : (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 three C := by
  have h3 : (heard votes).ncard ≤ 3 := (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ]; simp)
  have key : ∀ x : Fin 3, x ≠ 2 → (∀ X, (x, X) ∈ votes ↔ X = C) → (heard votes).ncard < 2 * score (fun _ A => A.ncard) 0 three C := by
    intro x hx hC
    have hsub : ({2, x} : Set (Fin 3)) ⊆ votedTwice votes ∪ support votes votes C := by
      rintro y (rfl | rfl)
      · exact Or.inl ⟨a, b, by simp [votes], by simp [votes], by decide⟩
      · exact Or.inr ⟨⟨C, (hC C).2 rfl, le_rfl⟩, fun X Y h1 h2 => ((hC X).1 h1).trans ((hC Y).1 h2).symm⟩
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hx.symm] at h
    unfold score
    change _ < 2 * (votedTwice votes ∪ support votes votes C).ncard
    omega
  cases C
  · exact absurd rfl hC
  · exact key 0 (by decide) fun X => by simp [votes]
  · exact key 1 (by decide) fun X => by simp [votes]

theorem ends_at (C : Fork) (hC : C ≠ g) : (byScore (fun _ A => A.ncard) (fun _ => 0) {g, C} Set.univ 0 three).IsEnd {⊥} C := by
  refine ⟨g, isGreatest_singleton, .single ⟨⟨by revert hC; revert C; decide, Or.inr rfl, fun _ => half C hC⟩, fun D' hD' hne => ?_⟩, ?_⟩
  · rcases hD'.2.1 with rfl | h
    · exact absurd hD'.1.1 (lt_irrefl _)
    · exact absurd h hne
  · refine Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_
    have top : ∀ C D : Fork, C ≠ g → ¬ C < D := by decide
    exact top C D hC hD.1.1

end Fork

theorem twoCandidates : TwoCandidates :=
  ⟨Fin 3, Fork, inferInstance, inferInstance, inferInstance, Fork.three, .a, .b, rfl, by unfold OneChain; decide,
    Fork.half .a (by decide), Fork.half .b (by decide)⟩

theorem limitsSplit : LimitsSplit :=
  ⟨Fin 3, Fork, inferInstance, inferInstance, inferInstance, Fork.three, fun _ => 0, _, _, .a, .b, rfl, by decide,
    Fork.ends_at .a (by decide), Fork.ends_at .b (by decide)⟩

end Consensus.Layers.Chain
end
