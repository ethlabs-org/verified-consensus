module
public import ConsensusLeanTest.Layers.Walk.Obligations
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

namespace Consensus.Layers.Walk

open Chain Relation

section
variable {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} {rank : B → Nat} {s : Nat} {votes : Votes V B}

theorem majority_mono (hc : Counts size) {E S : Votes V B} {C D : B} (h : C ≤ D) (hD : Majority size s E S D) : Majority size s E S C := by
  have := hc.mono s _ _ (show support E S D ⊆ support E S C from fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, h.trans hx⟩, ho⟩)
  unfold Majority at hD ⊢
  omega

theorem size_disjoint (hc : Counts size) {A A' : Set V} (h : A ∩ A' = ∅) : size s (A ∪ A') = size s A + size s A' := by
  have := hc.union s A A'
  rw [h, hc.empty] at this
  exact this

theorem twice_once (C : B) : votedTwice votes ∩ support votes votes C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨X, Y, hX, hY, hn⟩, _, ho⟩ => hn (ho X Y hX hY)

theorem score_eq (hc : Counts size) (C : B) : score size s votes C = size s (votedTwice votes) + size s (support votes votes C) :=
  size_disjoint hc (twice_once C)

/-- Two votes of single voters for blocks above two siblings are of different validators. -/
theorem apart (ht : Tree B) {H D D' : B} (hD : H ⋖ D) (hD' : H ⋖ D') (hne : D' ≠ D) : support votes votes D ∩ support votes votes D' = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨⟨⟨X, hX, h1⟩, ho⟩, ⟨Y, hY, h2⟩, _⟩ => hne ?_
  obtain rfl := ho X Y hX hY
  rcases ht _ _ _ h1 h2 with h | h
  · exact ((h.lt_or_eq).resolve_left fun h => hD'.2 hD.1 h).symm
  · exact (h.lt_or_eq).resolve_left fun h => hD.2 hD'.1 h

/-- A child with a majority of those that voted once counts more than any other child. -/
theorem most (hc : Counts size) (ht : Tree B) {H D D' : B} (hD : H ⋖ D) (hD' : H ⋖ D') (hne : D' ≠ D) (hm : Majority size s votes votes D) :
    score size s votes D' < score size s votes D := by
  have h1 := score_eq (s := s) (votes := votes) hc D
  have h2 := score_eq (s := s) (votes := votes) hc D'
  have h3 : votedTwice votes ∩ (support votes votes D ∪ support votes votes D') = ∅ := by
    rw [Set.inter_union_distrib_left, twice_once, twice_once, Set.union_empty]
  have h4 := size_disjoint (s := s) hc h3
  rw [size_disjoint hc (apart ht hD hD' hne)] at h4
  have h5 := hc.mono s (votedTwice votes ∪ (support votes votes D ∪ support votes votes D')) (heard votes) (by
    rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩ | ⟨⟨X, hX, _⟩, _⟩) <;> exact ⟨X, hX⟩)
  unfold Majority at hm
  omega

/-- The child of `H` towards `C`. -/
theorem cover {H C : B} (hf : {D | H < D ∧ D ≤ C}.Finite) (h : H < C) : ∃ D, H ⋖ D ∧ D ≤ C := by
  obtain ⟨D, hD⟩ := hf.exists_minimal ⟨C, h, le_rfl⟩
  exact ⟨D, ⟨hD.1.1, fun D' h1 h2 => absurd (hD.2 ⟨h1, h2.le.trans hD.1.2⟩ h2.le) h2.not_ge⟩, hD.1.2⟩

theorem voter (hc : Counts size) {E S : Votes V B} {C : B} (hC : Majority size s E S C) : ∃ x X, (x, X) ∈ E ∧ C ≤ X := by
  by_contra hn
  have h : support E S C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨X, hX⟩, _⟩ => hn ⟨x, X, hX⟩
  rw [Majority, h, hc.empty] at hC
  omega

theorem share (hc : Counts size) (ht : Tree B) {C E : B} (hC : Majority size s votes votes C) (hE : Majority size s votes votes E) : OneChain C E := by
  have sub : ∀ C, support votes votes C ⊆ heard votes := fun C _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hX⟩
  obtain ⟨x, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support votes votes C ∩ support votes votes E).Nonempty := by
    by_contra hn
    have h1 := hc.union s (support votes votes C) (support votes votes E)
    have h2 := hc.mono s _ _ (Set.union_subset (sub C) (sub E))
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
    unfold Majority at hC hE; omega
  exact ht _ _ X hCX (hv X Y hX hY ▸ hDY)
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

theorem best (hf : g.cross.Finite) (hr : g.rank.Injective) {H : B} (h : (g.children H).Nonempty) : ∃ D, g.Step H D := by
  have hc : (g.children H).Finite := hf.subset fun _ h => h.2.1
  obtain ⟨D, hD, hmax⟩ := Set.exists_max_image _ g.score hc h
  obtain ⟨D', ⟨hD', hs⟩, hmin⟩ := Set.exists_min_image {D' ∈ g.children H | g.score D' = g.score D} g.rank (hc.subset fun _ h => h.1) ⟨D, hD, rfl⟩
  refine ⟨D', hD', fun E hE hne => ?_⟩
  rcases (hmax E hE).lt_or_eq with h1 | h1
  · exact Or.inl (h1.trans_eq hs.symm)
  · exact Or.inr ⟨h1.trans hs.symm, lt_of_le_of_ne (hmin E ⟨hE, h1⟩) fun e => hne (hr e).symm⟩

theorem ends (hf : g.cross.Finite) (hr : g.rank.Injective) (X : B) : ∃ H, ReflTransGen g.Step X H ∧ g.children H = ∅ := by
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

theorem walkPasses : WalkPasses := by
  intro V B _ size rank cross stop s votes X C H w hc ht hf hX hC hk h he
  refine passes (fun Y hY hlt => ?_) h he hX
  obtain ⟨D, hcov, hDC⟩ := cover (hf.subset fun D (h : Y < D ∧ D ≤ C) => hk D (hY.trans_lt h.1) h.2) hlt
  have hm := majority_mono hc hDC hC
  refine ⟨D, hDC, ⟨hcov, hk D (hY.trans_lt hcov.1) hDC, fun _ => ?_⟩, fun D' hD' hne => Or.inl (most hc ht hcov hD'.1 hne hm)⟩
  have := score_eq (s := s) (votes := votes) hc D
  change _ < 2 * score size s votes D
  unfold Majority at hm
  omega

theorem walksMeet : WalksMeet := by
  intro V B _ size rank cross cross' stop stop' s votes X X' C H H' w w' hc ht hf hf' hX hX' hC hk hk' hs hs' same h he h' he'
  have h1 := (walkPasses V B size rank cross stop s votes X C H hc ht hf hX hC hk h he).2
  have h2 := (walkPasses V B size rank cross' stop' s votes X' C H' hc ht hf' hX' hC hk' h' he').2
  -- blocks of the first walk from `C` on may be stopped at by both
  have on : ∀ {Y}, ReflTransGen w.Step C Y → Y ∈ stop ∧ Y ∈ stop' := by
    intro Y hY
    induction hY with
    | refl => exact ⟨hs, hs'⟩
    | @tail Y Z hY hZ ih =>
      obtain ⟨a, b, c⟩ := same Z ((walk_le hY).trans_lt hZ.1.1.1) (hZ.1.2.2 ih.1)
      exact ⟨b hZ.1.2.1, c (a.1 hZ.1.2.1)⟩
  have ch : ∀ {Y}, ReflTransGen w.Step C Y → w.children Y = w'.children Y := by
    intro Y hY
    ext D
    have lt : Y ⋖ D → C < D := fun h => (walk_le hY).trans_lt h.1
    exact ⟨fun ⟨a, b, c⟩ => have hc := c (on hY).1; ⟨a, (same D (lt a) hc).1.1 b, fun _ => hc⟩,
      fun ⟨a, b, c⟩ => have hc := c (on hY).2; ⟨a, (same D (lt a) hc).1.2 b, fun _ => hc⟩⟩
  have st : ∀ {Y D}, ReflTransGen w.Step C Y → (w.Step Y D ↔ w'.Step Y D) := by
    intro Y D hY
    unfold Guide.Step
    rw [ch hY]
    exact Iff.rfl
  clear h1 h2
  have h1 := (walkPasses V B size rank cross stop s votes X C H hc ht hf hX hC hk h he).2
  have h2 := (walkPasses V B size rank cross' stop' s votes X' C H' hc ht hf' hX' hC hk' h' he').2
  have key : ∀ {Y}, ReflTransGen w.Step C Y → ReflTransGen w.Step Y H → ReflTransGen w'.Step Y H' → H = H' := by
    intro Y hY h1 h2
    induction h1 using ReflTransGen.head_induction_on with
    | refl =>
      rcases h2.cases_head with rfl | ⟨D, hD, _⟩
      · rfl
      · exact (he ▸ ((st hY).2 hD).1 : D ∈ (∅ : Set B)).elim
    | @head Y Z hs1 hr ih =>
      rcases h2.cases_head with rfl | ⟨D, hD, hr'⟩
      · exact (he' ▸ ((st hY).1 hs1).1 : Z ∈ (∅ : Set B)).elim
      · obtain rfl := step_unique hs1 ((st hY).2 hD)
        exact ih (hY.tail hs1) hr'
  exact key .refl h1 h2

theorem walkEnds : WalkEnds := by
  intro B _ w X hf hr hX hway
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

theorem greatest {B : Type} [PartialOrder B] {S : Set B} (hf : S.Finite) (hn : S.Nonempty) (ho : ∀ X ∈ S, ∀ Y ∈ S, OneChain X Y) : ∃ X, IsGreatest S X := by
  obtain ⟨X, hX⟩ := hf.exists_maximal hn
  exact ⟨X, hX.1, fun Y hY => (ho Y hY X hX.1).elim id fun h => hX.2 hY h⟩

theorem simpleIsWalk : SimpleIsWalk := by
  intro V B _ _ _ size rank locks s votes H hc ht fin hl ho
  obtain ⟨X, hX⟩ : ∃ X, IsGreatest (insert ⊥ locks) X := by
    refine greatest (hl.insert _) ⟨⊥, Or.inl rfl⟩ ?_
    rintro X (rfl | hX) Y (rfl | hY)
    exacts [Or.inl le_rfl, Or.inl bot_le, Or.inr bot_le, ho X hX Y hY]
  let g := bySupport size rank s votes
  have step : ∀ {C}, Majority size s votes votes C → ∀ Y, Y < C → ∃ D ≤ C, g.Step Y D := by
    intro C hC Y hY
    obtain ⟨D, hcov, hDC⟩ := cover ((fin C).subset fun D (h : Y < D ∧ D ≤ C) => h.2) hY
    have hm := majority_mono hc hDC hC
    refine ⟨D, hDC, ⟨hcov, trivial, fun _ => hm⟩, fun D' hD' hne => absurd ?_ hne⟩
    rcases share hc ht (hD'.2.2 trivial) hm with h | h
    · exact h.eq_of_not_lt fun h => hcov.2 hD'.1.1 h
    · exact (h.eq_of_not_lt fun h => hD'.1.2 hcov.1 h).symm
  have up : ∀ {Y}, ReflTransGen g.Step X Y → Y = X ∨ Majority size s votes votes Y := fun h => h.cases_tail.imp (fun h => h) fun ⟨_, _, h⟩ => h.1.2.2 trivial
  constructor
  · intro hH
    have hXH : X ≤ H := hX.1.elim (fun h => h ▸ bot_le) (hH.aboveLocks X)
    have he : g.children H = ∅ := Set.eq_empty_iff_forall_notMem.2 fun D ⟨h1, _, h2⟩ => h1.1.not_ge
      (hH.aboveMajorities D (h2 trivial) fun Y hY => Or.inr ((hH.aboveLocks Y hY).trans h1.1.le))
    refine ⟨X, hX, ?_, he⟩
    rcases hXH.eq_or_lt with rfl | hlt
    · exact .refl
    have hm : Majority size s votes votes H := by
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

theorem walkReads : WalkReads := by
  intro V B _ _ size rank known locks b r P hc hk h
  have sees : ∀ {v s} {S : Votes V B}, S ⊆ r.seen v s 5 → ∀ {C}, Majority size s S S C → ∀ D ≤ C, D ∈ known v (s + 1) := by
    intro v s S hS C hC D hD
    obtain ⟨x, X, hX, hCX⟩ := voter hc hC
    exact hk.below _ _ X (hk.voted v s x X (hS hX)) D (hD.trans hCX)
  refine ⟨⟨fun _ _ => ⊥, fun _ _ => True, fun _ _ => Or.inl rfl, fun _ _ _ => trivial, fun v s R C hR hC => ?_, fun s v hv C hC _ => (h.results s v hv C).1 hC,
    fun v s L S H ⟨X, hX, hw, _⟩ Y hY => (hX.2 (Or.inr hY)).trans (walk_le hw), fun s v hv S hS L H ⟨X, hX, hw, he⟩ C hC hCL _ => ?_⟩, ⟨fun _ _ => rfl, fun _ _ => trivial⟩, ?_⟩
  · by_cases hv : v ∈ r.awake s
    · exact Or.inl ((h.results s v hv C).2 ⟨R, hR, hC⟩)
    · exact absurd ((h.asleep s v hv).symm.trans hR).symm (Option.some_ne_none R)
  · have : OneChain C X := hX.1.elim (fun h => h ▸ Or.inr bot_le) (hCL X)
    exact this.elim (·.trans (walk_le hw)) fun hle => walk_le
      (walkPasses V B size rank _ _ s S X C H hc h.tree (hk.finite v _) hle hC (fun D _ hD => sees hS hC D hD) hw he).2
  · intro s v hv w hw S hS hS' _ Has h0 _ _ L L' hL hL' H ⟨X, hX, h1, h2⟩ H' ⟨X', hX', h1', h2'⟩
    have mX : Majority size s S S X := hX.1.elim (fun h => h ▸ h0) (hL X)
    have mX' : Majority size s S S X' := hX'.1.elim (fun h => h ▸ h0) (hL' X')
    obtain ⟨C, hC, h3, h4⟩ : ∃ C, Majority size s S S C ∧ X ≤ C ∧ X' ≤ C := (share hc h.tree mX mX').elim (fun h => ⟨X', mX', h, le_rfl⟩) fun h => ⟨X, mX, le_rfl, h⟩
    refine walksMeet V B size rank (known v (s + 1)) (known w (s + 1)) Set.univ Set.univ s S X X' C H H' hc h.tree (hk.finite v _) (hk.finite w _) h3 h4 hC (fun D _ hD => sees hS hC D hD)
      (fun D _ hD => sees hS' hC D hD) trivial trivial (fun D _ hD => ?_) h1 h2 h1' h2'
    -- those that voted twice are fewer than half, so somebody else voted for `D`
    obtain ⟨x, ⟨Y, hY, hDY⟩, -⟩ : (support S S D).Nonempty := by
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
    have k2 : D ∈ known w (s + 1) := hk.below _ _ Y (hk.voted w s x Y (hS' hY)) D hDY
    exact ⟨⟨fun _ => k2, fun _ => k1⟩, fun _ => trivial, fun _ => trivial⟩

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
def three : Votes (Fin 3) Fork := {(0, a), (1, b), (2, a), (2, b)}

theorem half (C : Fork) (hC : C ≠ g) : (heard three).ncard < 2 * score (fun _ A => A.ncard) 0 three C := by
  have h3 : (heard three).ncard ≤ 3 := (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ]; simp)
  have key : ∀ x : Fin 3, x ≠ 2 → (∀ X, (x, X) ∈ three ↔ X = C) → (heard three).ncard < 2 * score (fun _ A => A.ncard) 0 three C := by
    intro x hx hC
    have hsub : ({2, x} : Set (Fin 3)) ⊆ votedTwice three ∪ support three three C := by
      rintro y (rfl | rfl)
      · exact Or.inl ⟨a, b, by simp [three], by simp [three], by decide⟩
      · exact Or.inr ⟨⟨C, (hC C).2 rfl, le_rfl⟩, fun X Y h1 h2 => ((hC X).1 h1).trans ((hC Y).1 h2).symm⟩
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hx.symm] at h
    unfold score
    change _ < 2 * (votedTwice three ∪ support three three C).ncard
    omega
  cases C
  · exact absurd rfl hC
  · exact key 0 (by decide) fun X => by simp [three]
  · exact key 1 (by decide) fun X => by simp [three]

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
  ⟨Fin 3, Fork, inferInstance, inferInstance, inferInstance, Fork.three, .a, .b, by unfold OneChain; decide,
    Fork.half .a (by decide), Fork.half .b (by decide)⟩

theorem limitsSplit : LimitsSplit :=
  ⟨Fin 3, Fork, inferInstance, inferInstance, inferInstance, Fork.three, fun _ => 0, _, _, .a, .b, by decide,
    Fork.ends_at .a (by decide), Fork.ends_at .b (by decide)⟩

end Consensus.Layers.Walk
end
