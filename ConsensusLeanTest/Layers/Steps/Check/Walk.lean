module
public import ConsensusLeanTest.Layers.Steps.Check.GiveUp
public import ConsensusLeanTest.Layers.Steps.Walk.Glue
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A check of the obligations of the walk

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.Walk

open Chain Relation

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {known : Set B} {rank : B → Nat} {s : Nat} {votes : Votes V B}

theorem majority_mono (hc : Counts size) {C D : B} (h : C ≤ D) (hD : Majority size s votes votes D) : Majority size s votes votes C := by
  have := hc.mono s _ _ (show support votes votes D ⊆ support votes votes C from fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, h.trans hx⟩, ho⟩)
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

/-- A child with a majority of those that voted once counts more than any other child. -/
theorem most (hc : Counts size) (ht : Tree B) {H D D' : B} (hD : H ⋖ D) (hD' : H ⋖ D') (hne : D' ≠ D) (hm : Majority size s votes votes D) :
    score size s votes D' < score size s votes D := by
  have apart : support votes votes D ∩ support votes votes D' = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨⟨⟨X, hX, h1⟩, ho⟩, ⟨Y, hY, h2⟩, _⟩ => hne ?_
    obtain rfl := ho X Y hX hY
    rcases ht _ _ _ h1 h2 with h | h
    · exact ((h.lt_or_eq).resolve_left fun h => hD'.2 hD.1 h).symm
    · exact (h.lt_or_eq).resolve_left fun h => hD.2 hD'.1 h
  have h1 := score_eq (s := s) (votes := votes) hc D
  have h2 := score_eq (s := s) (votes := votes) hc D'
  have h3 : votedTwice votes ∩ (support votes votes D ∪ support votes votes D') = ∅ := by
    rw [Set.inter_union_distrib_left, twice_once, twice_once, Set.union_empty]
  have h4 := size_disjoint (s := s) hc h3
  rw [size_disjoint hc apart] at h4
  have h5 := hc.mono s (votedTwice votes ∪ (support votes votes D ∪ support votes votes D')) (heard votes) (by
    rintro x (⟨X, _, hX, _⟩ | ⟨⟨X, hX, _⟩, _⟩ | ⟨⟨X, hX, _⟩, _⟩) <;> exact ⟨X, hX⟩)
  unfold Majority at hm
  omega

/-- The child of `H` towards a block with a majority, if the node has the blocks between. -/
theorem towards (hc : Counts size) (ht : Tree B) (hf : known.Finite) {H C : B} (hC : Majority size s votes votes C) (hk : ∀ D ≤ C, D ∈ known) (h : H < C) :
    ∃ D ≤ C, Step size known rank s votes H D := by
  have hS : {D | H < D ∧ D ≤ C}.Finite := hf.subset fun D h => hk D h.2
  obtain ⟨D, hD⟩ := hS.exists_minimal ⟨C, h, le_rfl⟩
  have hcov : H ⋖ D := ⟨hD.1.1, fun D' h1 h2 => absurd (hD.2 ⟨h1, h2.le.trans hD.1.2⟩ h2.le) h2.not_ge⟩
  have hm := majority_mono hc hD.1.2 hC
  refine ⟨D, hD.1.2, ⟨hk D hD.1.2, hcov, ?_⟩, fun D' hD' hne => Or.inl (most hc ht hcov hD'.2.1 hne hm)⟩
  have := score_eq (s := s) (votes := votes) hc D
  unfold Majority at hm
  omega

/-- There is one best child at most. -/
theorem step_unique {H D D' : B} (h : Step size known rank s votes H D) (h' : Step size known rank s votes H D') : D = D' := by
  by_contra hne
  rcases h.2 D' h'.1 (Ne.symm hne) with a | a <;> rcases h'.2 D h.1 hne with b | b <;> omega

theorem step_lt {H D : B} (h : Step size known rank s votes H D) : H < D := h.1.2.1.1
theorem walk_le {H D : B} (h : ReflTransGen (Step size known rank s votes) H D) : H ≤ D := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (step_lt h).le

/-- **The walk passes every block with a majority.** -/
theorem passes (hc : Counts size) (ht : Tree B) (hf : known.Finite) {X H C : B} (hC : Majority size s votes votes C) (hk : ∀ D ≤ C, D ∈ known)
    (h : ReflTransGen (Step size known rank s votes) X H) (he : ∀ D, ¬ Step size known rank s votes H D) (hX : X ≤ C) :
    ReflTransGen (Step size known rank s votes) C H := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases hX.eq_or_lt with rfl | hlt
    · exact .refl
    · obtain ⟨D, -, hD⟩ := towards (rank := rank) hc ht hf hC hk hlt
      exact absurd hD (he D)
  | head hs hr ih =>
    rcases hX.eq_or_lt with rfl | hlt
    · exact .head hs hr
    · obtain ⟨D, hDC, hD⟩ := towards (rank := rank) hc ht hf hC hk hlt
      exact ih (step_unique hD hs ▸ hDC)

theorem ends_unique {X H H' : B} (h : ReflTransGen (Step size known rank s votes) X H) (h' : ReflTransGen (Step size known rank s votes) X H')
    (he : ∀ D, ¬ Step size known rank s votes H D) (he' : ∀ D, ¬ Step size known rank s votes H' D) : H = H' := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases h'.cases_head with rfl | ⟨D, hD, _⟩
    · rfl
    · exact absurd hD (he D)
  | head hs hr ih =>
    rcases h'.cases_head with rfl | ⟨D, hD, hr'⟩
    · exact absurd hs (he' _)
    · exact ih (step_unique hD hs ▸ hr')

theorem ends (hf : known.Finite) (X : B) : ∃ H, ReflTransGen (Step size known rank s votes) X H ∧ ∀ D, ¬ Step size known rank s votes H D := by
  have key : ∀ n X, {D | D ∈ known ∧ X < D}.ncard ≤ n → ∃ H, ReflTransGen (Step size known rank s votes) X H ∧ ∀ D, ¬ Step size known rank s votes H D := by
    intro n
    induction n with
    | zero =>
      intro X hn
      refine ⟨X, .refl, fun D hD => ?_⟩
      have h0 := (Set.ncard_eq_zero (hf.subset fun _ h => h.1)).1 (Nat.le_zero.1 hn)
      exact (h0 ▸ (⟨hD.1.1, step_lt hD⟩ : D ∈ {D | D ∈ known ∧ X < D}) : D ∈ (∅ : Set B)).elim
    | succ n ih =>
      intro X hn
      by_cases h : ∃ D, Step size known rank s votes X D
      · obtain ⟨D, hD⟩ := h
        have hlt : {D' | D' ∈ known ∧ D < D'}.ncard < {D' | D' ∈ known ∧ X < D'}.ncard :=
          Set.ncard_lt_ncard ⟨fun D' h => ⟨h.1, (step_lt hD).trans h.2⟩, fun h => lt_irrefl D (h ⟨hD.1.1, step_lt hD⟩).2⟩ (hf.subset fun _ h => h.1)
        obtain ⟨H, h1, h2⟩ := ih D (by omega)
        exact ⟨H, .head hD h1, h2⟩
      · exact ⟨X, .refl, fun D hD => h ⟨D, hD⟩⟩
  exact key _ X le_rfl
end

theorem walkEnds : WalkEnds := by
  intro V B _ _ size known rank locks b r life hk hl fin v s votes
  let L := locks (r.notesFor b v s votes) (s + 1)
  have flock : L.Finite := by
    refine ((Set.finite_Iio (s+1)).biUnion (t := fun j => {X | ∃ R, r.result v j = some R ∧ X ≤ R}) fun j _ => ?_).subset fun X hX => ?_
    · rcases r.result v j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    · obtain ⟨j, h1, h2, hw⟩ := hl.rests _ _ X hX
      exact Set.mem_biUnion (Set.mem_Iio.2 (by omega : j < s+1)) hw
  obtain ⟨X, hX, hT⟩ : ∃ X, (X = ⊥ ∨ X ∈ L) ∧ ∀ Y ∈ L, Y ≤ X := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨⊥, Or.inl rfl, fun Y hY => absurd (h ▸ hY) (Set.notMem_empty Y)⟩
    · obtain ⟨X, hX⟩ := flock.exists_maximal h
      exact ⟨X, Or.inr hX.1, fun Y hY => (hl.chain _ _ Y hY X hX.1).elim id fun h => hX.2 hY h⟩
  obtain ⟨H, h1, h2⟩ := ends (size := size) (rank := rank) (s := s) (votes := votes) (hk v s) X
  exact ⟨H, X, hX, hT, h1, h2⟩

theorem walkChooses : WalkChooses := by
  intro V B _ _ size known rank locks b r P hc hk c h
  have sees : ∀ {v s} {S : Votes V B}, v ∈ r.awake s → S ⊆ r.seen v s 5 → ∀ {C}, Majority size s S S C → ∀ D ≤ C, D ∈ known v s := by
    intro v s S hv hS C hC D hD
    obtain ⟨x, ⟨X, hX, hCX⟩, -⟩ : (support S S C).Nonempty := by
      by_contra hn
      rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
    exact hk.voted s v hv x X (hS hX) D (hD.trans hCX)
  refine ⟨⟨fun s v hv C hC => Or.inl hC, fun s v hv C hC _ => hC, fun v s L S H hH X hX => ?_, fun s v hv H hH C _ hC hX => ?_⟩, fun s v hv C hC => hC, ?_⟩
  · obtain ⟨X', _, hT, hw, _⟩ := hH
    exact (hT X hX).trans (walk_le hw)
  · obtain ⟨X, hX', _, hw, he⟩ := hH
    have : OneChain C X := hX'.elim (fun h => Or.inr (h ▸ bot_le)) (hX X)
    rcases this with hle | hle
    · exact hle.trans (walk_le hw)
    · exact walk_le (passes hc h.tree (hk.finite v s) hC (sees hv (view_le h hv) hC) hw he hle)
  · intro s hs p hp w hw L L' hL hL' H ⟨X, hX, _, h1, h2⟩ H' ⟨X', hX', _, h1', h2'⟩
    let S := r.seen p s 4
    have maj : ∀ {X}, (r.outcome P).AllVoteFor s X → Majority size s S S X := fun hX =>
      c.all s _ hs hX p hp p 4 _ _ (h.keeps s p hp 2 4 (by omega)) le_rfl
    have s1 : S ⊆ r.seen p s 5 := h.keeps s p hp 4 5 (by omega)
    have s2 : S ⊆ r.seen w s 5 := hs.relay p hp w hw 4 (by omega) (by omega)
    have mX : Majority size s S S X := maj (hX.elim (fun h => h ▸ fun _ _ => bot_le) (hL X))
    have mX' : Majority size s S S X' := maj (hX'.elim (fun h => h ▸ fun _ _ => bot_le) (hL' X'))
    -- In a good slot nobody gets half by those that voted twice, so both nodes know all children.
    have same : ∀ {v v' H D}, S ⊆ r.seen v' s 5 → v' ∈ r.awake s → D ∈ children size (known v s) s S H → D ∈ children size (known v' s) s S H := by
      intro v v' H D hS hv ⟨_, hD, hm⟩
      refine ⟨?_, hD, hm⟩
      have sub : votedTwice S ⊆ r.others s := fun x ⟨Y, Z, hY, hZ, hne⟩ =>
        (h.genuine p s 4 x Y hY).1.resolve_left fun hv => hne (((h.genuine p s 4 x Y hY).2 hv).trans ((h.genuine p s 4 x Z hZ).2 hv).symm)
      have a1 := hc.mono s _ _ sub
      have a2 : size s (votedTwice S ∪ r.voters s) ≤ size s (heard S) := hc.mono s _ _ (by
        rintro x (⟨Y, _, hY, _⟩ | hx)
        · exact ⟨Y, hY⟩
        · exact ⟨_, h.keeps s p hp 2 4 (by omega) (hs.arrive x hx p hp)⟩)
      have a3 : votedTwice S ∩ r.voters s = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨⟨Y, Z, hY, hZ, hne⟩, hv⟩ =>
        hne (((h.genuine p s 4 x Y hY).2 hv).trans ((h.genuine p s 4 x Z hZ).2 hv).symm)
      rw [size_disjoint hc a3] at a2
      have a4 : size s (r.others s) < size s (r.voters s) := hs.majority
      have a5 := score_eq (s := s) (votes := S) hc D
      obtain ⟨x, ⟨Y, hY, hDY⟩, -⟩ : (support S S D).Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at a5
        have hm : size s (heard S) < 2 * score size s S D := hm
        omega
      exact hk.voted s v' hv x Y (hS hY) D hDY
    have eq : Step size (known p s) rank s S = Step size (known w s) rank s S := by
      funext H D
      exact propext ⟨fun ⟨a, d⟩ => ⟨same s2 hw a, fun D' h' => d D' (same s1 hp h')⟩, fun ⟨a, d⟩ => ⟨same s1 hp a, fun D' h' => d D' (same s2 hw h')⟩⟩
    change ReflTransGen (Step size (known p s) rank s S) X H at h1
    change ∀ D, ¬ Step size (known p s) rank s S H D at h2
    have kp : ∀ {C}, Majority size s S S C → ∀ D ≤ C, D ∈ known p s := fun hC => sees hp s1 hC
    rw [← eq] at h1' h2'
    rcases c.one s _ _ _ mX mX' with hle | hle
    · exact ends_unique (passes hc h.tree (hk.finite p s) mX' (kp mX') h1 h2 hle) h1' h2 h2'
    · exact ends_unique h1 (passes hc h.tree (hk.finite p s) mX (kp mX) h1' h2' hle) h2 h2'

open GiveUp.Camps in
theorem twoCandidates : TwoCandidates := by
  let S : Votes (Fin 3) Blk := {(0, .a), (1, .b), (2, .a), (2, .b)}
  have h3 : (heard S).ncard ≤ 3 := (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by rw [Set.ncard_univ]; simp)
  have key : ∀ (x : Fin 3) (C : Blk), x ≠ 2 → (∀ X, (x, X) ∈ S ↔ X = C) → (heard S).ncard < 2 * score (fun _ A => A.ncard) 0 S C := by
    intro x C hx hC
    have hsub : ({2, x} : Set (Fin 3)) ⊆ votedTwice S ∪ support S S C := by
      rintro y (rfl | rfl)
      · exact Or.inl ⟨.a, .b, by simp [S], by simp [S], by decide⟩
      · exact Or.inr ⟨⟨C, (hC C).2 rfl, le_rfl⟩, fun X Y h1 h2 => ((hC X).1 h1).trans ((hC Y).1 h2).symm⟩
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hx.symm] at h
    unfold score
    change _ < 2 * (votedTwice S ∪ support S S C).ncard
    omega
  exact ⟨Fin 3, Blk, inferInstance, inferInstance, inferInstance, S, .a, .b, by unfold OneChain; decide,
    key 0 .a (by decide) (fun X => by simp [S]), key 1 .b (by decide) (fun X => by simp [S])⟩

theorem walk_ok {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k : Nat} : Claims V B k :=
  claims ⟨countingWorks, majorityChooses, headsExist, startWorks, recoveryWorks, outageWorks⟩ Paper.numbersCount Paper.slowLocks
    Paper.slowLocksBacked Paper.oneProposalOk walkChooses walkEnds

end Consensus.Layers.Steps.Walk
end
