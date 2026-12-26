module
public import ConsensusLeanTest.Layers.Check.QuickRuns

public section

/-! # Without optimistic locks nothing changes, and three quarters are tight

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {Φ : V → Nat → Limits B} {r : Run V B}
set_option quotPrecheck false
local notation "Λ" => (Locks.within Φ (Today.locks (B := B) count committee k c))
local notation "Λ₀" => (Locks.within Φ (none (V := V) (B := B)))
local notation "q₀" => ((fun _ _ _ => ∅ : Quick V B))

/-- The locks `H'` are those of `H`, but for some on genesis that are not fast. -/
@[expose] def Same (H H' : Set (Lock B)) : Prop := H ⊆ H' ∧ ∀ L ∈ H', L ∈ H ∨ L.block = ⊥ ∧ L.kind ≠ "fast"

theorem Same.image {H H' : Set (Lock B)} (h : Same H H') {g : Lock B → Lock B} (h1 : ∀ L, (g L).block ≤ L.block) (h2 : ∀ L, (g L).kind = "fast" → L.kind = "fast") : Same (g '' H) (g '' H') := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact (h.2 L hL).imp (fun hL => ⟨L, hL, rfl⟩) fun ⟨h3, h4⟩ => ⟨le_bot_iff.1 ((h1 L).trans h3.le), fun h5 => h4 (h2 L h5)⟩
theorem pull_kind {l : Limits B} {L L' : Lock B} (h : (l.pull L L').kind = "fast") : L'.kind = "fast" := by
  classical
  change (if l.root ≤ L.block then L'.kind else "passed") = "fast" at h
  split at h
  · exact h
  · exact absurd h (by decide)
theorem Same.blocks {H H' : Set (Lock B)} (h : Same H H') : Lock.block '' H \ {⊥} = Lock.block '' H' \ {⊥} := by
  ext X
  refine ⟨fun ⟨h1, h2⟩ => ⟨Set.image_mono h.1 h1, h2⟩, ?_⟩
  rintro ⟨⟨L, hL, rfl⟩, h2⟩
  exact ⟨⟨L, (h.2 L hL).resolve_right fun h3 => h2 h3.1, rfl⟩, h2⟩

/-- A rule writes the same with them. -/
theorem Same.writes {H H' : Set (Lock B)} (h : Same H H') (j : Nat) (n : Past V B j) : (Today.locks count committee k c).writes j n H = (Today.locks count committee k c).writes j n H' := by
  have e1 : addsUp k c j H = addsUp k c j H' := by
    have e : {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} = {e | ∃ L ∈ H', L.kind = "fast" ∧ e = L.last} := Set.ext fun e =>
      ⟨fun ⟨L, hL, h1, h2⟩ => ⟨L, h.1 hL, h1, h2⟩, fun ⟨L, hL, h1, h2⟩ => ⟨L, (h.2 L hL).resolve_right fun h3 => h3.2 h1, h1, h2⟩⟩
    unfold addsUp
    rw [e]
  have e2 : ∀ X : B, (∀ M ∈ H, OneChain X M.block) ↔ ∀ M ∈ H', OneChain X M.block := fun X =>
    ⟨fun h1 M hM => (h.2 M hM).elim (h1 M) fun h2 => Or.inr (h2.1.le.trans bot_le), fun h1 M hM => h1 M (h.1 hM)⟩
  refine Set.ext fun L => or_congr Iff.rfl ?_
  change _ ∧ _ ∧ L.last = addsUp k c j H ∧ IsGreatest {X ∈ _ | ∀ M ∈ H, OneChain X M.block} _ ↔ _ ∧ _ ∧ L.last = addsUp k c j H' ∧ IsGreatest {X ∈ _ | ∀ M ∈ H', OneChain X M.block} _
  simp only [e1, e2]

theorem moves_kind {v s S} (L : Lock B) : ((Λ).moves v s S L).kind = "fast" → L.kind = "fast" := fun h => pull_kind h
theorem trims_kind {v s} (L : Lock B) : ((Λ).trims v s L).kind = "fast" → L.kind = "fast" := fun h => pull_kind h

theorem held_same [Finite V] (ht : Tree B) (v : V) : ∀ s, Same (Quick.held Λ Λ₀ q₀ twoProposals r v s) ((Λ).held v (r.diary twoProposals v) s) := by
  classical
  have low := Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)
  intro s
  induction s with
  | zero => exact ⟨subset_rfl, fun L hL => hL.elim⟩
  | succ s ih =>
    set D' := Quick.diary q₀ v (r.diary twoProposals v)
    set HA := (Quick.beside Λ Λ₀ q₀ v D').next v D' s (Quick.held Λ Λ₀ q₀ twoProposals r v s)
    set HB := (Λ).next v (r.diary twoProposals v) s ((Λ).held v (r.diary twoProposals v) s)
    have hset : D'.settles s ↔ (r.diary twoProposals v).settles s := ⟨fun h => h.elim id fun ⟨_, h⟩ => h.elim, Or.inl⟩
    have h1 : Same HA HB := by
      change Same (if D'.settles s then _ else _) (if (r.diary twoProposals v).settles s then _ else _)
      by_cases h : (r.diary twoProposals v).settles s
      · rw [ite_eq_left h, ite_eq_left (hset.2 h)]
        have e : (Quick.beside Λ Λ₀ q₀ v D').moves v s (r.used twoProposals v s) = (Λ).moves v s (r.used twoProposals v s) := funext fun L => ite_eq_right fun ⟨_, h⟩ => h.elim
        change Same ((Quick.beside Λ Λ₀ q₀ v D').moves v s (r.used twoProposals v s) '' _) ((Λ).moves v s (r.used twoProposals v s) '' _)
        rw [e]
        exact ih.image (fun L => (low.1 _ _ _ _).1) moves_kind
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hset.1 h')]
        exact ih
    have h2 : Same ((Λ).trims v s '' HA) ((Λ).trims v s '' HB) := h1.image (fun L => (low.2 _ _ _).1) trims_kind
    -- a new lock that binds is against none that the node has
    have fits : ∀ N ∈ (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA), s + 2 ≤ N.last → ∀ E ∈ (Λ).trims v s '' HA, OneChain N.block E.block := by
      intro N hN hl E hE
      rcases hN with ⟨-, hr, -⟩ | ⟨-, -, -, hf⟩
      · obtain ⟨M, hM, rfl⟩ := hE
        obtain ⟨M', hM', h3, h4⟩ := next_from (beside_lowers (k := k) (c := c) (committee := committee) (r := r) (Φ := Φ) (q := q₀) v) M hM
        obtain ⟨h0, j, hj, ⟨_, h, _⟩ | ⟨H, N', hN', h5, h6, h7⟩⟩ := held_own M' hM'
        · exact h.elim
        obtain ⟨R, hR, h8⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N' hN' h7
        have h9 := (Today.today_sound (Φ := Φ)).last _ _ _ N' hN'
        obtain ⟨R', hR', h10⟩ := hr.2 j hj.le (by omega)
        obtain rfl := Option.some.inj (hR.symm.trans hR')
        exact ht _ _ _ h10 ((((low.2 _ _ _).1.trans h3).trans h5).trans h8)
      · exact hf.1.2 E hE
    let F : B → Prop := fun X => ∀ E ∈ (Λ).trims v s '' HA ∪ (Λ₀).trims v s '' (Quick.storing Λ₀ q₀).next v D' s ∅ ∪ ∅, OneChain X E.block
    have hF : ∀ N ∈ (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA), s + 2 ≤ N.last → N.backTo F = N := by
      intro N hN hl
      have : F N.block := by
        rintro E ((hE | ⟨M, hM, -⟩) | hE)
        · exact fits N hN hl E hE
        · obtain ⟨_, h, _⟩ := next_from (storing_lowers none_lowers) M hM; exact h.elim
        · exact hE.elim
      exact congrArg (fun X => ({ N with block := X } : Lock B)) (highestUpTo_eq this)
    have h3 : ∀ L, s + 2 ≤ L.last → (L ∈ (Quick.beside Λ Λ₀ q₀ v D').writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA) ↔
        L ∈ (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HB) ∧ L.block ≠ ⊥) := by
      intro L hl
      rw [← show (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA) = (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HB) from h2.writes s _]
      constructor
      · rintro (h | ⟨⟨N, hN, rfl⟩, h⟩)
        · obtain ⟨_, h, _⟩ := next_from (storing_lowers none_lowers) L h; exact h.elim
        · have e := hF N hN hl
          refine ⟨?_, h⟩
          change N.backTo F ∈ _
          rwa [e]
      · exact fun ⟨hN, h⟩ => Or.inr ⟨⟨L, hN, hF L hN hl⟩, h⟩
    have h4 : ∀ L, s + 2 ≤ L.last → (L ∈ HA ∪ (Quick.beside Λ Λ₀ q₀ v D').writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA) → L ∈ HB ∪ (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HB)) ∧
        (L ∈ HB ∪ (Λ).writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HB) → L ∈ HA ∪ (Quick.beside Λ Λ₀ q₀ v D').writes s (fun i _ => r.notes v i) ((Λ).trims v s '' HA) ∨ L.block = ⊥ ∧ L.kind ≠ "fast") := by
      intro L hl
      refine ⟨fun h => h.imp (h1.1 ·) fun h => ((h3 L hl).1 h).1, fun h => ?_⟩
      rcases h with h | h
      · exact (h1.2 L h).imp_left Or.inl
      · by_cases hb : L.block = ⊥
        · refine Or.inr ⟨hb, fun hk => ?_⟩
          rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
          · rw [h] at hk; exact absurd hk (by decide)
          · exact h hb
        · exact Or.inl (Or.inr ((h3 L hl).2 ⟨h, hb⟩))
    constructor
    · rintro L ⟨hL, hl⟩
      refine ⟨?_, hl⟩
      change L ∈ (if r.result v s = Option.none then _ else _) at hL
      change L ∈ (if r.result v s = Option.none then _ else _)
      split at hL
      · rename_i h0
        rw [ite_eq_left h0]
        exact (h4 L hl).1 hL
      · rename_i h0
        rw [ite_eq_right h0]
        obtain ⟨M, hM, rfl⟩ := hL
        exact ⟨M, (h4 M (hl.trans (low.2 _ _ _).2.le)).1 hM, rfl⟩
    · rintro L ⟨hL, hl⟩
      change L ∈ (if r.result v s = Option.none then _ else _) at hL
      split at hL
      · rename_i h0
        refine ((h4 L hl).2 hL).imp_left fun h => ⟨?_, hl⟩
        change L ∈ (if r.result v s = Option.none then _ else _)
        rw [ite_eq_left h0]
        exact h
      · rename_i h0
        obtain ⟨M, hM, rfl⟩ := hL
        refine ((h4 M (hl.trans (low.2 _ _ _).2.le)).2 hM).imp (fun h => ⟨?_, hl⟩) fun ⟨h, h'⟩ => ⟨le_bot_iff.1 ((low.2 _ _ _).1.trans h.le), fun h5 => h' (trims_kind M h5)⟩
        change _ ∈ (if r.result v s = Option.none then _ else _)
        rw [ite_eq_right h0]
        exact ⟨M, h, rfl⟩
end

theorem noneIsToday : NoneIsToday := by
  intro V B _ _ _ k c committee rank r Φ dom ht P P' v s
  have h := held_same (k := k) (c := c) (committee := committee) (Φ := Φ) (r := r) ht v s
  have low := Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)
  refine ⟨?_, ?_, fun S => ?_⟩
  · change Lock.block '' (_ ∪ ∅) \ {⊥} = _
    rw [Set.union_empty]
    exact h.blocks
  · have h1 := (h.image (g := ((Today.locks count committee k c).within Φ).moves v s (r.used twoProposals v s)) (fun L => (low.1 _ _ _ _).1) moves_kind).image
      (g := ((Today.locks count committee k c).within Φ).trims v s) (fun L => (low.2 _ _ _).1) trims_kind
    refine Eq.trans ?_ h1.blocks
    change Lock.block '' (_ ∪ _ '' (_ '' ∅) ∪ _ '' ∅) \ {⊥} = _
    rw [Set.image_empty, Set.image_empty, Set.union_empty, Set.union_empty]
    rfl
  · have h1 := h.image (g := ((Today.locks count committee k c).within Φ).moves v s S) (fun L => (low.1 _ _ _ _).1) moves_kind
    refine Eq.trans ?_ h1.blocks
    change Lock.block '' (_ ∪ _ '' (∅ ∪ {L | L ∈ (∅ : Set (Lock B)) ∧ _})) \ {⊥} = _
    rw [show {L | L ∈ (∅ : Set (Lock B)) ∧ S.time = 4 * s + 5} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun _ h => h.1.elim, Set.union_empty, Set.image_empty, Set.union_empty]
    rfl

/-! ## Three quarters are tight -/

theorem threeQuartersTight : ThreeQuartersTight := by
  have nc : ∀ (p : Fin 4 → Prop) [DecidablePred p], ({x | p x} : Set (Fin 4)).ncard = (Finset.univ.filter p).card := fun p _ => by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  let W : Fin 4 → Runs8.Blk → Bool := fun x X => (x = 0 ∨ x = 1) ∧ X = .b ∨ (x = 0 ∨ x = 2) ∧ X = .e
  refine ⟨Fin 4, Runs8.Blk, inferInstance, inferInstance, inferInstance, full {x | W x.1 x.2 = true} 0, .b, .e, Runs8.tree, by unfold OneChain; decide, rfl, ?_, ?_, ?_⟩
  · change 2 * ({x | ∃ X Y, W x X = true ∧ W x Y = true ∧ X ≠ Y} : Set (Fin 4)).ncard < _
    rw [nc]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; decide +kernel
  · change _ ≤ 4 * (({x | ∃ X, W x X = true ∧ Runs8.Blk.b ≤ X} : Set (Fin 4)).ncard + 1)
    rw [nc]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; decide +kernel
  · change _ ≤ 4 * (({x | ∃ X, W x X = true ∧ Runs8.Blk.e ≤ X} : Set (Fin 4)).ncard + 1)
    rw [nc]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; decide +kernel

end Consensus.Layers.Optimistic
end
