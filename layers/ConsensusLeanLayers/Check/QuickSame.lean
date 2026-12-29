module
public import ConsensusLeanLayers.Check.QuickRuns

public section

/-! # Without optimistic locks nothing changes, and three quarters are tight

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {Φ : V → Nat → Limits B} {r : Run V B}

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

/-- The fast locks written with them are the same. -/
theorem Same.fast {H H' : Set (Lock B)} (h : Same H H') (j : Nat) (n : Past V B j) : fastLocks count committee (addsUp k c) j n H = fastLocks count committee (addsUp k c) j n H' := by
  have e1 : addsUp k c j H = addsUp k c j H' := by
    have e : {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} = {e | ∃ L ∈ H', L.kind = "fast" ∧ e = L.last} := Set.ext fun e =>
      ⟨fun ⟨L, hL, h1, h2⟩ => ⟨L, h.1 hL, h1, h2⟩, fun ⟨L, hL, h1, h2⟩ => ⟨L, (h.2 L hL).resolve_right fun h3 => h3.2 h1, h1, h2⟩⟩
    unfold addsUp
    rw [e]
  have e2 : ∀ X : B, (∀ M ∈ H, OneChain X M.block) ↔ ∀ M ∈ H', OneChain X M.block := fun X =>
    ⟨fun h1 M hM => (h.2 M hM).elim (h1 M) fun h2 => Or.inr (h2.1.le.trans bot_le), fun h1 M hM => h1 M (h.1 hM)⟩
  refine Set.ext fun L => ?_
  change _ ∧ _ ∧ L.last = addsUp k c j H ∧ IsGreatest {X ∈ _ | ∀ M ∈ H, OneChain X M.block} _ ↔ _ ∧ _ ∧ L.last = addsUp k c j H' ∧ IsGreatest {X ∈ _ | ∀ M ∈ H', OneChain X M.block} _
  simp only [e1, e2]
/-- And so is all that a rule writes. -/
theorem Same.writes {H H' : Set (Lock B)} (h : Same H H') (j : Nat) (n : Past V B j) : (Today.locks count committee k c).writes j n H = (Today.locks count committee k c).writes j n H' :=
  Set.ext fun L => or_congr Iff.rfl (Set.ext_iff.1 (h.fast j n) L)

theorem moves_kind {v s S} (L : Lock B) : ((Locks.within Φ (Today.locks (B := B) count committee k c)).moves v s S L).kind = "fast" → L.kind = "fast" := fun h => pull_kind h
theorem trims_kind {v s} (L : Lock B) : ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s L).kind = "fast" → L.kind = "fast" := fun h => pull_kind h

/-- What a vote makes of the older locks is what `Locks.next` says. -/
theorem count_next {v s} : ((atCount k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older = (Locks.within Φ (Today.locks (B := B) count committee k c)).next v (r.diary twoProposals v) s ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) ((fun _ _ _ => [] : Quick V B)) twoProposals r) v s).older := by
  classical
  change (if v ∈ r.up s 5 then _ else _ : Stock B).older = if v ∈ r.up s 5 then _ else _
  split <;> rfl

/-- If the locks are the same after a count, they are at the next one. -/
theorem Same.counted [Finite V] {v s} (h : Same ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) ((fun _ _ _ => [] : Quick V B)) twoProposals r) v s).older ((Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) s)) :
    Same ((atCount k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older ((Locks.within Φ (Today.locks (B := B) count committee k c)).next v (r.diary twoProposals v) s ((Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) s)) := by
  classical
  rw [count_next]
  change Same (if (r.diary twoProposals v).settles s then _ else _) (if (r.diary twoProposals v).settles s then _ else _)
  split
  · exact h.image (fun L => ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 _ _ _ _).1) moves_kind
  · exact h

theorem held_same [Finite V] (ht : Tree B) (v : V) : ∀ s, ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) ((fun _ _ _ => [] : Quick V B)) twoProposals r) v s).recent = ∅ ∧ Same ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) ((fun _ _ _ => [] : Quick V B)) twoProposals r) v s).older ((Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) s) := by
  classical
  have low := Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)
  have sound := Today.today_sound (k := k) (c := c) (committee := committee) (Φ := Φ)
  intro s
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨_, hw, _⟩ := (stock_own s).2 L hL; List.not_mem_nil hw, ?_⟩
  induction s with
  | zero => exact ⟨subset_rfl, fun L hL => hL.elim⟩
  | succ s ih =>
    set HA := ((atCount k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older with hHA
    set HB := (Locks.within Φ (Today.locks (B := B) count committee k c)).next v (r.diary twoProposals v) s ((Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) s)
    have h1 : Same HA HB := ih.counted
    have h2 : Same ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HA) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HB) := h1.image (fun L => (low.2 _ _ _).1) trims_kind
    have e1 : ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).recent = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨M, hM, _⟩ := kept_from.2.1 L hL; let ⟨N, hN, _⟩ := count_recent M hM; let ⟨_, hw, _⟩ := (stock_own s).2 N hN; List.not_mem_nil hw
    have e2 : ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).new = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨M, hM, _⟩ := kept_from.2.2 L hL; let ⟨_, hw, _⟩ := count_new M hM; List.not_mem_nil hw
    let F : B → Prop := fun X => ∀ E ∈ ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).all, OneChain X E.block
    -- what the node has after the count
    have eA : ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) ((fun _ _ _ => [] : Quick V B)) twoProposals r) v (s + 1)).older = {L ∈ ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older ∪ (Φ v (4 * s + 6)).store {L ∈ Lock.backTo F '' (Today.locks count committee k c).writes s (fun i _ => r.notes v i) ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older | L.block ≠ ⊥} | s + 2 ≤ L.last} := by
      change {L ∈ ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older ∪ ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).recent ∪ _ | _} = _
      rw [e1, Set.union_empty]
      rfl
    rw [eA]
    by_cases h0 : r.result v s = Option.none
    · -- without a result nothing is written
      have e3 : ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older = HA := by unfold kept; rw [ite_eq_left h0]
      have none' : ∀ H, ∀ N ∈ (Today.locks (B := B) count committee k c).writes s (fun i _ => r.notes v i) H, ¬ s + 2 ≤ N.last := fun H N hN hl => by
        obtain ⟨R, hR, -⟩ := sound.rests _ _ _ N hN hl
        exact Option.some_ne_none R (hR.symm.trans h0)
      rw [e3]
      have eB : (Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) (s + 1) = {L ∈ HB ∪ (Locks.within Φ (Today.locks (B := B) count committee k c)).writes s (fun i _ => r.notes v i) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HB) | s + 2 ≤ L.last} := by
        change {L ∈ (if r.result v s = Option.none then _ else _) | _} = _
        rw [ite_eq_left h0]
        rfl
      rw [eB]
      constructor
      · rintro L ⟨hL | hL, hl⟩
        · exact ⟨Or.inl (h1.1 hL), hl⟩
        · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, -, h5⟩ := store_from hL
          exact (none' _ N hN (hl.trans h5.le)).elim
      · rintro L ⟨hL | hL, hl⟩
        · exact (h1.2 L hL).imp_left fun h => ⟨Or.inl h, hl⟩
        · exact (none' _ L hL hl).elim
    · have e3 : ((kept k c committee Φ ((fun _ _ _ => [] : Quick V B)) r) v s).older = (Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HA := by unfold kept; rw [ite_eq_right h0]; rfl
      -- a new lock that binds is against none that the node has
      have hF : ∀ N ∈ (Today.locks count committee k c).writes s (fun i _ => r.notes v i) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HA), s + 2 ≤ N.last → N.backTo F = N := by
        intro N hN hl
        have : F N.block := by
          rintro E ((hE | hE) | hE)
          · rw [e3] at hE
            rcases hN with ⟨-, hr, -⟩ | ⟨-, -, -, hf⟩
            · obtain ⟨M, hM, rfl⟩ := hE
              obtain ⟨M', hM', h3, h4⟩ := count_older M hM
              obtain ⟨h0', j, hj, ⟨w, hw, _⟩ | ⟨H, N', hN', h5, h6, h7⟩⟩ := (stock_own s).1 M' hM'
              · exact (List.not_mem_nil hw).elim
              obtain ⟨R, hR, h8⟩ := sound.rests _ _ _ N' hN' h7
              have h9 := sound.last _ _ _ N' hN'
              obtain ⟨R', hR', h10⟩ := hr.2 j hj.le (by omega)
              obtain rfl := Option.some.inj (hR.symm.trans hR')
              exact ht _ _ _ h10 ((((low.2 _ _ _).1.trans h3).trans h5).trans h8)
            · exact hf.1.2 E hE
          · rw [e1] at hE; exact hE.elim
          · rw [e2] at hE; exact hE.elim
        exact congrArg (fun X => ({ N with block := X } : Lock B)) (highestUpTo_eq this)
      have eB : (Locks.within Φ (Today.locks (B := B) count committee k c)).held v (r.diary twoProposals v) (s + 1) = {L ∈ (Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' (HB ∪ (Locks.within Φ (Today.locks (B := B) count committee k c)).writes s (fun i _ => r.notes v i) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HB)) | s + 2 ≤ L.last} := by
        change {L ∈ (if r.result v s = Option.none then _ else _) | _} = _
        rw [ite_eq_right h0]
        rfl
      have eW : (Locks.within Φ (Today.locks (B := B) count committee k c)).writes s (fun i _ => r.notes v i) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HA) = (Locks.within Φ (Today.locks (B := B) count committee k c)).writes s (fun i _ => r.notes v i) ((Locks.within Φ (Today.locks (B := B) count committee k c)).trims v s '' HB) := h2.writes s _
      rw [eB, e3, ← eW]
      constructor
      · rintro L ⟨hL | hL, hl⟩
        · exact ⟨Set.image_mono Set.subset_union_left (h2.1 hL), hl⟩
        · obtain ⟨_, ⟨⟨N, hN, rfl⟩, -⟩, rfl⟩ := hL
          have h5 := hF N hN hl
          refine ⟨⟨N, Or.inr hN, ?_⟩, hl⟩
          rw [h5]
          rfl
      · rintro L ⟨⟨N, hN | hN, rfl⟩, hl⟩
        · exact (h2.2 _ ⟨N, hN, rfl⟩).imp_left fun h => ⟨Or.inl h, hl⟩
        · by_cases hb : N.block = ⊥
          · refine Or.inr ⟨le_bot_iff.1 ((low.2 _ _ _).1.trans hb.le), fun hk => ?_⟩
            have hk := trims_kind N hk
            rcases hN with ⟨h, -⟩ | ⟨-, h, -⟩
            · rw [h] at hk; exact absurd hk (by decide)
            · exact h hb
          · have h5 := hF N hN hl
            exact Or.inl ⟨Or.inr ⟨N, ⟨⟨N, hN, h5⟩, hb⟩, rfl⟩, hl⟩
end

theorem noneIsToday : NoneIsToday := by
  classical
  intro V B _ _ _ k c committee rank r Φ dom ht P P' v s
  obtain ⟨h0, h⟩ := held_same (k := k) (c := c) (committee := committee) (Φ := Φ) (r := r) ht v s
  have low := Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)
  set S₀ := Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c) (fun _ _ _ => []) twoProposals r v s with hS
  have hn : S₀.new = ∅ := stock_new v s
  refine ⟨?_, fun hv => ?_, fun S => ?_⟩
  · change Lock.block '' (S₀.older ∪ S₀.recent ∪ S₀.new) \ {⊥} = _
    rw [h0, hn, Set.union_empty, Set.union_empty]
    exact h.blocks
  · have e1 : (atCount k c committee Φ (fun _ _ _ => []) r v s).recent = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨N, hN, _⟩ := count_recent L hL; let ⟨_, hw, _⟩ := (stock_own s).2 N hN; List.not_mem_nil hw
    have e2 : (atCount k c committee Φ (fun _ _ _ => []) r v s).new = ∅ := Set.eq_empty_iff_forall_notMem.2 fun L hL => let ⟨_, hw, _⟩ := count_new L hL; List.not_mem_nil hw
    set A := atCount k c committee Φ (fun _ _ _ => []) r v s
    have h1 : Same A.older (((Today.locks count committee k c).within Φ).moved v s (r.used twoProposals v s) (((Today.locks count committee k c).within Φ).held v (r.diary twoProposals v) s)) := by
      rw [show A.older = _ from count_next]
      change Same (if v ∈ r.up s 5 then _ else _) _
      rw [ite_eq_left hv]
      exact h.image (fun L => (low.1 _ _ _ _).1) moves_kind
    have h2 := h1.image (g := ((Today.locks count committee k c).within Φ).trims v s) (fun L => (low.2 _ _ _).1) trims_kind
    refine Eq.trans ?_ h2.blocks
    change Lock.block '' ((Φ v (4 * s + 6)).store A.older ∪ (Φ v (4 * s + 6)).store A.recent ∪ (Φ v (4 * s + 6)).store A.new) \ {⊥} = _
    rw [e1, e2]
    unfold Limits.store
    rw [Set.image_empty, Set.union_empty, Set.union_empty]
    rfl
  · have h1 := h.image (g := ((Today.locks count committee k c).within Φ).moves v s S) (fun L => (low.1 _ _ _ _).1) moves_kind
    refine Eq.trans ?_ h1.blocks
    have e : (if S.time = 4 * s + 5 then Quick.ready (Fresh.fast k c) (fun _ _ _ => []) v s S₀ else S₀) = S₀ := by split <;> rfl
    change Lock.block '' ((if S.time = 4 * s + 5 then Quick.ready (Fresh.fast k c) (fun _ _ _ => []) v s S₀ else S₀).voted (Today.locks count committee k c) Φ v s S).all \ {⊥} = _
    rw [e]
    change Lock.block '' (_ ∪ (Φ v S.time).store S₀.recent ∪ (Φ v S.time).store S₀.new) \ {⊥} = _
    rw [h0, hn]
    unfold Limits.store
    rw [Set.image_empty, Set.union_empty, Set.union_empty]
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
