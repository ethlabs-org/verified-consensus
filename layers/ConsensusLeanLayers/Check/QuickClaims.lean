module
public import ConsensusLeanLayers.Check.QuickOutage
public import ConsensusLeanLayers.Check.QuickWalk

public section

/-! # Optimistic confirmation: there is always a head, and all claims together

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}

/-- All locks are on one chain. -/
@[expose] def One (S : Stock B) : Prop := ∀ L ∈ S.all, ∀ M ∈ S.all, OneChain L.block M.block

omit [Finite V] in
theorem One.down (ht : Tree B) {S T : Stock B} (h : One S) (hT : ∀ L ∈ T.all, ∃ M ∈ S.all, L.block ≤ M.block) : One T := fun L hL M hM =>
  let ⟨L', hL', h1⟩ := hT L hL
  let ⟨M', hM', h2⟩ := hT M hM
  one_down ht (h L' hL' M' hM') h1 h2
omit [Finite V] in
theorem all_of {S T : Stock B} (h1 : ∀ L ∈ T.older, ∃ M ∈ S.older, L.block ≤ M.block) (h2 : ∀ L ∈ T.recent, ∃ M ∈ S.recent, L.block ≤ M.block) (h3 : ∀ L ∈ T.new, ∃ M ∈ S.new, L.block ≤ M.block) :
    ∀ L ∈ T.all, ∃ M ∈ S.all, L.block ≤ M.block := by
  rintro L ((hL | hL) | hL)
  · exact let ⟨M, hM, h⟩ := h1 L hL; ⟨M, Or.inl (Or.inl hM), h⟩
  · exact let ⟨M, hM, h⟩ := h2 L hL; ⟨M, Or.inl (Or.inr hM), h⟩
  · exact let ⟨M, hM, h⟩ := h3 L hL; ⟨M, Or.inr hM, h⟩
omit [Finite V] in
theorem stored_below {S : Stock B} {l : Limits B} : ∀ L ∈ (S.stored l).all, ∃ M ∈ S.all, L.block ≤ M.block :=
  all_of (fun _ h => let ⟨M, h1, h2, _⟩ := store_from h; ⟨M, h1, h2⟩) (fun _ h => let ⟨M, h1, h2, _⟩ := store_from h; ⟨M, h1, h2⟩) fun _ h => let ⟨M, h1, h2, _⟩ := store_from h; ⟨M, h1, h2⟩

omit [Finite V] in
theorem One.writes (ht : Tree B) {size : Nat → Set V → Nat} {e : Fresh B} {s : Nat} : ∀ {ws : List (Write V B)} {S : Stock B}, One S → S.AllowsAll size committee e s ws → One (ws.foldl (Stock.write e s) S)
  | [], _, h, _ => h
  | w :: ws, S, h, ⟨h1, h2⟩ => by
    refine One.writes ht (ws := ws) (S := S.write e s w) ?_ h2
    have h3 := h.down ht (stored_below (l := w.limits))
    -- the new lock is on one chain with the others
    have new : ∀ L ∈ (S.write e s w).all, L ∈ (S.stored w.limits).all ∨ L.block ≤ w.block := by
      rintro L ((hL | hL) | hL | hL)
      · exact Or.inl (Or.inl (Or.inl hL))
      · exact Or.inl (Or.inl (Or.inr hL))
      · exact Or.inl (Or.inr hL)
      · obtain ⟨_, rfl, h4, -⟩ := put_from hL
        exact Or.inr h4
    intro L hL M hM
    rcases new L hL with hL | hL <;> rcases new M hM with hM | hM
    · exact h3 L hL M hM
    · exact (one_down ht (h1.2.2 L hL) hM le_rfl).symm
    · exact one_down ht (h1.2.2 M hM) hL le_rfl
    · exact ht _ _ _ hL hM

theorem voted_below {S : Stock B} {v : V} {s : Nat} {L' : Look V B} : ∀ L ∈ (S.voted (Today.locks count committee k c) Φ v s L').all, ∃ M ∈ S.all, L.block ≤ M.block :=
  all_of (by rintro _ ⟨M, hM, rfl⟩; exact ⟨M, hM, ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := Φ)).1 _ _ _ _).1⟩)
    (fun _ h => let ⟨M, h1, h2, _⟩ := store_from h; ⟨M, h1, h2⟩) fun _ h => let ⟨M, h1, h2, _⟩ := store_from h; ⟨M, h1, h2⟩

namespace Given
variable {lo : Nat} (G : Given k c committee way Φ dom q r lo)
include G

theorem ready_one {v s} (h : One ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s)) : One (q.ready (Fresh.fast k c way.moved) v s ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s)) := h.writes G.chain.tree (G.rule.may v s).1
theorem after_one {v s} (h : One ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s)) : One ((Quick.after (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s)) := by
  classical
  change One (if v ∈ r.up s 5 then _ else _)
  split
  · exact (G.ready_one h).down G.chain.tree voted_below
  · exact G.ready_one h

/-- **The locks of a node are on one chain**, in any run. -/
theorem stock_one (v : V) : ∀ s, One ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s) := by
  intro s
  have ht := G.chain.tree
  induction s with
  | zero => rintro L ((hL | hL) | hL) <;> exact hL.elim
  | succ s ih =>
    have h1 : One (atCountBy way.ballot way.moved k c committee Φ q r v s) := (G.after_one ih).writes ht (G.rule.may v s).2
    have h2 : One (keptBy way.ballot way.moved k c committee Φ q r v s) := by
      unfold keptBy
      split
      · exact h1
      · exact h1.down ht stored_below
    -- a lock after the count is one of these, or a new one that is against none of them
    have cases' : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v (s + 1)).all, L ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all ∨ ∃ R N, r.result v s = some R ∧ L.block ≤ N ∧ N ≤ R ∧ ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all, OneChain N M.block := by
      obtain ⟨s1, s2⟩ := stock_succ (k := k) (c := c) (committee := committee) (Φ := Φ) (q := q) (r := r) (v := v) (s := s)
      rintro L ((hL | hL) | hL)
      · obtain ⟨hl, hL | ⟨N, hN, h3, h4⟩⟩ := s1 L hL
        · exact Or.inl (Or.inl hL)
        · obtain ⟨R, hR, h5⟩ := (Today.today_sound (Φ := Φ)).rests _ _ _ N hN (by omega)
          exact Or.inr ⟨R, _, hR, h3, (highestUpTo_le _ _).trans h5, highestUpTo_stays (stays := fun X => ∀ M ∈ (keptBy way.ballot way.moved k c committee Φ q r v s).all, OneChain X M.block) (fun _ _ => Or.inl bot_le) N.block⟩
      · exact Or.inl (Or.inr (s2 L hL).2)
      · exact hL.elim
    intro L hL M hM
    rcases cases' L hL with hL | ⟨R, N, hR, a, a', a''⟩ <;> rcases cases' M hM with hM | ⟨R', N', hR', b, b', b''⟩
    · exact h2 L hL M hM
    · exact (one_down ht (b'' L hL) b le_rfl).symm
    · exact one_down ht (a'' M hM) a le_rfl
    · obtain rfl := Option.some.inj (hR.symm.trans hR')
      exact ht _ _ _ (a.trans a') (b.trans b')

/-- And so are those that bind a vote, whatever votes the node uses. -/
theorem binds_one (v : V) (s : Nat) (S : Look V B) : ∀ X ∈ (wider k c committee way Φ dom q).binds r v s S, ∀ Y ∈ (wider k c committee way Φ dom q).binds r v s S, OneChain X Y := by
  classical
  have h : One ((if S.time = 4 * s + 5 then q.ready (Fresh.fast k c way.moved) v s ((Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s) else (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r) v s).voted (Today.locks count committee k c) Φ v s S) := by
    refine One.down G.chain.tree ?_ voted_below
    split
    · exact G.ready_one (G.stock_one v s)
    · exact G.stock_one v s
  rintro _ ⟨L, hL, rfl⟩ _ ⟨M, hM, rfl⟩
  exact h L hL M hM

theorem binds_finite (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) (v : V) (s : Nat) (S : Look V B) : ((wider k c committee way Φ dom q).binds r v s S).Finite := by
  have h1 : ∀ j, {X | Fixed q r j X}.Finite := fun j => by
    have h2 : {X | r.Found j X}.Finite := by
      refine (Set.finite_iUnion (f := fun u : V => {X | ∃ R, r.result u j = some R ∧ X ≤ R}) fun u => ?_).subset fun X ⟨u, hu⟩ => Set.mem_iUnion.2 ⟨u, hu⟩
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine (h2.union (Set.finite_iUnion fun u : V => G.knows.finite u (4 * j + 2))).subset fun X hX => hX.imp id fun hX => ?_
    obtain ⟨n, rfl⟩ := G.start hX
    obtain ⟨u, w, hw, h⟩ := hX
    have h3 := (quick_allowed G.rule w hw).2
    obtain ⟨x, Y, hY, hLY⟩ : (backers w.votes w.block).Nonempty := by
      by_contra hn
      unfold ThreeQuarters at h3
      rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
      have h4 : 3 * (committee (n + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
      have := G.peopled (n + 1)
      rw [Set.ncard_empty] at h4
      omega
    exact Set.mem_iUnion.2 ⟨u, G.knows.below u _ Y (G.blocks u n w hw _ hY) X (h.trans hLY)⟩
  refine ((Set.finite_Iio (s + 2)).biUnion fun j _ => h1 j).subset fun X hX => ?_
  rcases way_binds_from hX with ⟨Y, hY, h⟩ | ⟨-, E, hE, h⟩
  · have down : ∀ {j}, Fixed q r j Y → Fixed q r j X := fun hY => hY.imp (fun ⟨u, R, h1, h2⟩ => ⟨u, R, h1, h.trans h2⟩) fun ⟨u, L, h1, h2⟩ => ⟨u, L, h1, h.trans h2⟩
    rcases way_holds_fixed hY with ⟨j, hj, h1⟩ | h1 | ⟨-, h1⟩
    · exact Set.mem_biUnion (Set.mem_Iio.2 (by omega)) (down h1)
    · exact Set.mem_biUnion (Set.mem_Iio.2 (by omega)) (down (Or.inr h1))
    · exact Set.mem_biUnion (Set.mem_Iio.2 (Nat.lt_succ_self (s + 1))) (down (Or.inr h1))
  · exact Set.mem_biUnion (Set.mem_Iio.2 (Nat.lt_succ_self (s + 1))) (Or.inr (quickly_of (Or.inl rfl) hE h))

/-- They fit the limits. -/
theorem binds_fit (v : V) (s : Nat) (S : Look V B) : ∀ X ∈ (wider k c committee way Φ dom q).binds r v s S, (Φ v S.time).Fits X := by
  rintro _ ⟨_, (⟨L, -, rfl⟩ | hL) | hL, rfl⟩
  · exact pull_fits
  · exact store_fits hL
  · exact store_fits hL
end Given
end

/-- **A lock on `T` from an earlier slot**, or a block above `T` that somebody confirmed early there. -/
@[expose] def Older {V B : Type} [PartialOrder B] (P : Parts V B) (r : Run V B) (s : Nat) (T : B) : Prop := ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X

/-- What a node holds until the start of slot `s` is from an earlier slot. -/
theorem locked_older {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B} {s t : Nat} {u : V} {T : B} (ht : t ≤ 4 * s) :
    q.locked (level k c committee way Φ dom q) r u t T → Older (wider k c committee way Φ dom q) r s T := by
  rintro (⟨h2, X, hX, h3⟩ | ⟨h2, w, hw, h3⟩)
  · exact ⟨u, _, by omega, X, Or.inl hX, h3⟩
  · exact ⟨u, _, by omega, _, Or.inr (Or.inl ⟨w, hw, rfl⟩), h3⟩

/-- What a node could sign with before the start of slot `s` is from an earlier slot. Before the count in this slot it can also be what somebody confirmed early in it. -/
theorem level_old {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B} {s t : Nat} {T : B} :
    let P := wider k c committee way Φ dom q
    Old (q.signs (level k c committee way Φ dom q) r) t T → (t ≤ 4 * s → Older P r s T) ∧ (t ≤ 4 * s + 2 → Older P r s T ∨ ∃ u, ∃ w ∈ q.all u s, T ≤ w.block) := by
  rintro P ⟨t', h1, u, (⟨h2, X, hX, h3⟩ | ⟨h2, w, hw, h3⟩) | ⟨h2, w, hw, h3⟩⟩
  · exact ⟨fun h => ⟨u, _, by omega, X, Or.inl hX, h3⟩, fun h => Or.inl ⟨u, _, by omega, X, Or.inl hX, h3⟩⟩
  all_goals
    refine ⟨fun h => ⟨u, _, by omega, _, Or.inr (Or.inl ⟨w, hw, rfl⟩), h3⟩, fun h => ?_⟩
    rcases Nat.lt_or_ge (t' / 4) s with h4 | h4
    · exact Or.inl ⟨u, _, by omega, _, Or.inr (Or.inl ⟨w, hw, rfl⟩), h3⟩
  · rw [show (t' - 1) / 4 = s by omega] at hw
    exact Or.inr ⟨u, w, hw, h3⟩
  · rw [show t' / 4 = s by omega] at hw
    exact Or.inr ⟨u, w, hw, h3⟩

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B} {q : Quick V B} {r : Run V B}
  {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V}

/-- **What finality and the rules give**, for any way: all that the proofs start from, and that a finalized block rests on a lock that is older by one vote. -/
theorem given_of (chain : r.Follows (level k c committee way (fun v t => (K v t).limits f) dom q)) (rule : q.Allowed (Today.locks count committee k c) (fun v t => (K v t).limits f) (Fresh.fast k c way.moved) count committee way.ballot r)
    (timed : Timed committee (level k c committee way (fun v t => (K v t).limits f) dom q) q r f justified K honest) (fin : f.Rules (twoThirds V B)) (tied : Tied f justified K (q.signs (level k c committee way (fun v t => (K v t).limits f) dom q) r) r honest)
    (enough : 3 * honestᶜ.ncard < 2 * Nat.card V) (hd : Domain r dom) {lo : Nat} (peopled : ∀ s, 0 < (committee s).ncard) (few : Today.FewOthers committee r lo) :
    Given k c committee way (fun v t => (K v t).limits f) dom q r lo ∧
      ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ Older (wider k c committee way (fun v t => (K v t).limits f) dom q) r s T := by
  set Φ := fun v t => (K v t).limits f
  set P := wider k c committee way Φ dom q
  set P₀ := level k c committee way Φ dom q
  have hP : r.Follows P := level_follows chain
  have hk := tied.knows
  have ht := hP.tree
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (tied.same v t ▸ hW.1) _ hC
  have down : ∀ w t (T T' : B), T ≤ T' → q.signs P₀ r w t T' → q.signs P₀ r w t T := fun _ _ _ _ => signs_down
  obtain ⟨l0, l1, -⟩ := lawAt fin tied enough down hP.stores
  -- what was locked or a root until the start of a slot is older
  have older : ∀ {s t w T}, t ≤ 4 * s → q.locked P₀ r w t T ∨ T ≤ (K w t).root → T = ⊥ ∨ Older P r s T := fun {s t w T} ht h =>
    h.elim (fun h => Or.inr (locked_older ht h)) fun h => (l1 w t).imp (fun e => le_bot_iff.1 (h.trans e.le)) fun ⟨i, h4, u, h5⟩ => (level_old ⟨i, h4, u, down _ _ _ _ h h5⟩).1 ht
  -- a finalized block rests on what is older by one vote, since it was justified first. In a slot whose others are not few, what somebody confirmed early in it counts with the slot before
  have final : ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ Older P r s T := by
    intro v s t hts b hb h T hF
    obtain ⟨u, hu, hv⟩ := honest_in (fin.finalize b h T hF).2.2.2.2 enough
    obtain ⟨t', h1, b', hq, hs⟩ := timed.finalizes v t b hb h T u hu hv
    obtain ⟨x, hx, hv'⟩ := honest_in hq enough
    obtain ⟨t'', h2, w, h3⟩ := hs x hx hv'
    rcases h2 with h2 | ⟨rfl, i, rfl, hw⟩
    · exact older (by omega) h3
    rcases Nat.lt_or_ge i s with hi | hi
    · exact older (by omega) h3
    obtain rfl : i = s := by omega
    have old : T = ⊥ ∨ Old (q.signs P₀ r) (4 * i + 2) T := h3.elim (fun h => Or.inr ⟨_, Nat.lt_succ_self _, w, Or.inl h⟩) fun h =>
      (l1 w _).imp (fun e => le_bot_iff.1 (h.trans e.le)) fun ⟨j, h4, u, h5⟩ => ⟨j, by omega, u, down _ _ _ _ h h5⟩
    refine old.imp_right fun h => ((level_old h).2 le_rfl).elim id fun ⟨u, x, hx, hT⟩ => ?_
    cases i with
    | zero => unfold Quick.all at hx; rw [rule.start, rule.start] at hx; exact (List.not_mem_nil hx).elim
    | succ n => exact ⟨u, n, Nat.lt_succ_self n, _, Or.inr (Or.inr ⟨hw, x, hx, rfl⟩), hT⟩
  have root : ∀ v s t, t ≤ 4 * s + 2 → (K v t).root = ⊥ ∨ Older P r s (K v t).root := fun v s t hts => (tied.root v t).elim Or.inl fun ⟨b, hb, h, hF⟩ => final v s t hts b hb h _ hF
  -- so is what was signed on the chains that a voter knows when it votes
  have first : ∀ v s t, ToVote r v s t → ∀ b ∈ r.has v t, ∀ p, f.Decided justified (twoThirds V B) b p → p.2 = ⊥ ∨ Older P r s p.2 := by
    rintro v s t (hts | ⟨hts, hv⟩) b hb p hq
    · exact (l0 v t b p hb hq).imp_right fun h => (level_old h).1 hts
    · obtain ⟨u, hu, hx⟩ := honest_in hq.2.1 enough
      obtain ⟨t', h1, w, h2⟩ := timed.first s v hv b (hP.stores v _ _ hts hb) p.1 p.2 u hu hx
      exact older h1 h2
  have second : ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ p, f.Decided justified (twoThirds V B) b p → p.2 = ⊥ ∨ Older P r s p.2 ∨ ∃ u, ∃ w ∈ q.all u s, p.2 ≤ w.block :=
    fun v s t hts b hb p hq => (l0 v t b p hb hq).imp_right fun h => (level_old h).2 hts
  have one : ∀ {s C}, r.Uncontested P s C → ∀ T, Older P r s T → OneChain C T := fun hu T ⟨u, i, hi, X, hX, h1⟩ => one_down ht (hu u i hi X hX) le_rfl h1
  have both : ∀ {s C}, r.Uncontested P s C → (∀ u, ∀ w ∈ q.all u s, OneChain C w.block) → ∀ T, (Older P r s T ∨ ∃ u, ∃ w ∈ q.all u s, T ≤ w.block) → OneChain C T := fun hu hq T hT =>
    hT.elim (one hu T) fun ⟨u, w, hw, h1⟩ => one_down ht (hq u w hw) le_rfl h1
  have same := tied.same
  have kfin : ∀ v t, (K v t).chains.Finite := fun v t => same v t ▸ hk.finite v t
  have kbelow : ∀ v t, ∀ b ∈ (K v t).chains, ∀ a ≤ b, a ∈ (K v t).chains := fun v t b hb a ha => same v t ▸ hk.below v t b (same v t ▸ hb) a ha
  have kpair : ∀ v t p, (K v t).justified = some p → ∃ b ∈ (K v t).chains, justified b = some p := fun v t p hp => same v t ▸ tied.pair v t p hp
  have law : UntilVote Φ P r := by
    refine ⟨fun v s => root v s _ le_rfl, fun v s t hts i hi C hC hu D hD hCD hlocks => ?_, fun v s t hts C hC hv => ?_⟩
    · exact fitsKnown fin tied.grows tied.justifies (kfin v t) (kbelow v t) (root v s t (by have := hts.le; omega)) (kpair v t) (fun b hb => first v s t hts b (same v t ▸ hb)) (known_low fin tied hP.stores hi hC) (one hu) hCD
        fun T ⟨u, i, hi, X, hX, h1⟩ hr => hD X (hlocks u i hi X hX (hr.trans h1)) T h1
    · exact stopKnown fin tied.grows tied.justifies (root v s t (by have := hts.le; omega)) (kpair v t) (fun b hb => first v s t hts b (same v t ▸ hb)) (same v t ▸ hC : C ∈ (K v t).chains) fun T ⟨u, i, hi, X, hX, h1⟩ => h1.trans (hv u i hi X hX)
  have late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested P s C → (∀ u, ∀ w ∈ q.all u s, OneChain C w.block) → (Φ v t).Fits C := by
    intro v s t hts i hi C hC hu hq
    have := fitsKnown fin tied.grows tied.justifies (kfin v t) (kbelow v t) ((root v s t hts).imp_right Or.inl) (kpair v t) (fun b hb => second v s t hts b (same v t ▸ hb)) (known_low fin tied hP.stores hi (Or.inl hC)) (both hu hq)
      (D := Set.univ) trivial fun _ _ _ => trivial
    rwa [inside_univ] at this
  -- what a node knows at a write rules out no more than what it knows at full delays
  have atWrite : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v (s + 1) d, ∀ C, C ∈ r.has v (4 * (s + 1)) → ∀ S : B → Prop, (∀ T, Older P r (s + 1) T → S T) →
      (∀ b ∈ r.has v (4 * (s + 1) + d), ∀ p, f.Decided justified (twoThirds V B) b p → p.2 = ⊥ ∨ S p.2) → (∀ T, S T → OneChain C T) → w.limits.Fits C := by
    intro v s d hd w hw C hC S hS signed one
    obtain ⟨N, hN, e, -⟩ := timed.moments v (s + 1) d hd w hw
    have := fitsKnown fin tied.grows tied.justifies ((hk.finite v _).subset hN.blocks.2) hN.below (hN.root.elim Or.inl fun ⟨b, hb, h, hF⟩ => (final v (s + 1) _ (by omega) b (hN.blocks.2 hb) h _ hF).imp_right (hS _))
      hN.pair (fun b hb => signed b (hN.blocks.2 hb)) (hN.blocks.1 hC) one (D := Set.univ) trivial fun _ _ _ => trivial
    rw [inside_univ] at this
    exact e ▸ this
  refine ⟨?_, final⟩
  refine ⟨hP, rule, peopled, few, hd, hk, hf, law, late, fun v s w hw C hC hu hq => ?_, fun v s w hw C hC hu hsp => ?_, fun v s w hw x hx => ?_⟩
  · exact atWrite v s 2 (Or.inr rfl) w hw C hC _ (fun _ => Or.inl) (second v (s + 1) _ le_rfl) (both hu hq)
  · rcases hsp with hv | hq
    · exact atWrite v s 1 (Or.inl rfl) w hw C hC _ (fun _ => id) (first v (s + 1) _ (Or.inr ⟨le_rfl, hv⟩)) (one hu)
    · exact atWrite v s 1 (Or.inl rfl) w hw C hC _ (fun _ => Or.inl) (second v (s + 1) _ (by omega)) (both hu hq)
  · obtain ⟨d, hd, hw⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ q v (s + 1) d := (List.mem_append.1 hw).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
    obtain ⟨N, hN, -, e⟩ := timed.moments v (s + 1) d hd w hw
    rw [e] at hx
    exact hP.stores v _ _ (by omega) (hN.blocks.2 hx.2.1)

/-- **Finality stays on the confirmed chain**, for any way. -/
theorem Given.final [way.Works k c committee (fun v t => (K v t).limits f) dom q r] (G : Given k c committee way (fun v t => (K v t).limits f) dom q r)
    (rests : ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ Older (wider k c committee way (fun v t => (K v t).limits f) dom q) r s T) :
    FinalStays f (level k c committee way (fun v t => (K v t).limits f) dom q) r k (q.outcome (wider k c committee way (fun v t => (K v t).limits f) dom q) r) := by
  intro m e v s C O hsm hX n hn u t ht b hb p hF
  obtain ⟨-, thr, -⟩ := G.outage O hsm hX
  rcases rests u (n + 2) t (by omega) b hb p.1 p.2 hF with h0 | ⟨u, i, hi, X, hX, h1⟩
  · exact Or.inr (h0.le.trans bot_le)
  · exact one_down G.chain.tree ((thr (n + 2) fun i a b => hn i a (by omega)).fit i hi u X hX) le_rfl h1
end

/-- The limits of all nodes. -/
abbrev lim {V B : Type} [PartialOrder B] (f : Record V B) (K : V → Nat → Known B) : V → Nat → Limits B := fun v t => (K v t).limits f

/-- The same for the walk of today, with few others from slot `lo` on. -/
theorem given_from {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}
    (hr : Runs k c committee rank r f justified K honest q) {lo : Nat} (peopled : ∀ s, 0 < (committee s).ncard) (few : Today.FewOthers committee r lo) : Given k c committee rank (lim f K) r.domain q r lo :=
  (given_of (committee := committee) (way := Way.walk rank) (dom := r.domain) (k := k) (c := c) (q := q) (K := K) (f := f) hr.chain hr.quick.toAllowed hr.toTimed hr.finality hr.tied hr.enough (domains V B _ r hr.chain hr.tied.knows).1 peopled few).1
theorem given {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}
    (hr : Runs k c committee rank r f justified K honest q) (few : Today.FewOthers committee r) : Given k c committee rank (lim f K) r.domain q r :=
  given_from hr (fun s => (Nat.zero_le _).trans_lt (few s (Nat.zero_le s))) few

/-- **All claims of optimistic confirmation hold.** -/
theorem claims {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : Claims V B k c := by
  intro committee rank r f justified K honest q P₀ o hr few
  have hk := hr.tied.knows
  obtain ⟨G, rests⟩ := given_of (committee := committee) (way := Way.walk rank) (dom := r.domain) (k := k) (c := c) (q := q) (K := K) (f := f) hr.chain hr.quick.toAllowed hr.toTimed hr.finality hr.tied hr.enough (domains V B _ r hr.chain hk).1 (lo := 0) (fun s => (Nat.zero_le _).trans_lt (few s (Nat.zero_le s))) few
  obtain ⟨s1, s2⟩ := G.safe
  obtain ⟨o1, o2⟩ := G.survives
  exact ⟨limitsWork.finish (size := fun _ _ _ => count) hr.ranks (fun _ _ _ _ => rfl) (fun _ => trivial) G.finite (rootInReach V B f justified K _ r honest hr.finality hr.tied) G.binds_fit (fun _ => G.binds_one) G.binds_finite (fun _ _ => id)
    s1 G.live (fun _ => o1) fun _ => G.final rests, s2, G.quick_live hr.quick, o2⟩

end Consensus.Layers.Optimistic
end
