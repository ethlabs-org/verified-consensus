module
public import ConsensusLeanTest.Layers.Check.TodayCalls

@[expose] public section

/-! # A check of the step from nodes: what a node reads, and its locks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run P}

/-! ### When a node is read -/

/-- What holds at the start and stays true with each call and act, holds always. -/
theorem always {M : Nat → State P → Prop} (v : V) (zero : M 0 .fresh) (next : ∀ t n, M t n → M (t + 1) n)
    (call : ∀ t n c, M (t + 1) n → M (t + 1) (n.take (t + 1) c)) (act : ∀ t n, M t n → M t (n.act t)) :
    ∀ t, M t (r.state v t) ∧ ∀ i, M (t + 1) (r.within v t i) := by
  have step : ∀ t, M t (r.state v t) → ∀ i, M (t + 1) (r.within v t i) := fun t h i => by
    induction i with
    | zero => exact next t _ h
    | succ i ih =>
      rcases Nat.lt_or_ge i (len r v t) with hi | hi
      · obtain ⟨c, -, -, e⟩ := within_succ hi
        rw [e]; exact call t _ c ih
      · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih
  intro t
  induction t with
  | zero => exact ⟨zero, step 0 zero⟩
  | succ t ih =>
    have h : M (t + 1) (r.state v (t + 1)) := by
      rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [act _ _ (ih.2 _), ih.2 _]
    exact ⟨h, step _ h⟩

/-- A node votes in slot `s + 1` in step `4 * s + 5` at the earliest. -/
theorem voted_late (v : V) (s : Nat) (t : Nat) : ((r.state v t).voted = s + 1 → 4 * s + 5 ≤ t) ∧ ∀ i, (r.within v t i).voted = s + 1 → 4 * s + 5 ≤ t + 1 := by
  refine always (M := fun t n => n.voted = s + 1 → 4 * s + 5 ≤ t) v (fun h => by cases h) (fun t n h h' => (h h').trans (Nat.le_succ t)) (fun t n c h => ?_) (fun t n h => ?_) t
  · have g : (got (t + 1) n c).voted = s + 1 → 4 * s + 5 ≤ t + 1 := by
      by_cases hc : c = .restart
      · subst hc; exact fun h => by cases h
      · rw [(got_same (t + 1) n hc).1]; exact h
    rcases take_cases (t + 1) n c with e | ⟨-, s', hg, e⟩ <;> rw [e]
    · exact g
    · intro (h' : s' + 1 = s + 1)
      have := hg.time; omega
  · rcases act_cases n t with ⟨e, -⟩ | ⟨-, s', ht, -, e⟩ | ⟨-, s', -, e⟩ <;> rw [e]
    · exact h
    · intro (h' : s' + 1 = s + 1); omega
    · exact h

theorem at_vote (v : V) (s : Nat) : r.at v (4 * s + 5) = r.voting v s := by
  unfold Run.at
  rw [ite_eq_left (by omega), show (4 * s + 5) / 4 - 1 = s by omega]
theorem at_id {v : V} {t : Nat} (h : t % 4 ≠ 1) : r.at v t = r.state v t := ite_eq_right fun h' => h h'.1

/-- Two cases: the node votes early, or it votes in time. -/
theorem voting_cases (v : V) (s : Nat) : (∃ i < len r v (4 * s + 4), (∀ j ≤ i, (r.within v (4 * s + 4) j).voted ≠ s + 1) ∧ (r.within v (4 * s + 4) (i + 1)).voted = s + 1 ∧
      r.voting v s = r.within v (4 * s + 4) (i + 1) ∧ v ∈ r.early (s + 1)) ∨
    (∀ j, (r.within v (4 * s + 4) j).voted ≠ s + 1) ∧ r.voting v s = r.state v (4 * s + 5) ∧ v ∉ r.early (s + 1) := by
  classical
  by_cases h : ∃ i, (r.within v (4 * s + 4) i).voted = s + 1
  · refine Or.inl ?_
    have h1 := Nat.find_spec h
    have h2 := fun j (hj : j < Nat.find h) => Nat.find_min h hj
    have h3 : r.voting v s = r.within v (4 * s + 4) (Nat.find h) := dite_eq_left h
    obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at h1
      have := (voted_late (r := r) v s (4 * s + 4)).1 h1
      omega
    rw [hi] at h1 h2 h3
    refine ⟨i, ?_, fun j hj => h2 j (by omega), h1, h3, h⟩
    by_contra hn
    refine h2 i (Nat.lt_succ_self i) ?_
    rw [within_len (not_lt.1 hn), ← within_len (r := r) (v := v) (t := 4 * s + 4) (i := i + 1) (by omega)]; exact h1
  · exact Or.inr ⟨fun j hj => h ⟨j, hj⟩, dite_eq_right h, h⟩

/-- **Going early.** Until then the node took calls without a restart. It was up since the slot
before began. -/
theorem early_ok (h : r.Follows) {v : V} {s i : Nat} (hi : i < len r v (4 * s + 4)) (h1 : ∀ j ≤ i, (r.within v (4 * s + 4) j).voted ≠ s + 1) (h2 : (r.within v (4 * s + 4) (i + 1)).voted = s + 1) :
    v ∈ r.upTo s 4 ∧ (∀ l < i + 1, (r.step v (4 * s + 4))[l]? ≠ some .restart) ∧ ∃ c ≠ .restart, let m := got (4 * s + 5) (r.within v (4 * s + 4) i) c
      Goes m (4 * s + 5) s ∧ r.within v (4 * s + 4) (i + 1) = m.settle s := by
  obtain ⟨c, hc, ec, e⟩ := within_succ hi
  rw [e] at h2 ⊢
  rcases take_cases (4 * s + 4 + 1) (r.within v (4 * s + 4) i) c with e' | ⟨hc', s', hg, e'⟩ <;> rw [e'] at h2 ⊢
  · by_cases hr : c = .restart
    · subst hr; cases h2
    · exact absurd ((got_same _ _ hr).1.symm.trans h2) (h1 i le_rfl)
  obtain rfl : s' = s := by have := hg.time; omega
  have hs := hg.joined.2
  rw [(got_same _ _ hc').2.1, show 4 * ((4 * s' + 4 + 1) / 4 - 1) = 4 * s' by omega] at hs
  have nr : ∀ l < i, (r.step v (4 * s' + 4))[l]? ≠ some .restart := fun l hl hl' => by
    have := restarted (r := r) ⟨l, hl, hl'⟩; omega
  have nr' : ∀ l < i + 1, (r.step v (4 * s' + 4))[l]? ≠ some .restart := fun l hl hl' => by
    rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | hl
    · rw [hl'] at ec; exact hc' (Option.some.inj ec).symm
    · exact nr l hl hl'
  rw [same_since nr] at hs
  have hu : r.up v (4 * s' + 4) := by
    by_contra hn
    obtain ⟨h3, h4 | ⟨l, h4⟩⟩ := h.sleeps v _ hn
    · unfold len Run.step at hi; rw [h3, h4.1] at hi; simp at hi
    · exact nr' 0 (by omega) (by unfold Run.step; rw [h3, h4]; rfl)
  obtain ⟨h5, h6⟩ := (since_iff h (τ := 4 * s') (by omega) hu).1 hs
  exact ⟨⟨h5, h6⟩, nr', c, hc', hg, rfl⟩

theorem early_up (h : r.Follows) {v : V} {s : Nat} (he : v ∈ r.early (s + 1)) : v ∈ r.upTo s 4 := by
  rcases voting_cases (r := r) v s with ⟨i, hi, h1, h2, -⟩ | ⟨-, -, h1⟩
  · exact (early_ok h hi h1 h2).1
  · exact absurd he h1

theorem upTo_mono {v : V} {s d d' : Nat} (hd : d ≤ d') (h : v ∈ r.upTo s d') : v ∈ r.upTo s d :=
  ⟨fun t a b => h.1 t a (by omega), fun t a b => h.2 t a (by omega)⟩
theorem up_upTo {v : V} {s d : Nat} (hd : d ≠ 5) : v ∈ r.paper.up s d ↔ v ∈ r.upTo s d := or_iff_left fun h => hd h.1
theorem up_five (h : r.Follows) {v : V} {s : Nat} (hv : v ∈ r.paper.up s 5) : v ∈ r.upTo s 4 :=
  hv.elim (upTo_mono (by omega)) fun h' => early_up h h'.2
theorem up_before (h : r.Follows) {v : V} {s d d' : Nat} (hd : d ≤ d') (hv : v ∈ r.paper.up s d') : v ∈ r.paper.up s d := by
  rcases hv with hv | ⟨rfl, he⟩
  · exact Or.inl (upTo_mono hd hv)
  · rcases hd.eq_or_lt with rfl | hd
    · exact Or.inr ⟨rfl, he⟩
    · exact Or.inl (upTo_mono (by omega) (early_up h he))

/-! ### From one reading to the next -/

theorem voting_later (h : r.Follows) (v : V) (s : Nat) : Later (4 * s + 4) (r.state v (4 * s + 4)) (r.voting v s) ∧ Later (4 * s + 4) (r.voting v s) (r.state v (4 * s + 5)) ∧
    (v ∈ r.paper.up s 5 → Hears (4 * s + 4) (r.state v (4 * s + 4)) (r.voting v s)) ∧ (.restart ∉ r.calls v (4 * s + 5) → Hears (4 * s + 4) (r.voting v s) (r.state v (4 * s + 5))) := by
  rcases voting_cases (r := r) v s with ⟨i, hi, h1, h2, e, he⟩ | ⟨h1, e, he⟩ <;> rw [e]
  · obtain ⟨-, nr, -⟩ := early_ok h hi h1 h2
    obtain ⟨a1, a2⟩ := later_within (r := r) v (4 * s + 4) (Nat.zero_le (i + 1))
    obtain ⟨b1, b2⟩ := later_within (r := r) v (4 * s + 4) (show i + 1 ≤ len r v (4 * s + 4) from hi)
    have c := succ_view (r := r) v (4 * s + 4)
    exact ⟨a1, b1.trans le_rfl (c.later _), fun _ => a2 fun l _ hl => nr l hl, fun hu => (b2 fun l _ _ => no_restart hu).trans le_rfl (c.hears _)⟩
  · obtain ⟨a1, a2⟩ := later_state (r := r) v (show 4 * s + 4 ≤ 4 * s + 5 by omega)
    exact ⟨a1, .refl _ _, fun hu => a2 fun τ a b => (hu.resolve_right fun h' => he h'.2).2 τ (by omega) (by omega), fun _ => .refl _ _⟩

/-- Votes of a slot come after the slot began. -/
theorem late_votes (v : V) : ∀ t, (∀ s, ∀ y ∈ (r.state v t).votes s, 4 * s < y.2) ∧ ∀ i s, ∀ y ∈ (r.within v t i).votes s, 4 * s < y.2 := by
  classical
  have := always (r := r) (M := fun _ n => ∀ s, ∀ y ∈ n.votes s, 4 * s < y.2) v (fun _ _ h => h.elim) (fun _ _ h => h) (fun t n d h => ?_) fun t n h => ?_
  · exact fun t => ⟨(this t).1, fun i => (this t).2 i⟩
  · have g : ∀ s, ∀ y ∈ (got (t + 1) n d).votes s, 4 * s < y.2 := by
      cases d with
      | restart => exact fun _ _ h => h.elim
      | block b =>
        unfold got
        dsimp only
        split
        · exact h
        · rw [(confirm_view _ _).1]; exact h
      | vote s y X =>
        unfold got
        dsimp only
        rw [(confirm_view _ _).1]
        split
        · next hc =>
          intro j z hz
          by_cases hj : j = s
          · subst hj
            change z ∈ Function.update n.votes j (insert ((y, X), t + 1) (n.votes j)) j at hz
            rw [Function.update_self] at hz
            rcases hz with rfl | hz
            · have := hc.1; dsimp only; omega
            · exact h j z hz
          · change z ∈ Function.update n.votes s (insert ((y, X), t + 1) (n.votes s)) j at hz
            rw [Function.update_of_ne hj] at hz
            exact h j z hz
        · exact h
    rcases take_cases (t + 1) n d with e | ⟨-, s, -, e⟩ <;> rw [e]
    · exact g
    · exact g
  · rw [(act_view n t).1]; exact h

/-- The same where the chain reads a node. -/
theorem late_at (v : V) (t s : Nat) : ∀ y ∈ (r.at v t).votes s, 4 * s < y.2 := by
  by_cases h : t % 4 = 1 ∧ 5 ≤ t
  · obtain ⟨j, rfl⟩ : ∃ j, t = 4 * j + 5 := ⟨t / 4 - 1, by omega⟩
    rw [at_vote]
    rcases voting_cases (r := r) v j with ⟨i, -, -, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · exact (late_votes v _).2 _ s
    · exact (late_votes v _).1 s
  · rw [show r.at v t = r.state v t from ite_eq_right h]; exact (late_votes v t).1 s

theorem voting_fine (v : V) (s : Nat) : Fine (4 * s + 5) (Calls r v) (r.voting v s) := by
  rcases voting_cases (r := r) v s with ⟨i, -, -, -, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
  exacts [(fine v (4 * s + 4)).2 _, (fine v (4 * s + 5)).1]
theorem at_fine (v : V) (t : Nat) : Fine t (Calls r v) (r.at v t) := by
  by_cases h : t % 4 = 1 ∧ 5 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 5 := ⟨t / 4 - 1, by omega⟩
    rw [at_vote]; exact voting_fine v s
  · rw [show r.at v t = r.state v t from ite_eq_right h]; exact (fine v t).1

/-- How a node is read later. A voter may be read before the end of the delay. -/
theorem at_later (h : r.Follows) (v : V) {t t' : Nat} (ht : t ≤ t') : (t % 4 ≠ 1 → Later t (r.at v t) (r.at v t')) ∧ Grows (r.at v t).known (r.at v t').known := by
  have s1 : ∀ {t t'}, t ≤ t' → t % 4 ≠ 1 → Later t (r.state v t) (r.at v t') := fun {t t'} ht h1 => by
    by_cases h' : t' % 4 = 1 ∧ 5 ≤ t'
    · obtain ⟨s, rfl⟩ : ∃ s, t' = 4 * s + 5 := ⟨t' / 4 - 1, by omega⟩
      rw [at_vote]
      exact (later_state v (show t ≤ 4 * s + 4 by omega)).1.trans (by omega) (voting_later h v s).1
    · rw [show r.at v t' = r.state v t' from ite_eq_right h']; exact (later_state v ht).1
  refine ⟨fun h1 => by rw [at_id h1]; exact s1 ht h1, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact .refl _
  by_cases h' : t % 4 = 1 ∧ 5 ≤ t
  · obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 5 := ⟨t / 4 - 1, by omega⟩
    rw [at_vote]
    refine (voting_later h v s).2.1.grows.trans ?_
    exact (later_state v (show 4 * s + 5 ≤ 4 * s + 6 by omega)).1.grows.trans (s1 (t := 4 * s + 6) (by omega) (by omega)).grows
  · rw [show r.at v t = r.state v t from ite_eq_right h']
    by_cases h1 : t % 4 = 1
    · exact (later_state v (Nat.le_succ t)).1.grows.trans (s1 (t := t + 1) ht (by omega)).grows
    · exact (s1 ht.le h1).grows

/-! ### What a node reads is what the chain reads -/

theorem votes_iff {T : Nat} {C : Nat → Call V B → Prop} {n n' : State P} (hf : Fine T C n) (hh : Hears T n n') {s : Nat} : by' (n'.votes s) T = {y | ∃ a, (y, a) ∈ n.votes s} := by
  ext y
  constructor
  · rintro ⟨a, h1, h2⟩
    by_contra hn
    have := hh.new s _ h2 fun h' => hn ⟨a, h'⟩
    exact absurd h1 (not_le.2 this)
  · rintro ⟨a, h1⟩; exact ⟨a, (hf.votes s _ h1).1, hh.keeps s h1⟩
theorem came_iff {T : Nat} {C : Nat → Call V B → Prop} {n n' : State P} (hf : Fine T C n) (hl : Later T n n') {b : B} : (b ∈ n'.known.chains ∧ n'.came b ≤ T) ↔ b ∈ n.known.chains := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hn
    exact absurd h2 (not_le.2 (hl.new b h1 hn))
  · intro h1; exact ⟨hl.grows.1 h1, (hl.old b h1).trans_le (hf.came b h1).1⟩

theorem seen_eq (v : V) {s d : Nat} (hd : d ≤ 6) : r.paper.seen v s d = {y | ∃ a, (y, a) ∈ (r.at v (4 * s + d)).votes s} := by
  ext y
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, ((at_fine v (4 * s + d)).votes s _ h).1.trans (show 4 * s + d ≤ 4 * s + 6 by omega), h⟩⟩

theorem had_look (v : V) {s d t : Nat} {n : State P} (hd : d ≤ 4) (h1 : d ≠ 1) (hl : Later (4 * s + d) (r.state v (4 * s + d)) n) (hh : Hears (4 * s + d) (r.state v (4 * s + d)) n)
    (hn : r.at v t = n) : n.had s d t = r.paper.look v s d t := by
  have hf := (fine (r := r) v (4 * s + d)).1
  have e : r.at v (4 * s + d) = r.state v (4 * s + d) := at_id (by omega)
  have ha : by' (n.votes s) (4 * s + d) = r.paper.seen v s d := by rw [votes_iff hf hh, seen_eq v (by omega), e]
  refine congrArg₂ (fun S S' => (⟨S, S', t⟩ : Look V B)) ha ?_
  rw [ha]
  refine Set.ext fun y => and_congr_right fun _ => and_congr ?_ ?_
  · rw [came_iff hf hl]
    change _ ↔ y.2 ∈ (r.at v (4 * s + d)).known.chains
    rw [e]
  · change _ ↔ (r.at v t).known.root ≤ y.2
    rw [hn]

/-- From an earlier delay to the vote. -/
theorem to_vote (h : r.Follows) (v : V) {s d : Nat} (hd : d ≤ 4) : Later (4 * s + d) (r.state v (4 * s + d)) (r.voting v s) ∧ (v ∈ r.paper.up s 5 → Hears (4 * s + d) (r.state v (4 * s + d)) (r.voting v s)) := by
  obtain ⟨a1, -, a2, -⟩ := voting_later h v s
  obtain ⟨b1, b2⟩ := later_state (r := r) v (show 4 * s + d ≤ 4 * s + 4 by omega)
  exact ⟨b1.trans (by omega) a1, fun hu => (b2 fun τ x y => (up_five h hu).2 τ (by omega) y).trans (by omega) (a2 hu)⟩

/-- The view of a node when it votes. -/
theorem view_eq (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) : (r.voting v s).view s = r.paper.view twoProposals v s := by
  obtain ⟨a1, a2⟩ := to_vote h v (s := s) (d := 3) (by omega)
  have hl := had_look (r := r) v (t := 4 * s + 5) (by omega) (by omega) a1 (a2 hu) (at_vote v s)
  have h5 : by' ((r.voting v s).votes s) (4 * s + 5) = r.paper.seen v s 5 := by
    rw [votes_iff (voting_fine v s) (.refl _ _), seen_eq v (by omega), at_vote]
  have eo : (r.voting v s).offers (s + 1) = r.paper.received (s + 1) v := rfl
  have eK : (r.voting v s).known = r.knows v (4 * s + 5) := by unfold Run.knows; rw [at_vote]
  unfold State.view Chain.Run.view
  dsimp only
  rw [hl, h5, eo]
  have t : {x : V × B | ∃ Q, r.paper.received (s + 1) v = {Q} ∧ x ∈ Q.votes.all ∧ (x ∈ r.paper.seen v s 5 ∨ x.1 ∈ votedTwice (r.paper.seen v s 5))} =
      Prod.snd '' r.paper.taken twoProposals v s := by
    ext x
    constructor
    · rintro ⟨Q, h1, h2, h3⟩; exact ⟨(Q, x), ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨⟨Q, y⟩, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨Q, h1, h2, h3⟩
  refine congrArg₂ (fun S S' => (⟨_ ∪ S, _ ∪ S', 4 * s + 5⟩ : Look V B)) t ?_
  rw [eK]
  ext x
  constructor
  · rintro ⟨⟨Q, h1, h2, h3⟩, Q', h1', h4, h5, h6⟩
    obtain rfl : Q = Q' := Set.singleton_injective (h1.symm.trans h1')
    exact ⟨(Q, x), ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
  · rintro ⟨⟨Q, y⟩, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
    exact ⟨⟨Q, h1, h2, h3⟩, Q, h1, h4, h5, h6⟩

theorem domain_eq (h : r.Follows) (v : V) (s : Nat) : (r.voting v s).domain s = r.paper.domain v s := by
  have hl := (to_vote h v (s := s) (d := 3) (by omega)).1
  have hf := (fine (r := r) v (4 * s + 3)).1
  ext C
  change (_ ∧ _) ↔ (C ∈ (r.at v (4 * s + 5)).known.chains ∧ (C ∈ (r.at v (4 * s + 3)).known.chains ∨ _))
  rw [at_vote, at_id (by omega), ← came_iff hf hl]
  exact and_congr_right fun hC => or_congr ⟨fun h => ⟨hC, h⟩, And.right⟩ Iff.rfl

theorem SameView.reads {n n' : State P} (h : SameView n n') : n'.limits = n.limits ∧ (∀ s, n'.view s = n.view s) ∧ (∀ s, n'.domain s = n.domain s) ∧
    (∀ s d t, n'.had s d t = n.had s d t) ∧ (∀ s, n'.offers s = n.offers s) ∧ ∀ s, n'.open' s = n.open' s := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have l : n'.limits = n.limits := by unfold State.limits; rw [h2]
  have o : ∀ s, n'.offers s = n.offers s := fun s => by unfold State.offers; rw [h2]
  have hd : ∀ s d t, n'.had s d t = n.had s d t := fun s d t => by unfold State.had; rw [h1, h2, h3]
  have d : ∀ s, n'.domain s = n.domain s := fun s => by unfold State.domain; rw [h2, h3, o]
  exact ⟨l, fun s => by unfold State.view; rw [hd, o, h1, h2], d, hd, o, fun s => by unfold State.open'; rw [o, l, d]⟩

/-! ### What a step does to the locks

Here nothing is confirmed early. -/

section Off
variable [Fact (P.early = none)]

/-- The locks stay, but results may be lost. -/
inductive Calm (P : Parts V B) (a : P.keeper.State) : P.keeper.State → Prop where
  | refl : Calm P a a
  | restart {b} : Calm P a b → Calm P a (P.keeper.restart b)
theorem Calm.trans {a b d : P.keeper.State} (h : Calm P a b) (h' : Calm P b d) : Calm P a d := by
  induction h' with
  | refl => exact h
  | restart _ ih => exact ih.restart

/-- The locks do not change between two moments. -/
def Still (r : Run P) (v : V) (t : Nat) (n n' : State P) : Prop := Calm P n.locks n'.locks ∧ (.restart ∉ r.calls v (t + 1) → n'.locks = n.locks)
theorem Still.refl (r : Run P) (v : V) (t : Nat) (n : State P) : Still r v t n n := ⟨.refl, fun _ => rfl⟩

theorem still_call {v : V} {t i : Nat} {n : State P} (hi : i < len r v t) (h : Still r v t n (r.within v t i)) :
    Still r v t n (r.within v t (i + 1)) ∨ ∃ c, ∃ s, Goes (got (t + 1) (r.within v t i) c) (t + 1) s ∧ r.within v t (i + 1) = (got (t + 1) (r.within v t i) c).settle s := by
  obtain ⟨c, hc, ec, e⟩ := within_succ hi
  rcases take_cases (t + 1) (r.within v t i) c with e' | ⟨-, s, hg, e'⟩
  · refine Or.inl ?_
    rw [e, e']
    by_cases hr : c = .restart
    · subst hr
      exact ⟨h.1.restart, fun hn => absurd (step_restart.1 hc) hn⟩
    · unfold Still
      rw [(got_locks _ _ hr)]; exact h
  · exact Or.inr ⟨c, s, hg, e.trans e'⟩

/-- Before the node goes early, and in all other steps, its locks do not change. -/
theorem still_first (v : V) (t : Nat) : ∀ i, (∀ s, t = 4 * s + 4 → ∀ j ≤ i, (r.within v t j).voted ≠ s + 1) → Still r v t (r.state v t) (r.within v t i) := by
  intro i
  induction i with
  | zero => exact fun _ => .refl _ _ _ _
  | succ i ih =>
    intro h
    have ih := ih fun s hs j hj => h s hs j (by omega)
    rcases Nat.lt_or_ge i (len r v t) with hi | hi
    · refine (still_call hi ih).resolve_right fun ⟨c, s, hg, e⟩ => ?_
      exact h s (by have := hg.time; omega) (i + 1) le_rfl (by rw [e]; rfl)
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih

/-- And after it, till the end of the step. -/
theorem still_then (v : V) (s : Nat) {i : Nat} (hi : (r.within v (4 * s + 4) i).voted = s + 1) : ∀ j ≥ i, Still r v (4 * s + 4) (r.within v (4 * s + 4) i) (r.within v (4 * s + 4) j) ∧
    ((r.within v (4 * s + 4) j).voted = s + 1 ∨ (r.within v (4 * s + 4) j).since = 4 * s + 5) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨.refl _ _ _ _, Or.inl hi⟩
  | succ j _ ih =>
    rcases Nat.lt_or_ge j (len r v (4 * s + 4)) with hj | hj
    swap
    · rw [within_len (hj.trans (Nat.le_succ j)), ← within_len hj]; exact ih
    obtain ⟨c, hc, ec, e⟩ := within_succ hj
    have done : ∀ s', ¬ Goes (got (4 * s + 4 + 1) (r.within v (4 * s + 4) j) c) (4 * s + 4 + 1) s' := fun s' hg => by
      obtain rfl : s' = s := by have := hg.time; omega
      by_cases hr : c = .restart
      · subst hr
        have : 4 * s' + 4 + 1 ≤ _ := hg.joined.2
        omega
      · obtain ⟨e1, e2, -⟩ := got_same (4 * s' + 4 + 1) (r.within v (4 * s' + 4) j) hr
        rcases ih.2 with h1 | h1
        · exact hg.first (e1.trans h1)
        · have := hg.joined.2
          rw [e2, h1] at this; omega
    have e' : r.within v (4 * s + 4) (j + 1) = got (4 * s + 4 + 1) (r.within v (4 * s + 4) j) c :=
      e.trans ((take_cases _ _ c).resolve_right fun ⟨_, s', hg, _⟩ => done s' hg)
    refine ⟨(still_call hj ih.1).resolve_right fun ⟨c', s', hg, e''⟩ => ?_, ?_⟩
    · -- the state after the call would have to be settled
      have hv : (r.within v (4 * s + 4) (j + 1)).voted = s' + 1 := by rw [e'']; rfl
      obtain rfl : s' = s := by have := hg.time; omega
      by_cases hr' : c' = .restart
      · subst hr'
        have : 4 * s' + 4 + 1 ≤ _ := hg.joined.2
        omega
      · obtain ⟨e1, e2, -⟩ := got_same (4 * s' + 4 + 1) (r.within v (4 * s' + 4) j) hr'
        rcases ih.2 with h1 | h1
        · exact hg.first (e1.trans h1)
        · have := hg.joined.2
          rw [e2, h1] at this; omega
    · rw [e']
      by_cases hr : c = .restart
      · subst hr; exact Or.inr rfl
      · obtain ⟨e1, e2, -⟩ := got_same (4 * s + 4 + 1) (r.within v (4 * s + 4) j) hr
        rw [e1, e2]; exact ih.2

omit [Fact (P.early = none)] in
/-- A node that takes part has been up. -/
theorem joined_up (h : r.Follows) {v : V} {t : Nat} (hu : r.up v (t + 1)) (hj : (r.within v t (len r v t)).Joined (t + 1)) : v ∈ r.upTo ((t + 1) / 4 - 1) (t + 1 - 4 * ((t + 1) / 4 - 1)) := by
  have h1 := hj.1
  have h2 := hj.2
  rw [← (succ_view (r := r) v t).2.2.2] at h2
  obtain ⟨h3, h4⟩ := (since_iff h (by omega) hu).1 h2
  exact ⟨fun t' a b => h3 t' a (by omega), fun t' a b => h4 t' a (by omega)⟩
omit [Fact (P.early = none)] in
theorem up_joined (h : r.Follows) {v : V} {t s d : Nat} (ht : t + 1 = 4 * s + d) (h4 : 4 ≤ d) (h7 : d ≤ 7) (hu : v ∈ r.upTo s d) : (r.within v t (len r v t)).Joined (t + 1) := by
  refine ⟨by omega, ?_⟩
  rw [← (succ_view (r := r) v t).2.2.2, show 4 * ((t + 1) / 4 - 1) = 4 * s by omega]
  exact (since_iff h (by omega) (hu.1 _ (by omega) (by omega))).2 ⟨fun t' a b => hu.1 t' a (by omega), fun t' a b => hu.2 t' a (by omega)⟩

/-- In a step in which nobody votes or counts, the locks do not change. -/
theorem still_step (v : V) {t : Nat} (h1 : (t + 1) % 4 ≠ 1) (h2 : (t + 1) % 4 ≠ 2) : Still r v t (r.state v t) (r.state v (t + 1)) := by
  have h := still_first (r := r) v t (len r v t) fun s hs => by omega
  rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e, -⟩ | ⟨-, s, h', -⟩ | ⟨-, s, h', -⟩
    · rw [e]; exact h
    all_goals omega
  · exact h

/-- From the count to the next slot. -/
theorem still_wait (v : V) (s : Nat) : Calm P (r.state v (4 * s + 2)).locks (r.state v (4 * s + 4)).locks ∧ (v ∈ r.upTo s 4 → (r.state v (4 * s + 4)).locks = (r.state v (4 * s + 2)).locks) := by
  obtain ⟨a1, a2⟩ := still_step (r := r) v (t := 4 * s + 2) (by omega) (by omega)
  obtain ⟨b1, b2⟩ := still_step (r := r) v (t := 4 * s + 3) (by omega) (by omega)
  exact ⟨a1.trans b1, fun hu => (b2 (hu.2 _ (by omega) (by omega))).trans (a2 (hu.2 _ (by omega) (by omega)))⟩

/-- **The vote.** A node that is up until its vote settles then, with the locks that it had before.
-/
theorem vote_step (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) : ∃ m, SameView m (r.voting v s) ∧ m.locks = (r.state v (4 * s + 2)).locks ∧ r.voting v s = m.settle s ∧
    (v ∈ r.early (s + 1) → Goes m (4 * s + 5) s) := by
  have hw := (still_wait (r := r) v s).2 (up_five h hu)
  rcases voting_cases (r := r) v s with ⟨i, hi, h1, h2, e, he⟩ | ⟨h1, e, he⟩ <;> rw [e]
  · obtain ⟨-, nr, c, hc, hg, e'⟩ := early_ok h hi h1 h2
    refine ⟨_, by rw [e']; exact settle_view _ s, ?_, e', fun _ => hg⟩
    rw [(got_locks _ _ hc)]
    -- no restart so far
    have key : ∀ j ≤ i, (r.within v (4 * s + 4) j).locks = (r.state v (4 * s + 4)).locks := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        obtain ⟨c', -, ec, e1⟩ := within_succ (r := r) (v := v) (t := 4 * s + 4) (i := j) (by omega)
        have hc' : c' ≠ .restart := by rintro rfl; exact nr j (by omega) ec
        rcases take_cases (4 * s + 4 + 1) (r.within v (4 * s + 4) j) c' with e2 | ⟨-, s', hg', e2⟩
        · rw [e1, e2, (got_locks _ _ hc')]; exact ih (by omega)
        · refine absurd ?_ (h1 (j + 1) hj)
          rw [e1, e2]
          have := hg'.time
          change s' + 1 = s + 1; omega
    exact (key i le_rfl).trans hw
  · have hu := hu.resolve_right fun h' => he h'.2
    have st := still_first (r := r) v (4 * s + 4) (len r v (4 * s + 4)) fun s' hs j _ => (show s' = s by omega) ▸ h1 j
    have hj := up_joined h (v := v) (t := 4 * s + 4) (s := s) (d := 5) rfl (by omega) (by omega) hu
    have e1 := ((state_succ (r := r) v (4 * s + 4)).resolve_right fun h' => h'.1 (hu.1 _ (by omega) (by omega))).2
    refine ⟨r.within v (4 * s + 4) (len r v (4 * s + 4)), succ_view v _, (st.2 (hu.2 _ (by omega) (by omega))).trans hw, ?_, fun h' => absurd h' he⟩
    rw [e1]
    rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨-, h2, -⟩ | ⟨-, s', ht, -, e2⟩ | ⟨-, s', ht, -⟩
    · exact absurd ((h2 hj (by omega)).trans (by omega)) (h1 _)
    · obtain rfl : s' = s := by omega
      exact e2
    · omega

/-- After its vote the node keeps its locks, and so does a node that does not vote. -/
theorem still_vote (h : r.Follows) (v : V) (s : Nat) : (v ∈ r.paper.up s 5 → Calm P (r.voting v s).locks (r.state v (4 * s + 5)).locks ∧ (v ∈ r.upTo s 5 → (r.state v (4 * s + 5)).locks = (r.voting v s).locks)) ∧
    (v ∉ r.paper.up s 5 → Calm P (r.state v (4 * s + 2)).locks (r.state v (4 * s + 5)).locks) := by
  rcases voting_cases (r := r) v s with ⟨i, hi, h1, h2, e, he⟩ | ⟨h1, e, he⟩
  · refine ⟨fun _ => ?_, fun hn => absurd (Or.inr ⟨rfl, he⟩) hn⟩
    rw [e]
    obtain ⟨st, done⟩ := still_then (r := r) v s h2 (len r v (4 * s + 4)) hi
    have e1 : (r.state v (4 * s + 5)).locks = (r.within v (4 * s + 4) (len r v (4 * s + 4))).locks := by
      rcases state_succ (r := r) v (4 * s + 4) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, e]
      rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e, -⟩ | ⟨hj, s', ht, h3, -⟩ | ⟨-, s', ht, -⟩
      · rw [e]
      · obtain rfl : s' = s := by omega
        rcases done with h4 | h4
        · exact absurd h4 h3
        · have := hj.2; omega
      · omega
    rw [e1]
    exact ⟨st.1, fun hu => st.2 (hu.2 _ (by omega) (by omega))⟩
  · refine ⟨fun _ => by rw [e]; exact ⟨.refl, fun _ => rfl⟩, fun hu => ?_⟩
    · have st := still_first (r := r) v (4 * s + 4) (len r v (4 * s + 4)) fun s' hs j _ => (show s' = s by omega) ▸ h1 j
      have e1 : r.state v (4 * s + 5) = r.within v (4 * s + 4) (len r v (4 * s + 4)) := by
        rcases state_succ (r := r) v (4 * s + 4) with ⟨hu', e⟩ | ⟨-, e⟩ <;> rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, e]
        rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e, -⟩ | ⟨hj, -⟩ | ⟨-, s', ht, -⟩
        · exact e
        · have := joined_up h hu' hj
          rw [show (4 * s + 4 + 1) / 4 - 1 = s by omega, show 4 * s + 4 + 1 - 4 * s = 5 by omega] at this
          exact absurd (Or.inl this) hu
        · omega
      rw [e1]
      exact (still_wait v s).1.trans st.1

/-- **The count.** -/
theorem count_step (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) : ∃ m, SameView m (r.state v (4 * s + 6)) ∧ m.locks = (r.state v (4 * s + 5)).locks ∧ r.state v (4 * s + 6) = m.count s := by
  have st := still_first (r := r) v (4 * s + 5) (len r v (4 * s + 5)) fun s' hs => by omega
  have hj := up_joined h (v := v) (t := 4 * s + 5) (s := s) (d := 6) rfl (by omega) (by omega) hu
  have e1 := ((state_succ (r := r) v (4 * s + 5)).resolve_right fun h' => h'.1 (hu.1 _ (by omega) (by omega))).2
  refine ⟨_, succ_view v _, st.2 (hu.2 _ (by omega) (by omega)), ?_⟩
  rw [show 4 * s + 6 = 4 * s + 5 + 1 by omega, e1]
  rcases act_cases (r.within v (4 * s + 5) (len r v (4 * s + 5))) (4 * s + 5 + 1) with ⟨-, -, h2⟩ | ⟨-, s', ht, -⟩ | ⟨-, s', ht, e2⟩
  · exact absurd (by omega) (h2 hj)
  · omega
  · obtain rfl : s' = s := by omega
    exact e2
theorem still_count (h : r.Follows) {v : V} {s : Nat} (hu : v ∉ r.upTo s 6) : Calm P (r.state v (4 * s + 5)).locks (r.state v (4 * s + 6)).locks := by
  have st := still_first (r := r) v (4 * s + 5) (len r v (4 * s + 5)) fun s' hs => by omega
  rcases state_succ (r := r) v (4 * s + 5) with ⟨hu', e⟩ | ⟨-, e⟩ <;> rw [show 4 * s + 6 = 4 * s + 5 + 1 by omega, e]
  · rcases act_cases (r.within v (4 * s + 5) (len r v (4 * s + 5))) (4 * s + 5 + 1) with ⟨e, -⟩ | ⟨-, s', ht, -⟩ | ⟨hj, -⟩
    · rw [e]; exact st.1
    · omega
    · have := joined_up h hu' hj
      rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega, show 4 * s + 5 + 1 - 4 * s = 6 by omega] at this
      exact absurd this hu
  · exact st.1

end Off

/-! ### The locks of a node -/

variable {k c : Nat} {committee : Nat → Set V} {x : Text V B}

/-- The limits of the chain, those of a node when it is read. -/
noncomputable abbrev lim {P : Parts V B} (r : Run P) (v : V) (t : Nat) : Limits B := (r.knows v t).limits P.text.record
/-- The locks of the chain. -/
noncomputable abbrev Lk (k c : Nat) (committee : Nat → Set V) {P : Parts V B} (r : Run P) : Locks V B := (Today.locks (fun _ A => A.ncard) committee k c).within (lim r)
/-- What the lock keeper of a node holds. -/
noncomputable abbrev lk {x : Text V B} (r : Run (goldilocks k c committee x)) (v : V) (t : Nat) : LockState B := (r.state v t).locks
noncomputable abbrev did {P : Parts V B} (r : Run P) (v : V) : Diary V B := r.paper.diary twoProposals v

section
variable {r : Run (goldilocks k c committee x)}

theorem lim_vote {P : Parts V B} {r : Run P} (v : V) (s : Nat) : lim r v (4 * s + 5) = (r.voting v s).limits := by unfold lim Run.knows; rw [at_vote]; rfl
theorem lim_id {P : Parts V B} {r : Run P} {v : V} {t : Nat} (h : t % 4 ≠ 1) : lim r v t = (r.state v t).limits := by unfold lim Run.knows; rw [at_id h]; rfl

/-- Moving a lock when a node votes in slot `s + 1`. -/
noncomputable abbrev mv (r : Run (goldilocks k c committee x)) (v : V) (s : Nat) (L : Lock B) : Lock B := (Lk k c committee r).moves v s (r.paper.view twoProposals v s) L

theorem calm_lk {a b : LockState B} (h : Calm (goldilocks k c committee x) a b) : b.locks = a.locks ∧ ∀ i, a.results i = none → b.results i = none := by
  have key : ∀ {d e : (goldilocks k c committee x).keeper.State}, Calm (goldilocks k c committee x) d e →
      LockState.locks (B := B) e = LockState.locks (B := B) d ∧ ∀ i, LockState.results (B := B) d i = none → LockState.results (B := B) e i = none := fun h => by
    induction h with
    | refl => exact ⟨rfl, fun _ h => h⟩
    | restart _ ih => exact ⟨ih.1, fun _ _ => rfl⟩
  exact key h

/-- Settling moves the locks as the chain does. -/
theorem settled_lk (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.paper.up s 5) : let st : LockState B := (r.voting v s).locks
    st.locks = {y | ∃ L, (y.1, L) ∈ (lk r v (4 * s + 2)).locks ∧ s < L.last ∧ y.2 = mv r v s L} ∧ st.results = (lk r v (4 * s + 2)).results := by
  obtain ⟨m, h1, h2, h3, -⟩ := vote_step h hu
  obtain ⟨r1, r2, -⟩ := h1.reads
  have hv : m.view s = r.paper.view twoProposals v s := (r2 s).symm.trans (view_eq h hu)
  have e : ((r.voting v s).locks : LockState B) = (goldilocks k c committee x).keeper.move m.locks m.limits s (m.view s) := congrArg State.locks h3
  rw [h2, hv, ← r1, ← lim_vote] at e
  intro st
  refine ⟨by rw [show st = _ from e]; rfl, by rw [show st = _ from e]; rfl⟩

/-- **The locks after the vote**, 5 delays after the start of slot `s`. -/
theorem lk_five (h : r.Follows) (v : V) (s : Nat) :
    ((v ∈ r.paper.up s 5 ∧ (lk r v (4 * s + 5)).locks = {y | ∃ L, (y.1, L) ∈ (lk r v (4 * s + 2)).locks ∧ s < L.last ∧ y.2 = mv r v s L}) ∨
      (v ∉ r.paper.up s 5 ∧ (lk r v (4 * s + 5)).locks = (lk r v (4 * s + 2)).locks)) ∧
    (v ∈ r.upTo s 6 → (lk r v (4 * s + 5)).results = (lk r v (4 * s + 2)).results) ∧ ∀ i, (lk r v (4 * s + 2)).results i = none → (lk r v (4 * s + 5)).results i = none := by
  classical
  obtain ⟨a1, a2⟩ := still_vote h v s
  by_cases hu : v ∈ r.paper.up s 5
  · obtain ⟨a1, a2⟩ := a1 hu
    obtain ⟨b1, b2⟩ := calm_lk a1
    obtain ⟨c1, c2⟩ := settled_lk h hu
    refine ⟨Or.inl ⟨hu, b1.trans c1⟩, fun hw => ?_, fun i hi => b2 i ?_⟩
    · rw [show lk r v (4 * s + 5) = _ from a2 (upTo_mono (by omega) hw)]; exact c2
    · rw [c2]; exact hi
  · obtain ⟨b1, b2⟩ := calm_lk (a2 hu)
    exact ⟨Or.inr ⟨hu, b1⟩, fun hw => absurd (Or.inl (upTo_mono (by omega) hw)) hu, b2⟩

/-- What a node writes down when it counts is what the chain writes down. -/
theorem count_reads {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) : (r.state v (4 * s + 6)).had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) ∧
    by' ((r.state v (4 * s + 6)).votes s) (4 * s + 6) = r.paper.seen v s 6 := by
  obtain ⟨a1, a2⟩ := later_state (r := r) v (show 4 * s + 2 ≤ 4 * s + 6 by omega)
  refine ⟨had_look v (by omega) (by omega) a1 (a2 fun τ a b => hu.2 τ (by omega) b) (at_id (by omega)), ?_⟩
  change _ = by' ((r.at v (4 * s + 6)).votes s) (4 * s + 6)
  rw [at_id (by omega)]
theorem count_lk (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) :
    lk r v (4 * s + 6) = (goldilocks k c committee x).keeper.write (lk r v (4 * s + 5)) (lim r v (4 * s + 6)) s (r.paper.notes v s) := by
  obtain ⟨m, h1, h2, h3⟩ := count_step h hu
  obtain ⟨r1, -, -, r4, -⟩ := h1.reads
  obtain ⟨a1, a2⟩ := count_reads hu
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans a1
  have a2 : by' (m.votes s) (4 * s + 6) = r.paper.seen v s 6 := by rw [← a2, h1.1]
  have hr : r.paper.result v s = (m.count s).result := by rw [← h3]; exact ite_eq_left hu
  have e : lk r v (4 * s + 6) = (goldilocks k c committee x).keeper.write m.locks m.limits s ⟨(m.had s 2 (4 * s + 6)).resolved, by' (m.votes s) (4 * s + 6), (m.count s).result⟩ := congrArg State.locks h3
  rw [h2, a1, a2, ← hr, ← r1] at e
  rw [lim_id (by omega)]
  exact e

/-- **The locks that a node has when slot `s` begins to matter to it**, 2 delays after its start,
are those of the chain. -/
structure Kept (r : Run (goldilocks k c committee x)) (v : V) (s : Nat) (st : LockState B) : Prop where
  held : st.before s = (Lk k c committee r).held v (did r v) s
  old : ∀ y ∈ st.locks, y.1 < s
  results : ∀ i < s, s ≤ i + k → (∀ i' < s, i < i' → r.paper.result v i' ≠ none) → st.results i = r.paper.result v i
  late : ∀ i ≥ s, st.results i = none

theorem sound_ok : (Today.locks (B := B) (fun _ A => A.ncard) committee k c).writes.Sound k :=
  bothSound V B _ _ k (Paper.slowLocks_ok V B k).1 (FastLocks.fastSound V B _ committee _ k (FastLocks.addsUpWithin B k c))

/-- After the vote it holds the locks that the chain holds then. -/
theorem next_lk (h : r.Follows) {v : V} {s : Nat} (ih : Kept r v s (lk r v (4 * s + 2))) :
    (∀ y ∈ (lk r v (4 * s + 5)).locks, y.1 < s) ∧ (lk r v (4 * s + 5)).before s = (Lk k c committee r).next v (did r v) s ((Lk k c committee r).held v (did r v) s) := by
  classical
  obtain ⟨f1, -, -⟩ := lk_five h v s
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases f1 with ⟨-, f1⟩ | ⟨-, f1⟩ <;> rw [f1] at hy
    · obtain ⟨L, h1, -⟩ := hy; exact ih.old (y.1, L) h1
    · exact ih.old _ hy
  rw [Locks.next, ← ih.held]
  rcases f1 with ⟨hu, f1⟩ | ⟨hu, f1⟩
  · rw [ite_eq_left (show (did r v).settles s from hu), show (did r v).used s = _ from used_view (P := Today.goldilocks k c committee x.rank (lim r) r.paper.domain) hu]
    ext L
    constructor
    · rintro ⟨i, h1, h2, h3⟩
      rw [f1] at h2
      obtain ⟨L', h4, h5, rfl⟩ := h2
      exact ⟨L', ⟨i, h1, h4, h5⟩, rfl⟩
    · rintro ⟨L', ⟨i, h1, h4, h5⟩, rfl⟩
      exact ⟨i, h1, by rw [f1]; exact ⟨L', h4, h5, rfl⟩, h5⟩
  · rw [ite_eq_right (show ¬ (did r v).settles s from hu)]
    unfold LockState.before
    rw [f1]

/-- Nothing is locked before the first count. -/
theorem lk_first (v : V) : ∀ t ≤ 2, lk r v t = ⟨fun _ => none, ∅⟩ := by
  have calm : ∀ {a : LockState B}, Calm (goldilocks k c committee x) (⟨fun _ => none, ∅⟩ : LockState B) a → a = ⟨fun _ => none, ∅⟩ := fun {a} h => by
    obtain ⟨h1, h2⟩ := calm_lk h
    obtain ⟨R, L⟩ := a
    obtain rfl : L = ∅ := h1
    rw [show R = fun _ => none from funext fun i => h2 i rfl]
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    have st := still_first (r := r) v t (len r v t) fun s hs => by omega
    refine calm ?_
    rw [← e]
    rcases state_succ (r := r) v t with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [show lk r v (t + 1) = (r.state v (t + 1)).locks from rfl, e']
    · rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e', -⟩ | ⟨-, s, h', -⟩ | ⟨-, s, h', -⟩
      · rw [e']; exact st.1
      all_goals omega
    · exact st.1

theorem kept (h : r.Follows) (v : V) : ∀ s, Kept r v s (lk r v (4 * s + 2)) := by
  classical
  intro s
  induction s with
  | zero =>
    have e2 : lk r v (4 * 0 + 2) = ⟨fun _ => none, ∅⟩ := lk_first v 2 le_rfl
    rw [e2]
    exact ⟨Set.eq_empty_of_forall_notMem fun L ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), fun _ h => h.elim, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ s ih =>
    obtain ⟨f1, f2, f3⟩ := lk_five h v s
    set st := lk r v (4 * s + 2)
    set st5 := lk r v (4 * s + 5)
    set N := (Lk k c committee r).next v (did r v) s ((Lk k c committee r).held v (did r v) s) with hN
    obtain ⟨old5, b5⟩ := next_lk h ih
    rw [← hN] at b5
    have hS := sound_ok (B := B) (k := k) (c := c) (committee := committee)
    have eR : ∀ i, ((did r v).notes i).result = r.paper.result v i := fun _ => rfl
    change Kept r v (s + 1) (lk r v (4 * s + 6))
    by_cases hw : v ∈ r.upTo s 6
    · have e6 := count_lk h hw
      set l := lim r v (4 * s + 6)
      set n := r.paper.notes v s
      let trim : Nat × Lock B → Nat × Lock B := fun x => (x.1, l.pull x.2 x.2)
      let old := {y ∈ st5.locks | s < y.2.last}
      let new := {y : Nat × Lock B | y.1 = s ∧ y.2 ∈ (Today.locks (fun _ A => A.ncard) committee k c).writes s (st5.past s n) {L | ∃ i < s, (i, L) ∈ trim '' old}}
      have e6 : lk r v (4 * s + 6) = ⟨fun i => if i = s then n.result else if s < i + k then st5.results i else none, if n.result = none then old ∪ new else trim '' (old ∪ new)⟩ := e6
      have tN : {L | ∃ i < s, (i, L) ∈ trim '' old} = (Lk k c committee r).trims v s '' N := by
        rw [← b5]
        ext L
        constructor
        · rintro ⟨i, h1, ⟨j, L'⟩, ⟨h2, h3⟩, h4⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
          exact ⟨L', ⟨j, h1, h2, h3⟩, rfl⟩
        · rintro ⟨L', ⟨i, h1, h2, h3⟩, rfl⟩
          exact ⟨i, h1, (i, L'), ⟨h2, h3⟩, rfl⟩
      have hW : (Today.locks (fun _ A => A.ncard) committee k c).writes s (st5.past s n) {L | ∃ i < s, (i, L) ∈ trim '' old} =
          (Lk k c committee r).writes s (fun i _ => (did r v).notes i) ((Lk k c committee r).trims v s '' N) := by
        rw [tN]
        refine (NodeToday.todayRecent V B _ committee k c s _ _ _ (by simp [LockState.past, n]; rfl) fun i h1 h2 h3 => ?_).symm
        rcases h1.eq_or_lt with rfl | h1
        · simp [LockState.past, n]; rfl
        · simp only [LockState.past, ite_eq_right h1.ne]
          rw [f2 hw]
          exact (ih.results i h1 (by omega) fun i' h4 h5 => h3 i' h4.le h5).symm
      have memN : ∀ {L}, L ∈ N ↔ ∃ i, (i, L) ∈ old := fun {L} => by
        rw [← b5]
        exact ⟨fun ⟨i, _, h2⟩ => ⟨i, h2⟩, fun ⟨i, h2⟩ => ⟨i, old5 _ h2.1, h2⟩⟩
      have tags : ∀ y ∈ old ∪ new, y.1 < s + 1 := fun y hy => hy.elim (fun h1 => (old5 y h1.1).trans (Nat.lt_succ_self s)) fun h1 => h1.1 ▸ Nat.lt_succ_self s
      have all : ∀ {L}, (∃ i, (i, L) ∈ old ∪ new) ↔ L ∈ N ∪ (Lk k c committee r).writes s (fun i _ => (did r v).notes i) ((Lk k c committee r).trims v s '' N) := fun {L} => by
        rw [← hW]
        constructor
        · rintro ⟨i, h1 | ⟨-, h1⟩⟩
          · exact Or.inl (memN.2 ⟨i, h1⟩)
          · exact Or.inr h1
        · rintro (h1 | h1)
          · obtain ⟨i, h1⟩ := memN.1 h1; exact ⟨i, Or.inl h1⟩
          · exact ⟨s, Or.inr ⟨rfl, h1⟩⟩
      rw [e6]
      refine ⟨?_, fun y hy => ?_, fun i hi hk hn => ?_, fun i hi => ?_⟩
      · rw [Locks.held]
        unfold Locks.stored LockState.before
        rw [eR s]
        by_cases h0 : r.paper.result v s = none
        · rw [ite_eq_left h0]
          simp only [show n.result = none from h0, ite_true]
          ext L
          constructor
          · rintro ⟨i, _, h2, h3⟩; exact ⟨all.1 ⟨i, h2⟩, h3⟩
          · rintro ⟨h2, h3⟩
            obtain ⟨i, h2⟩ := all.2 h2
            exact ⟨i, tags _ h2, h2, h3⟩
        · rw [ite_eq_right h0]
          simp only [show ¬ n.result = none from h0, ite_false]
          ext L
          constructor
          · rintro ⟨i, _, ⟨⟨j, L'⟩, h2, h4⟩, h3⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
            exact ⟨⟨L', all.1 ⟨_, h2⟩, rfl⟩, h3⟩
          · rintro ⟨⟨L', h2, rfl⟩, h3⟩
            obtain ⟨i, h2⟩ := all.2 h2
            exact ⟨i, tags _ h2, ⟨_, h2, rfl⟩, h3⟩
      · dsimp only at hy
        split at hy
        · exact tags y hy
        · obtain ⟨z, hz, rfl⟩ := hy; exact tags z hz
      · dsimp only
        split
        · next h => rw [h]; rfl
        · rw [ite_eq_left (by omega), f2 hw]
          exact ih.results i (by omega) (by omega) fun i' h1 h2 => hn i' (by omega) h2
      · dsimp only
        rw [ite_eq_right (by omega)]
        split
        · rw [f2 hw]; exact ih.late i (by omega)
        · rfl
    · obtain ⟨g1, g3⟩ := calm_lk (still_count h hw)
      have h0 : r.paper.result v s = none := ite_eq_right hw
      refine ⟨?_, fun y hy => ?_, fun i hi hk hn => ?_, fun i hi => g3 i (f3 i (ih.late i (by omega)))⟩
      · rw [Locks.held]
        unfold Locks.stored
        rw [eR s, ite_eq_left h0]
        ext L
        constructor
        · rintro ⟨i, h1, h2, h3⟩
          rw [g1] at h2
          have : L ∈ st5.before s := ⟨i, old5 _ h2, h2, by omega⟩
          rw [b5] at this
          exact ⟨Or.inl this, h3⟩
        · rintro ⟨h2 | h2, h3⟩
          · obtain ⟨i, h4, h5, _⟩ : L ∈ st5.before s := by rw [b5]; exact h2
            exact ⟨i, by omega, by rw [g1]; exact h5, h3⟩
          · obtain ⟨R, hR, _⟩ := hS.rests s _ _ L h2 h3
            exact absurd (h0.symm.trans hR) (Option.some_ne_none R).symm
      · exact (old5 y (g1 ▸ hy)).trans (Nat.lt_succ_self s)
      · by_cases his : i = s
        · rw [his, h0]; exact g3 s (f3 s (ih.late s le_rfl))
        · exact absurd h0 (hn s (Nat.lt_succ_self s) (by omega))
end

end Consensus.Layers.TodayCalls
end
