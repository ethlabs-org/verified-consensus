module
public import ConsensusLeanTest.Layers.Check.NodesLocks

@[expose] public section

/-! # The locks of a run with early confirmations

Not part of the design and not measured. In each slot the locks of a node are those of the paper
level (`fit`), and each early confirmation was allowed when it came (`may_ok`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

/-- What a node keeps of locks. -/
abbrev lks (n : TodayCalls.State (nodes k c committee x)) : LockState B := n.locks
noncomputable abbrev lk (r : TodayCalls.Run (nodes k c committee x)) (v : V) (t : Nat) : LockState B := (r.state v t).locks
/-- What a node confirms at the calls from `a` to `i` of step `t + 1`. -/
noncomputable abbrev seg (r : TodayCalls.Run (nodes k c committee x)) (v : V) (t a i : Nat) : List (Write V B) := ((List.range i).drop a).filterMap (confirmed r v t)
/-- The locks on paper. -/
noncomputable abbrev stk (r : TodayCalls.Run (nodes k c committee x)) : V → Nat → Stock B := (writes r).stock (La k c committee) (lim r) (Fresh.fast k c) twoProposals r.paper
noncomputable abbrev aft (r : TodayCalls.Run (nodes k c committee x)) (v : V) (s : Nat) : Stock B := (writes r).after (La k c committee) (lim r) (Fresh.fast k c) twoProposals r.paper v s (stk r v s)
noncomputable abbrev rdy (r : TodayCalls.Run (nodes k c committee x)) (v : V) (s : Nat) : Stock B := (writes r).ready (Fresh.fast k c) v s (stk r v s)

/-! ### One call -/

/-- Confirming early is a check, or nothing. -/
theorem confirm_is (m : TodayCalls.State (nodes k c committee x)) (T : Nat) :
    (((T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T) ∧ (∃ C, pick cnt committee x.rank (lks m) m.limits (T / 4) (m.had (T / 4) (T % 4) T) = some C) ∧
      m.confirm T = { m with locks := check (addsUp k c) cnt committee x.rank (lks m) m.limits (T / 4) (m.had (T / 4) (T % 4) T) }) ∨
    (¬ ((T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T) ∨ pick cnt committee x.rank (lks m) m.limits (T / 4) (m.had (T / 4) (T % 4) T) = none) ∧ m.confirm T = m := by
  unfold TodayCalls.State.confirm
  by_cases hc : (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T
  · rcases hp : pick cnt committee x.rank (lks m) m.limits (T / 4) (m.had (T / 4) (T % 4) T) with _ | C
    · refine Or.inr ⟨Or.inr rfl, (ite_eq_left hc).trans ?_⟩
      have e : check (addsUp k c) cnt committee x.rank (lks m) m.limits (T / 4) (m.had (T / 4) (T % 4) T) = lks m := by unfold check; rw [hp]
      exact congrArg (fun l : (nodes k c committee x).keeper.State => { m with locks := l }) e
    · exact Or.inl ⟨hc, ⟨C, rfl⟩, ite_eq_left hc⟩
  · exact Or.inr ⟨Or.inl hc, ite_eq_right hc⟩

theorem check_results {last : Nat → Set (Lock B) → Nat} {size : Nat → Set V → Nat} {rank : B → Nat} {st : LockState B} {l : Limits B} {s : Nat} {W : Look V B} : (check last size committee rank st l s W).results = st.results := by
  unfold check; split <;> rfl

/-- **What a call makes of the locks**, before the node goes early. -/
theorem call_locks {v : V} {t i : Nat} {a : Call V B} (ea : (r.step v t)[i]? = some a) (en : r.within v t (i + 1) = (r.within v t i).take (t + 1) a) :
    let m := got (t + 1) (r.within v t i) a
    (a ≠ .restart → (lks m).results = (lks (r.within v t i)).results) ∧ (∀ j, (lks (r.within v t i)).results j = none → (lks m).results j = none) ∧
    (confirmed r v t i = none ∧ (lks m).locks = (lks (r.within v t i)).locks ∨
      ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ 1 ≤ (t + 1) / 4 ∧ ∃ w, confirmed r v t i = some w ∧
        pick cnt committee x.rank (lks (r.within v t i)) w.limits ((t + 1) / 4) w.votes = some w.block ∧
        (lks m).locks = (check (addsUp k c) cnt committee x.rank (lks (r.within v t i)) w.limits ((t + 1) / 4) w.votes).locks) := by
  classical
  intro m
  have sv : SameView m (r.within v t (i + 1)) := by
    rw [en]
    rcases take_cases (t + 1) (r.within v t i) a with e | ⟨-, s, -, e⟩ <;> rw [e]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact settle_view _ s
  -- a call that the node takes, from the state in which it checks
  have key : ∀ m₀ : TodayCalls.State (nodes k c committee x), lks m₀ = lks (r.within v t i) → m = m₀.confirm (t + 1) →
      (∃ a', (r.step v t)[i]? = some a' ∧ a' ≠ .restart ∧ ∀ b, a' = .block b → ¬ Refuses x (r.within v t i).known (t / 4) b) →
      (lks m).results = (lks (r.within v t i)).results ∧ (confirmed r v t i = none ∧ (lks m).locks = (lks (r.within v t i)).locks ∨
      ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ 1 ≤ (t + 1) / 4 ∧ ∃ w, confirmed r v t i = some w ∧
        pick cnt committee x.rank (lks (r.within v t i)) w.limits ((t + 1) / 4) w.votes = some w.block ∧
        (lks m).locks = (check (addsUp k c) cnt committee x.rank (lks (r.within v t i)) w.limits ((t + 1) / 4) w.votes).locks) := by
    intro m₀ e0 em hch
    have sv0 : SameView m₀ (r.within v t (i + 1)) := by
      have h1 := confirm_view m₀ (t + 1)
      rw [← em] at h1
      exact ⟨sv.1.trans h1.1, sv.2.1.trans h1.2.1, sv.2.2.1.trans h1.2.2.1, sv.2.2.2.trans h1.2.2.2⟩
    obtain ⟨r1, -, -, r4, -⟩ := sv0.reads
    have hj : (r.within v t (i + 1)).Joined (t + 1) ↔ m₀.Joined (t + 1) := by unfold TodayCalls.State.Joined; rw [sv0.2.2.2]
    have ec : confirmed r v t i = if ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ m₀.Joined (t + 1) then
        (pick cnt committee x.rank (lks m₀) m₀.limits ((t + 1) / 4) (m₀.had ((t + 1) / 4) ((t + 1) % 4) (t + 1))).map (⟨·, m₀.had ((t + 1) / 4) ((t + 1) % 4) (t + 1), m₀.limits⟩) else none := by
      unfold confirmed
      dsimp only
      rw [r1, r4, e0]
      by_cases hc : ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ m₀.Joined (t + 1)
      · rw [ite_eq_left hc]; exact ite_eq_left ⟨hch, hc.1, hj.2 hc.2⟩
      · rw [ite_eq_right hc]; exact ite_eq_right fun h => hc ⟨h.2.1, hj.1 h.2.2⟩
    rcases confirm_is m₀ (t + 1) with ⟨hc, ⟨C, hp⟩, e⟩ | ⟨hc, e⟩
    · rw [ite_eq_left hc, hp] at ec
      have e' : lks m = check (addsUp k c) cnt committee x.rank (lks m₀) m₀.limits ((t + 1) / 4) (m₀.had ((t + 1) / 4) ((t + 1) % 4) (t + 1)) := by rw [em, e]
      refine ⟨by rw [e', check_results, e0], Or.inr ⟨hc.1, hc.2.1, _, ec, by rw [← e0]; exact hp, by rw [e', e0]⟩⟩
    · rw [em, e]
      refine ⟨by rw [e0], Or.inl ⟨?_, by rw [e0]⟩⟩
      rw [ec]
      rcases hc with hc | hc
      · exact ite_eq_right hc
      · rw [hc]; split <;> rfl
  have skip : (¬ ∃ a', (r.step v t)[i]? = some a' ∧ a' ≠ .restart ∧ ∀ b, a' = .block b → ¬ Refuses x (r.within v t i).known (t / 4) b) → confirmed r v t i = none := fun h => ite_eq_right fun h' => h h'.1
  cases a with
  | restart =>
    refine ⟨fun h => absurd rfl h, fun _ _ => rfl, Or.inl ⟨skip ?_, rfl⟩⟩
    rintro ⟨a', h1, h2, -⟩
    exact h2 (Option.some.inj (h1.symm.trans ea))
  | block b =>
    by_cases hr : Refuses (nodes k c committee x).text (r.within v t i).known ((t + 1 - 1) / 4) b
    · have e : m = r.within v t i := by change got _ _ _ = _; unfold got; dsimp only; exact ite_eq_left hr
      rw [e]
      refine ⟨fun _ => rfl, fun _ h => h, Or.inl ⟨skip ?_, rfl⟩⟩
      rintro ⟨a', h1, h2, h3⟩
      exact h3 b (Option.some.inj (h1.symm.trans ea)) hr
    · obtain ⟨m₀, e0, e⟩ : ∃ m₀ : TodayCalls.State (nodes k c committee x), lks m₀ = lks (r.within v t i) ∧ m = m₀.confirm (t + 1) := by
        change ∃ m₀ : TodayCalls.State (nodes k c committee x), _ ∧ got _ _ _ = _
        unfold got
        dsimp only
        refine ⟨_, ?_, ite_eq_right hr⟩
        rfl
      obtain ⟨h1, h2⟩ := key m₀ e0 e ⟨_, ea, by simp, fun b' hb => by obtain rfl := Call.block.inj hb; exact hr⟩
      exact ⟨fun _ => h1, fun j hj => (congrFun h1 j).trans hj, h2⟩
  | vote s y X =>
    obtain ⟨m₀, e0, e⟩ : ∃ m₀ : TodayCalls.State (nodes k c committee x), lks m₀ = lks (r.within v t i) ∧ m = m₀.confirm (t + 1) := by
      change ∃ m₀ : TodayCalls.State (nodes k c committee x), _ ∧ got _ _ _ = _
      unfold got
      refine ⟨_, ?_, rfl⟩
      split <;> rfl
    obtain ⟨h1, h2⟩ := key m₀ e0 e ⟨_, ea, by simp, by simp⟩
    exact ⟨fun _ => h1, fun j hj => (congrFun h1 j).trans hj, h2⟩

/-! ### Many calls -/

/-- What is left of the results: all of them if `Q`. -/
def Res (Q : Prop) (a b : LockState B) : Prop := (Q → b.results = a.results) ∧ ∀ j, a.results j = none → b.results j = none
theorem Res.refl {Q : Prop} (a : LockState B) : Res Q a a := ⟨fun _ => rfl, fun _ h => h⟩
theorem Res.trans {Q : Prop} {a b d : LockState B} (h : Res Q a b) (h' : Res Q b d) : Res Q a d := ⟨fun q => (h'.1 q).trans (h.1 q), fun j hj => h'.2 j (h.2 j hj)⟩

theorem seg_succ {v : V} {t a i : Nat} (h : a ≤ i) : seg r v t a (i + 1) = seg r v t a i ++ (confirmed r v t i).toList := by
  unfold seg
  rw [List.range_succ, List.drop_append_of_le_length (by rw [List.length_range]; exact h), List.filterMap_append]
  congr 1
theorem seg_self {v : V} {t a : Nat} : seg r v t a a = [] := by unfold seg; rw [List.drop_of_length_le (by rw [List.length_range])]; rfl

/-- **From call `a` to call `i`**, if the node doesn't go early between. -/
theorem calls_rel {v : V} {t s a : Nat} {S : Stock B} {Q : Prop} (ht : t + 1 = 4 * s + 5 ∨ t + 1 = 4 * s + 6) (hQ : Q → .restart ∉ r.step v t)
    (R : Rel k s (lks (r.within v t a)).locks S) : ∀ i, a ≤ i → i ≤ len r v t →
      (∀ j, a ≤ j → j < i → ∀ d s', (r.step v t)[j]? = some d → Goes (got (t + 1) (r.within v t j) d) (t + 1) s' → r.within v t (j + 1) = (got (t + 1) (r.within v t j) d).settle s' → False) →
      Rel k s (lks (r.within v t i)).locks ((seg r v t a i).foldl (Stock.write (Fresh.fast k c) (s + 1)) S) ∧ S.AllowsAll cnt committee (Fresh.fast k c) (s + 1) (seg r v t a i) ∧
        Res Q (lks (r.within v t a)) (lks (r.within v t i)) := by
  intro i hai
  induction i, hai using Nat.le_induction with
  | base => intro _ _; rw [seg_self]; exact ⟨R, trivial, .refl _⟩
  | succ i hai ih =>
    intro hi no
    obtain ⟨h1, h2, h3⟩ := ih (by omega) fun j a b => no j a (by omega)
    obtain ⟨d, hd, ed, e⟩ := within_succ (r := r) (v := v) (t := t) (i := i) (by omega)
    obtain ⟨g1, g2, g3⟩ := call_locks ed e
    have e' : r.within v t (i + 1) = got (t + 1) (r.within v t i) d := by
      rcases take_cases (t + 1) (r.within v t i) d with e2 | ⟨-, s', hg, e2⟩
      · exact e.trans e2
      · exact (no i hai (Nat.lt_succ_self i) d s' ed hg (e.trans e2)).elim
    rw [seg_succ hai, List.foldl_append, allowsAll_append, e']
    have hs : (t + 1) / 4 = s + 1 := by omega
    refine ⟨?_, ⟨h2, ?_⟩, h3.trans ⟨fun q => g1 fun hr => hQ q (hr ▸ hd), g2⟩⟩
    · rcases g3 with ⟨g3, g4⟩ | ⟨-, -, w, g3, g4, g5⟩
      · rw [g3, g4]; exact h1
      · rw [g3, g5, hs]; rw [hs] at g4
        exact (h1.checked (c := c) g4).1
    · rcases g3 with ⟨g3, g4⟩ | ⟨-, -, w, g3, g4, g5⟩
      · rw [g3]; trivial
      · rw [g3]; rw [hs] at g4
        exact ⟨(h1.checked (c := c) g4).2, trivial⟩

/-- **In all other steps** the locks stay. -/
theorem calls_quiet {v : V} {t : Nat} {Q : Prop} (ht : t % 4 = 2 ∨ t % 4 = 3 ∨ t < 3) (hQ : Q → .restart ∉ r.step v t) : ∀ i ≤ len r v t,
    (lks (r.within v t i)).locks = (lk r v t).locks ∧ Res Q (lk r v t) (lks (r.within v t i)) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl, .refl _⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h3⟩ := ih (by omega)
    obtain ⟨d, hd, ed, e⟩ := within_succ (r := r) (v := v) (t := t) (i := i) (by omega)
    obtain ⟨g1, g2, g3⟩ := call_locks ed e
    have e' : r.within v t (i + 1) = got (t + 1) (r.within v t i) d := by
      rcases take_cases (t + 1) (r.within v t i) d with e2 | ⟨-, s', hg, e2⟩
      · exact e.trans e2
      · have := hg.time; omega
    rw [e']
    refine ⟨?_, h3.trans ⟨fun q => g1 fun hr => hQ q (hr ▸ hd), g2⟩⟩
    rcases g3 with ⟨-, g4⟩ | ⟨g3, g4, -⟩
    · exact g4.trans h1
    · omega

theorem step_quiet {v : V} {t : Nat} {Q : Prop} (ht : t % 4 = 2 ∨ t % 4 = 3 ∨ t < 2) (hQ : Q → .restart ∉ r.step v t) :
    (lk r v (t + 1)).locks = (lk r v t).locks ∧ Res Q (lk r v t) (lk r v (t + 1)) := by
  have h := calls_quiet (r := r) (v := v) (t := t) (Q := Q) (by omega) hQ (len r v t) le_rfl
  rcases state_succ (r := r) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show lk r v (t + 1) = (r.state v (t + 1)).locks from rfl, e]
  · rcases act_cases (r.within v t (len r v t)) (t + 1) with ⟨e, -⟩ | ⟨-, s, h', -⟩ | ⟨-, s, h', -⟩
    · rw [e]; exact h
    all_goals omega
  · exact h

theorem lk_first (v : V) : ∀ t ≤ 2, (lk r v t).locks = ∅ ∧ ∀ j, (lk r v t).results j = none := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨rfl, fun _ => rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := step_quiet (r := r) (v := v) (t := t) (Q := False) (by omega) False.elim
    exact ⟨h3.trans h1, fun j => h4.2 j (h2 j)⟩

/-! ### The vote -/

theorem no_restart' {v : V} {s d t : Nat} (h : v ∈ r.upTo s d) (h1 : 4 * s ≤ t) (h2 : t < 4 * s + d) : .restart ∉ r.step v t := fun hr => h.2 (t + 1) (by omega) (by omega) (step_restart.1 hr)

/-- After an early vote a node has voted, or has restarted. -/
theorem done {v : V} {s a : Nat} (ha : (r.within v (4 * s + 4) a).voted = s + 1) : ∀ j ≥ a, (r.within v (4 * s + 4) j).voted = s + 1 ∨ (r.within v (4 * s + 4) j).since = 4 * s + 5 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact Or.inl ha
  | succ j _ ih =>
    rcases Nat.lt_or_ge j (len r v (4 * s + 4)) with hj | hj
    swap
    · rw [within_len (hj.trans (Nat.le_succ j)), ← within_len hj]; exact ih
    obtain ⟨d, -, -, e⟩ := within_succ hj
    rcases take_cases (4 * s + 4 + 1) (r.within v (4 * s + 4) j) d with e' | ⟨-, s', hg, e'⟩ <;> rw [e, e']
    · by_cases hr : d = .restart
      · subst hr; exact Or.inr rfl
      · obtain ⟨e1, e2, -⟩ := got_same (4 * s + 4 + 1) (r.within v (4 * s + 4) j) hr
        rw [e1, e2]; exact ih
    · have := hg.time
      obtain rfl : s' = s := by omega
      exact Or.inl rfl
theorem done_no {v : V} {s j : Nat} (h : (r.within v (4 * s + 4) j).voted = s + 1 ∨ (r.within v (4 * s + 4) j).since = 4 * s + 5) {d : Call V B} {s' : Nat}
    (hg : Goes (got (4 * s + 4 + 1) (r.within v (4 * s + 4) j) d) (4 * s + 4 + 1) s') : False := by
  obtain rfl : s' = s := by have := hg.time; omega
  by_cases hr : d = .restart
  · subst hr
    have : 4 * s' + 4 + 1 ≤ _ := hg.joined.2
    omega
  · obtain ⟨e1, e2, -⟩ := got_same (4 * s' + 4 + 1) (r.within v (4 * s' + 4) j) hr
    rcases h with h1 | h1
    · exact hg.first (e1.trans h1)
    · have := hg.joined.2
      rw [e2, h1] at this; omega

theorem writes_one {v : V} {s n : Nat} (h : untilVote r v (s + 1) = n) (hn : n ≤ len r v (4 * s + 4)) : writes r v (s + 1) 1 = seg r v (4 * s + 4) 0 n := by
  unfold writes
  dsimp only
  rw [ite_eq_left rfl, h]
  unfold seg
  rw [List.drop_zero, List.take_range, show min n (r.step v (4 * (s + 1))).length = n from Nat.min_eq_left hn]
  rfl
theorem writes_two {v : V} {s n : Nat} (h : untilVote r v (s + 1) = n) : writes r v (s + 1) 2 = seg r v (4 * s + 4) n (len r v (4 * s + 4)) ++ seg r v (4 * s + 5) 0 (len r v (4 * s + 5)) := by
  unfold writes
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left rfl, h]
  rfl

/-- What the locks of node `v` are 2 delays into slot `s`. -/
structure Fit (r : TodayCalls.Run (nodes k c committee x)) (v : V) (s : Nat) : Prop where
  rel : Rel k s (lk r v (4 * s + 2)).locks (stk r v s)
  results : ∀ i < s, s ≤ i + k → (∀ i' < s, i < i' → r.paper.result v i' ≠ none) → (lk r v (4 * s + 2)).results i = r.paper.result v i
  late : ∀ i ≥ s, (lk r v (4 * s + 2)).results i = none

/-- **Until the vote of slot `s + 1`.** -/
theorem until_vote (h : r.Follows) {v : V} {s : Nat} (F : Fit r v s) :
    (stk r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (writes r v (s + 1) 1) ∧
    (v ∈ r.paper.up s 5 → ∃ m : TodayCalls.State (nodes k c committee x), SameView m (r.voting v s) ∧ r.voting v s = m.settle s ∧ (v ∈ r.early (s + 1) → Goes m (4 * s + 5) s) ∧ Rel k s (lks m).locks (rdy r v s)) ∧
    Rel k s (lk r v (4 * s + 5)).locks ((seg r v (4 * s + 4) (untilVote r v (s + 1)) (len r v (4 * s + 4))).foldl (Stock.write (Fresh.fast k c) (s + 1)) (aft r v s)) ∧
    (aft r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (seg r v (4 * s + 4) (untilVote r v (s + 1)) (len r v (4 * s + 4))) ∧
    Res (v ∈ r.upTo s 6) (lk r v (4 * s + 2)) (lk r v (4 * s + 5)) := by
  classical
  -- up to the slot
  obtain ⟨a1, a2⟩ := step_quiet (r := r) (v := v) (t := 4 * s + 2) (Q := v ∈ r.upTo s 6) (by omega) fun hu => no_restart' hu (by omega) (by omega)
  obtain ⟨b1, b2⟩ := step_quiet (r := r) (v := v) (t := 4 * s + 3) (Q := v ∈ r.upTo s 6) (by omega) fun hu => no_restart' hu (by omega) (by omega)
  have R0 : Rel k s (lks (r.within v (4 * s + 4) 0)).locks (stk r v s) := by
    have e : (lks (r.within v (4 * s + 4) 0)).locks = (lk r v (4 * s + 2)).locks := b1.trans a1
    rw [e]; exact F.rel
  have res0 := a2.trans b2
  have hQ : v ∈ r.upTo s 6 → .restart ∉ r.step v (4 * s + 4) := fun hu => no_restart' hu (by omega) (by omega)
  -- what the vote does
  have settle : ∀ m : TodayCalls.State (nodes k c committee x), SameView m (r.voting v s) → v ∈ r.paper.up s 5 → Rel k s (lks m).locks (rdy r v s) →
      Rel k s (lks (m.settle s)).locks (aft r v s) := by
    intro m sv hu R
    obtain ⟨r1, r2, -⟩ := sv.reads
    have hv : m.view s = r.paper.used twoProposals v s := by
      rw [← r2, view_eq h hu]
      exact (used_view (P := Today.goldilocks k c committee x.rank (lim r) r.paper.domain) hu).symm
    have e : aft r v s = (rdy r v s).voted (La k c committee) (lim r) v s (r.paper.used twoProposals v s) := ite_eq_left hu
    rw [e, ← hv]
    refine R.vote (l := m.limits) ?_
    change (r.knows v (m.view s).time).limits x.record = _
    rw [← r1, show (m.view s).time = 4 * s + 5 from rfl]
    unfold Run.knows; rw [at_vote]; rfl
  rcases voting_cases (r := r) v s with ⟨i, hi, h1, h2, e, he⟩ | ⟨h1, e, he⟩
  · -- it goes early at call `i`
    have hn : untilVote r v (s + 1) = i + 1 := by
      unfold untilVote
      rw [dite_eq_left ⟨i + 1, h2⟩]
      exact (Nat.find_eq_iff _).2 ⟨h2, fun j hj => h1 j (by omega)⟩
    obtain ⟨d, hd, ed, e1⟩ := within_succ hi
    obtain ⟨hg, e2⟩ : Goes (got (4 * s + 4 + 1) (r.within v (4 * s + 4) i) d) (4 * s + 5) s ∧ r.within v (4 * s + 4) (i + 1) = (got (4 * s + 4 + 1) (r.within v (4 * s + 4) i) d).settle s := by
      rcases take_cases (4 * s + 4 + 1) (r.within v (4 * s + 4) i) d with e' | ⟨-, s', hg, e'⟩
      · rw [e1, e'] at h2
        by_cases hr : d = .restart
        · subst hr; cases h2
        · exact absurd ((got_same _ _ hr).1.symm.trans h2) (h1 i le_rfl)
      · obtain rfl : s' = s := by have := hg.time; omega
        exact ⟨hg, e1.trans e'⟩
    set m := got (4 * s + 4 + 1) (r.within v (4 * s + 4) i) d with hm
    have hu : v ∈ r.paper.up s 5 := Or.inr ⟨rfl, he⟩
    obtain ⟨c1, c2, c3⟩ := calls_rel (r := r) (S := stk r v s) (Q := v ∈ r.upTo s 6) (Or.inl rfl) hQ R0 i (Nat.zero_le i) hi.le fun j _ hj d' s' _ hg' e' => by
      refine h1 (j + 1) (by omega) ?_
      rw [e']
      have := hg'.time
      change s' + 1 = s + 1; omega
    obtain ⟨g1, g2, g3⟩ := call_locks ed e1
    have Rm : Rel k s (lks m).locks (rdy r v s) ∧ (stk r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (writes r v (s + 1) 1) := by
      change Rel k s _ ((writes r v (s + 1) 1).foldl _ _) ∧ _
      rw [writes_one hn hi, seg_succ (Nat.zero_le i), List.foldl_append, allowsAll_append]
      have hs : (4 * s + 4 + 1) / 4 = s + 1 := by omega
      rcases g3 with ⟨g3, g4⟩ | ⟨-, -, w, g3, g4, g5⟩
      · rw [g3, g4]; exact ⟨c1, c2, trivial⟩
      · rw [g3, g5]; rw [hs] at g4 ⊢
        have := c1.checked (c := c) g4
        exact ⟨this.1, c2, this.2, trivial⟩
    have sv : SameView m (r.voting v s) := by rw [e, e2]; exact settle_view m s
    have R1 : Rel k s (lks (r.within v (4 * s + 4) (i + 1))).locks (aft r v s) := by rw [e2]; exact settle m sv hu Rm.1
    obtain ⟨d1, d2, d3⟩ := calls_rel (r := r) (S := aft r v s) (Q := v ∈ r.upTo s 6) (Or.inl rfl) hQ R1 (len r v (4 * s + 4)) hi le_rfl fun j hj _ d' s' _ hg' _ => done_no (done h2 j hj) hg'
    have e5 : lk r v (4 * s + 5) = lks (r.within v (4 * s + 4) (len r v (4 * s + 4))) := by
      rcases state_succ (r := r) v (4 * s + 4) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show lk r v (4 * s + 5) = (r.state v (4 * s + 4 + 1)).locks from rfl, e]
      rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e, -⟩ | ⟨hj, s', ht, h3, -⟩ | ⟨-, s', ht, -⟩
      · rw [e]
      · obtain rfl : s' = s := by omega
        rcases done h2 _ hi with h4 | h4
        · exact absurd h4 h3
        · have := hj.2; omega
      · omega
    rw [hn, e5]
    refine ⟨Rm.2, fun _ => ⟨m, sv, e.trans e2, fun _ => hg, Rm.1⟩, d1, d2, res0.trans (c3.trans (Res.trans ⟨fun q => ?_, g2⟩ (Res.trans (b := lks (m.settle s)) (.refl (lks m)) (e2 ▸ d3))))⟩
    exact g1 fun hr => hQ q (hr ▸ hd)
  · -- it does not
    have hn : untilVote r v (s + 1) = len r v (4 * s + 4) := by
      unfold untilVote
      exact dite_eq_right fun ⟨j, hj⟩ => h1 j hj
    obtain ⟨c1, c2, c3⟩ := calls_rel (r := r) (S := stk r v s) (Q := v ∈ r.upTo s 6) (Or.inl rfl) hQ R0 (len r v (4 * s + 4)) (Nat.zero_le _) le_rfl fun j _ hj d' s' _ hg' e' => by
      refine h1 (j + 1) ?_
      rw [e']
      have := hg'.time
      change s' + 1 = s + 1; omega
    rw [hn, seg_self, writes_one hn le_rfl]
    have eR : rdy r v s = (seg r v (4 * s + 4) 0 (len r v (4 * s + 4))).foldl (Stock.write (Fresh.fast k c) (s + 1)) (stk r v s) := by
      change (writes r v (s + 1) 1).foldl _ _ = _; rw [writes_one hn le_rfl]
    rw [← eR] at c1
    by_cases hu : v ∈ r.paper.up s 5
    · have hu' := hu.resolve_right fun h' => he h'.2
      have hj := up_joined h (v := v) (t := 4 * s + 4) (s := s) (d := 5) rfl (by omega) (by omega) hu'
      have e1 := ((state_succ (r := r) v (4 * s + 4)).resolve_right fun h' => h'.1 (hu'.1 _ (by omega) (by omega))).2
      have e2 : r.voting v s = (r.within v (4 * s + 4) (len r v (4 * s + 4))).settle s := by
        rw [e]
        refine e1.trans ?_
        rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨-, h2, -⟩ | ⟨-, s', ht, -, e2⟩ | ⟨-, s', ht, -⟩
        · exact absurd ((h2 hj (by omega)).trans (by omega)) (h1 _)
        · obtain rfl : s' = s := by omega
          exact e2
        · omega
      have sv : SameView (r.within v (4 * s + 4) (len r v (4 * s + 4))) (r.voting v s) := by rw [e2]; exact settle_view _ s
      have e5 : lk r v (4 * s + 5) = lks ((r.within v (4 * s + 4) (len r v (4 * s + 4))).settle s) := by rw [← e2, e]
      rw [e5]
      exact ⟨c2, fun _ => ⟨_, sv, e2, fun h' => absurd h' he, c1⟩, settle _ sv hu c1, trivial, res0.trans (c3.trans (.refl (lks (r.within v (4 * s + 4) (len r v (4 * s + 4))))))⟩
    · have e5 : lk r v (4 * s + 5) = lks (r.within v (4 * s + 4) (len r v (4 * s + 4))) := by
        rcases state_succ (r := r) v (4 * s + 4) with ⟨hup, e⟩ | ⟨-, e⟩ <;> rw [show lk r v (4 * s + 5) = (r.state v (4 * s + 4 + 1)).locks from rfl, e]
        rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e, -⟩ | ⟨hj, -⟩ | ⟨-, s', ht, -⟩
        · rw [e]
        · have := joined_up h hup hj
          rw [show (4 * s + 4 + 1) / 4 - 1 = s by omega, show 4 * s + 4 + 1 - 4 * s = 5 by omega] at this
          exact absurd (Or.inl this) hu
        · omega
      rw [e5, show aft r v s = rdy r v s from ite_eq_right hu]
      exact ⟨c2, fun h' => absurd h' hu, c1, trivial, res0.trans c3⟩

/-- **Until the count.** -/
noncomputable abbrev atc (r : TodayCalls.Run (nodes k c committee x)) (v : V) (s : Nat) : Stock B := (writes r v (s + 1) 2).foldl (Stock.write (Fresh.fast k c) (s + 1)) (aft r v s)
theorem until_count (h : r.Follows) {v : V} {s : Nat} (F : Fit r v s) :
    Rel k s (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))).locks (atc r v s) ∧ (aft r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (writes r v (s + 1) 2) ∧
      Res (v ∈ r.upTo s 6) (lk r v (4 * s + 2)) (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) := by
  obtain ⟨-, -, a1, a2, a3⟩ := until_vote h F
  obtain ⟨b1, b2, b3⟩ := calls_rel (r := r) (v := v) (a := 0) (Q := v ∈ r.upTo s 6) (Or.inr rfl) (fun hu => no_restart' hu (by omega) (by omega)) a1 (len r v (4 * s + 5)) (Nat.zero_le _) le_rfl
    fun j _ _ d s' _ hg _ => by have := hg.time; omega
  unfold atc
  rw [writes_two rfl, List.foldl_append, allowsAll_append]
  exact ⟨b1, ⟨a2, b2⟩, a3.trans b3⟩

/-! ### The count -/

section
variable {P : TodayCalls.Parts V B} {r : TodayCalls.Run P}
/-- What a node writes down when it counts is what the chain writes down. -/
theorem count_reads' {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) : (r.state v (4 * s + 6)).had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) ∧
    by' ((r.state v (4 * s + 6)).votes s) (4 * s + 6) = r.paper.seen v s 6 := by
  obtain ⟨a1, a2⟩ := later_state (r := r) v (show 4 * s + 2 ≤ 4 * s + 6 by omega)
  refine ⟨had_look v (by omega) (by omega) a1 (a2 fun τ a b => hu.2 τ (by omega) b) (at_id (by omega)), ?_⟩
  change _ = by' ((r.at v (4 * s + 6)).votes s) (4 * s + 6)
  rw [at_id (by omega)]
/-- A node that is up counts after its last call. -/
theorem counts_then (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) : r.state v (4 * s + 6) = (r.within v (4 * s + 5) (len r v (4 * s + 5))).count s := by
  have hj := up_joined h (v := v) (t := 4 * s + 5) (s := s) (d := 6) rfl (by omega) (by omega) hu
  have e1 := ((state_succ (r := r) v (4 * s + 5)).resolve_right fun h' => h'.1 (hu.1 _ (by omega) (by omega))).2
  rw [show 4 * s + 6 = 4 * s + 5 + 1 by omega, e1]
  rcases act_cases (r.within v (4 * s + 5) (len r v (4 * s + 5))) (4 * s + 5 + 1) with ⟨-, -, h2⟩ | ⟨-, s', ht, -⟩ | ⟨-, s', ht, e2⟩
  · exact absurd (by omega) (h2 hj)
  · omega
  · obtain rfl : s' = s := by omega
    exact e2
end

theorem lim_id' {v : V} {t : Nat} (h : t % 4 ≠ 1) : lim r v t = (r.state v t).limits := by unfold lim Run.knows; rw [at_id h]; rfl

theorem count_write (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s 6) :
    lk r v (4 * s + 6) = (keeper cnt committee k (La k c committee).writes).write (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) (lim r v (4 * s + 6)) s (r.paper.notes v s) := by
  have h3 := counts_then h hu
  have h1 : SameView (r.within v (4 * s + 5) (len r v (4 * s + 5))) (r.state v (4 * s + 6)) := succ_view v _
  set m := r.within v (4 * s + 5) (len r v (4 * s + 5))
  obtain ⟨r1, -, -, r4, -⟩ := h1.reads
  obtain ⟨a1, a2⟩ := count_reads' hu
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans a1
  have a2 : by' (m.votes s) (4 * s + 6) = r.paper.seen v s 6 := by rw [← a2, h1.1]
  have hr : r.paper.result v s = (m.count s).result := by rw [← h3]; exact ite_eq_left hu
  have e : lk r v (4 * s + 6) = (keeper cnt committee k (La k c committee).writes).write (lks m) m.limits s ⟨(m.had s 2 (4 * s + 6)).resolved, by' (m.votes s) (4 * s + 6), (m.count s).result⟩ := congrArg TodayCalls.State.locks h3
  rw [a1, a2, ← hr, ← r1] at e
  rw [lim_id' (by omega)]
  exact e

/-- What a node writes down of its counts is what the chain writes down, as far as its new locks depend on it. -/
theorem count_past {v : V} {s : Nat} (F : Fit r v s) (h : r.Follows) (hu : v ∈ r.upTo s 6) (H : Set (Lock B)) :
    (La k c committee).writes s (LockState.past (lks (r.within v (4 * s + 5) (len r v (4 * s + 5)))) s (r.paper.notes v s)) H = (La k c committee).writes s (fun i _ => r.paper.notes v i) H := by
  refine (NodeToday.todayRecent V B _ committee k c s _ _ _ (by simp [LockState.past]) fun i h1 h2 h3 => ?_).symm
  rcases h1.eq_or_lt with rfl | h1
  · simp [LockState.past]
  · simp only [LockState.past, ite_eq_right h1.ne]
    rw [(until_count h F).2.2.1 hu]
    exact (F.results i h1 (by omega) fun i' h4 h5 => h3 i' h4.le h5).symm

/-- **The locks of a node are those of the paper level**, slot by slot. -/
theorem fit (h : r.Follows) (hk : 1 ≤ k) (v : V) : ∀ s, Fit r v s := by
  classical
  intro s
  induction s with
  | zero =>
    obtain ⟨h1, h2⟩ := lk_first (r := r) v 2 le_rfl
    refine ⟨?_, fun _ h => absurd h (Nat.not_lt_zero _), fun i _ => h2 i⟩
    rw [show (lk r v (4 * 0 + 2)).locks = ∅ from h1]
    exact ⟨fun _ => ⟨fun h => h.elim, fun ⟨⟨_, _, h⟩, _⟩ => h.elim⟩, fun _ => ⟨fun h => h.elim, fun h => h.1.elim⟩, fun _ => ⟨fun h => h.elim, fun h => h.1.elim⟩, fun _ h => h.elim⟩
  | succ s F =>
    obtain ⟨R, -, f1, f2⟩ := until_count h F
    set st := lks (r.within v (4 * s + 5) (len r v (4 * s + 5))) with hst
    have eS : stk r v (s + 1) = tally k c committee (lim r v (4 * s + 6)) s (fun i _ => r.paper.notes v i) (r.paper.result v s) (atc r v s) := rfl
    have hsound : (La (B := B) k c committee).writes.Sound k := sound_ok
    by_cases hu : v ∈ r.upTo s 6
    · have e6 := count_write h hu
      rw [← hst] at e6
      have e6r : (lk r v (4 * s + 6)).results = fun i => if i = s then r.paper.result v s else if s < i + k then st.results i else none := by rw [e6]; rfl
      refine ⟨?_, fun i hi hk' hn => ?_, fun i hi => ?_⟩
      · change Rel k (s + 1) (lk r v (4 * s + 6)).locks _
        rw [eS, e6]
        rcases h0 : r.paper.result v s with _ | b
        · have e : ((keeper cnt committee k (La k c committee).writes).write st (lim r v (4 * s + 6)) s (r.paper.notes v s) : LockState B).locks = st.locks := ite_eq_left h0
          rw [e]
          exact R.idle hk h0
        · exact R.counted hsound h0 fun H => count_past F h hu H
      · change (lk r v (4 * s + 6)).results i = _
        rw [e6r]
        dsimp only
        split
        · next h => rw [h]
        · rw [ite_eq_left (by omega), f1 hu]
          exact F.results i (by omega) (by omega) fun i' h1 h2 => hn i' (by omega) h2
      · change (lk r v (4 * s + 6)).results i = _
        rw [e6r]
        dsimp only
        rw [ite_eq_right (by omega)]
        split
        · rw [f1 hu]; exact F.late i (by omega)
        · rfl
    · have h0 : r.paper.result v s = none := ite_eq_right hu
      have e6 : lk r v (4 * s + 6) = st := by
        rcases state_succ (r := r) v (4 * s + 5) with ⟨hu', e⟩ | ⟨-, e⟩ <;> rw [show lk r v (4 * s + 6) = (r.state v (4 * s + 5 + 1)).locks from rfl, e]
        rcases act_cases (r.within v (4 * s + 5) (len r v (4 * s + 5))) (4 * s + 5 + 1) with ⟨e, -⟩ | ⟨-, s', ht, -⟩ | ⟨hj, -⟩
        · rw [e]
        · omega
        · have := joined_up h hu' hj
          rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega, show 4 * s + 5 + 1 - 4 * s = 6 by omega] at this
          exact absurd this hu
      refine ⟨?_, fun i hi hk' hn => ?_, fun i hi => ?_⟩
      · change Rel k (s + 1) (lk r v (4 * s + 6)).locks _
        rw [eS, e6, h0]
        exact R.idle hk h0
      · change (lk r v (4 * s + 6)).results i = _
        rw [e6]
        by_cases his : i = s
        · rw [his, h0]; exact f2 s (F.late s le_rfl)
        · exact absurd h0 (hn s (Nat.lt_succ_self s) (by omega))
      · change (lk r v (4 * s + 6)).results i = _
        rw [e6]; exact f2 i (F.late i (by omega))

/-- **Each early confirmation was allowed when it came.** -/
theorem may_ok (h : r.Follows) (hk : 1 ≤ k) (v : V) (s : Nat) :
    (stk r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (writes r v (s + 1) 1) ∧ (aft r v s).AllowsAll cnt committee (Fresh.fast k c) (s + 1) (writes r v (s + 1) 2) :=
  ⟨(until_vote h (fit h hk v s)).1, (until_count h (fit h hk v s)).2.1⟩

end Consensus.Layers.Optimistic.Link
end
