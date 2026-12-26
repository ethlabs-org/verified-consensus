module
public import ConsensusLeanTest.Layers.Check.TodayCallsOccurs
public import ConsensusLeanTest.Layers.Optimistic.NodesLevel

@[expose] public section

/-! # A run of nodes that confirm a block early

Not part of the design and not measured. The run meets all rules and all that is assumed of a run
(`confirmOccurs`). Both nodes vote early for the block of slot 1. Each confirms it in the next
delay, when the vote of the other comes in. -/

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace Consensus.Layers.Optimistic.Both

open Chain Finality Framed Node TodayCalls TodayCalls.Two

/-! ### The run -/

noncomputable abbrev Pn : TodayCalls.Parts N2 Bl := nodes 2 2 (fun _ => Set.univ) text

def calls (v : N2) (t : Nat) : List (Call N2 Bl) :=
  if t = 2 then [.vote 0 0 0]
  else if t = 5 then if v = 0 then [.vote 1 0 1] else [.block 1, .vote 1 1 1]
  else if t = 6 then [.vote 1 (1 - v) 1]
  else []

noncomputable def run : TodayCalls.Run Pn where
  honest := Set.univ
  up _ t := t ≤ 6
  voters s := if s = 0 then {0} else if s = 1 then Set.univ else ∅
  others _ := ∅
  vote s _ := if s = 0 then 0 else 1
  leaders s := if s = 1 then {(0, text.proposal 1)} else ∅
  own v t := if v = 0 ∧ t = 4 then some 1 else none
  signs _ t := {p | t = 3 ∧ p = (1, 0)}
  calls := calls

/-- Both sign to finalize genesis, which block 1 has justified. -/
def finals (_ : N2) (t : Nat) : Set (Nat × Bl) := {p | t = 5 ∧ p = (1, 0)}

theorem steps (v : N2) (t : Nat) : run.step v t = (if v = 0 ∧ t = 4 then [.block 1] else []) ++ calls v (t + 1) := by
  unfold Run.step run
  dsimp only
  split <;> rfl
theorem step4 (v : N2) : run.step v 4 = [.block 1, .vote 1 v 1] := by
  rw [steps]
  rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;> rfl
theorem step5 (v : N2) : run.step v 5 = [.vote 1 (1 - v) 1] := by rw [steps]; simp [calls]

/-! ### What the nodes have -/

def none' : Nat → Set ((N2 × Bl) × Nat) := fun _ => ∅
def V2 : Nat → Set ((N2 × Bl) × Nat) := Function.update none' 0 {((0, 0), 2)}
def V5 (v : N2) : Nat → Set ((N2 × Bl) × Nat) := Function.update V2 1 {((v, 1), 5)}
def V6 (v : N2) : Nat → Set ((N2 × Bl) × Nat) := Function.update (V5 v) 1 {((1 - v, 1), 6), ((v, 1), 5)}
def came5 : Bl → Nat := Function.update (fun _ => 0) 1 5

theorem has0 (v : N2) : has (run.state v 0) = (none', K0, fun _ => 0, 0) := rfl
theorem has1 (v : N2) : has (run.state v 1) = (none', K0, fun _ => 0, 0) := by
  rw [has_succ, steps, has0]; simp [calls]
theorem has2 (v : N2) : has (run.state v 2) = (V2, K0, fun _ => 0, 0) := by
  rw [has_succ, steps, has1]
  rw [show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls v (1 + 1) = [.vote 0 0 0] by simp [calls]]
  change onCall text 2 (none', K0, fun _ => 0, 0) (.vote 0 0 0) = _
  rw [on_vote (by decide) fun Y i (h : _ ∈ (∅ : Set ((N2 × Bl) × Nat))) => h]
  exact congrArg (fun S => (Function.update none' 0 S, K0, fun _ => 0, 0)) (insert_empty_eq _)
theorem has4 (v : N2) : has (run.state v 4) = (V2, K0, fun _ => 0, 0) := by
  rw [has_succ, steps, has_succ, steps, has2]; simp [calls]

theorem fresh1 : ¬ Refuses text K0 ((5 - 1) / 4) 1 := by
  rintro (h | h | h | h)
  · exact absurd (Set.mem_singleton_iff.1 h) (by decide)
  · exact h fun b hb => by change b = 0; revert hb; revert b; decide
  · exact h (by decide)
  · exact absurd h (by decide)
theorem on1 : onCall text 5 (V2, K0, fun _ => 0, 0) (.block 1) = (V2, K1, came5, 0) := by
  rw [on_block fresh1]
  change (V2, learn text K0 1, _, _) = _
  rw [learn1]; rfl
theorem on2 (v : N2) : onCall text 5 (V2, K1, came5, 0) (.vote 1 v 1) = (V5 v, K1, came5, 0) := by
  rw [on_vote (by decide) fun Y i (h : _ ∈ (∅ : Set ((N2 × Bl) × Nat))) => h]
  exact congrArg (fun S => (Function.update V2 1 S, K1, came5, 0)) (insert_empty_eq _)
theorem has5 (v : N2) : has (run.state v 5) = (V5 v, K1, came5, 0) := by
  rw [has_succ, step4, has4]
  change onCall text 5 (onCall text 5 (V2, K0, fun _ => 0, 0) (.block 1)) (.vote 1 v 1) = _
  rw [on1, on2]
theorem not_self : ∀ v : N2, 1 - v ≠ v := by decide
theorem on3 (v : N2) : onCall text 6 (V5 v, K1, came5, 0) (.vote 1 (1 - v) 1) = (V6 v, K1, came5, 0) := by
  rw [on_vote (by decide) fun Y i h => ?_]
  · change (Function.update (V5 v) 1 (insert _ (V5 v 1)), _) = _
    rw [show V5 v 1 = {((v, 1), 5)} from Function.update_self ..]; rfl
  · change _ ∈ V5 v 1 at h
    rw [show V5 v 1 = {((v, 1), 5)} from Function.update_self ..] at h
    exact not_self v (congrArg (fun y => y.1.1) h)

/-! ### No lock before both votes are in -/

/-- All votes of the slot of time `t` are of one sender. -/
def Few (S : Nat → Set ((N2 × Bl) × Nat)) (t : Nat) : Prop := ∃ w, ∀ y ∈ S (t / 4), y.1.1 = w
abbrev NoLocks (n : TodayCalls.State Pn) : Prop := LockState.locks (B := Bl) n.locks = ∅

theorem few_pick {n : TodayCalls.State Pn} {t : Nat} (h : Few n.votes t) (st : LockState Bl) (l : Limits Bl) :
    pick (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) text.rank st l (t / 4) (n.had (t / 4) (t % 4) t) = none := by
  obtain ⟨w, hw⟩ := h
  refine dite_eq_right ?_
  rintro ⟨C, ⟨-, h, -⟩, -⟩
  change 3 * (Set.univ : Set N2).ncard ≤ 4 * (backers (n.had (t / 4) (t % 4) t) C ∩ Set.univ).ncard at h
  have h1 : (backers (n.had (t / 4) (t % 4) t) C ∩ Set.univ).ncard ≤ ({w} : Set N2).ncard :=
    Set.ncard_le_ncard (fun u ⟨⟨X, ⟨⟨i, _, hi⟩, _⟩, _⟩, _⟩ => hw _ hi) (Set.toFinite _)
  rw [Set.ncard_singleton] at h1
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega
theorem few_confirm {n : TodayCalls.State Pn} {t : Nat} (h : Few n.votes t) : n.confirm t = n := by
  have e : ∀ (st : LockState Bl) (l : Limits Bl), check (addsUp 2 2) (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) text.rank st l (t / 4) (n.had (t / 4) (t % 4) t) = st := fun st l => by
    unfold check
    rw [few_pick h st l]
  unfold TodayCalls.State.confirm
  by_cases hc : (t % 4 = 1 ∨ t % 4 = 2) ∧ n.Joined t
  · exact (ite_eq_left hc).trans (congrArg (fun l : Pn.keeper.State => { n with locks := l }) (e n.locks n.limits))
  · exact ite_eq_right hc
theorem settle_none {n : TodayCalls.State Pn} (h : NoLocks n) (s : Nat) : NoLocks (n.settle s) :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨L, hL, _⟩ => by
    rw [show LockState.locks (B := Bl) n.locks = ∅ from h] at hL; exact hL
theorem got_none {n : TodayCalls.State Pn} {t : Nat} {d : Call N2 Bl} (h : NoLocks n) (hf : Few (onCall text t (has n) d).1 t) : NoLocks (got t n d) := by
  have hg : Few (got t n d).votes t := by
    have e : has (n.take t d) = has (got t n d) := by
      rcases take_cases t n d with e | ⟨-, s, -, e⟩ <;> rw [e]
      exact has_view (settle_view _ s)
    rw [has_take] at e
    rw [show (got t n d).votes = _ from (congrArg Prod.fst e).symm]; exact hf
  cases d with
  | restart => exact h
  | block b =>
    by_cases hr : Refuses Pn.text n.known ((t - 1) / 4) b
    · unfold got; dsimp only; rw [ite_eq_left hr]; exact h
    · unfold got at hg ⊢
      dsimp only at hg ⊢
      rw [ite_eq_right hr] at hg ⊢
      rw [(confirm_view _ t).1] at hg
      rw [few_confirm hg]; exact h
  | vote s y X =>
    unfold got at hg ⊢
    dsimp only at hg ⊢
    rw [(confirm_view _ t).1] at hg
    rw [few_confirm hg]
    split <;> exact h
theorem take_none {n : TodayCalls.State Pn} {t : Nat} {d : Call N2 Bl} (h : NoLocks n) (hf : Few (onCall text t (has n) d).1 t) : NoLocks (n.take t d) := by
  rcases take_cases t n d with e | ⟨-, s, -, e⟩ <;> rw [e]
  · exact got_none h hf
  · exact settle_none (got_none h hf) s
theorem act_none {n : TodayCalls.State Pn} {t : Nat} (ht : t % 4 ≠ 2 ∨ t < 4) (h : NoLocks n) : NoLocks (n.act t) := by
  rcases act_cases n t with ⟨e, -⟩ | ⟨-, s, -, -, e⟩ | ⟨-, s, h', -⟩
  · rw [e]; exact h
  · rw [e]; exact settle_none h s
  · omega
theorem next_none {v : N2} {t : Nat} (ht : (t + 1) % 4 ≠ 2 ∨ t + 1 < 4) (h : NoLocks ((run.step v t).foldl (TodayCalls.State.take (t + 1)) (run.state v t))) : NoLocks (run.state v (t + 1)) := by
  have e := within_len (r := run) (v := v) (t := t) le_rfl
  rcases state_succ (r := run) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · refine act_none ht ?_
    unfold Run.within len; rw [List.take_length]; exact h
  · unfold Run.within len; rw [List.take_length]; exact h

theorem few2 (t : Nat) : Few V2 t := ⟨0, fun y hy => by
  unfold V2 at hy
  by_cases h : t / 4 = 0
  · rw [h, Function.update_self] at hy; rw [Set.mem_singleton_iff.1 hy]
  · rw [Function.update_of_ne h] at hy; exact hy.elim⟩
theorem few5 (v : N2) : Few (V5 v) 5 := ⟨v, fun y hy => by
  rw [show V5 v (5 / 4) = {((v, 1), 5)} from Function.update_self ..] at hy; rw [Set.mem_singleton_iff.1 hy]⟩

theorem none4 (v : N2) : NoLocks (run.state v 4) := by
  have h1 : NoLocks (run.state v 1) := next_none (Or.inl (by decide)) (by rw [steps]; simp only [calls]; simp; rfl)
  have h2 : NoLocks (run.state v 2) := next_none (Or.inr (by decide)) (by
    rw [steps, show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls v (1 + 1) = [.vote 0 0 0] by simp [calls]]
    change NoLocks ((run.state v 1).take 2 (.vote 0 0 0))
    refine take_none h1 ?_
    have e : has (run.state v 2) = onCall text 2 (has (run.state v 1)) (.vote 0 0 0) := by
      rw [has_succ, steps, show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls v (1 + 1) = [.vote 0 0 0] by simp [calls]]; rfl
    rw [← e, has2]; exact few2 2)
  have h3 : NoLocks (run.state v 3) := next_none (Or.inl (by decide)) (by rw [steps]; simpa [calls] using h2)
  exact next_none (Or.inl (by decide)) (by rw [steps]; simpa [calls] using h3)
theorem none5 (v : N2) : NoLocks (run.state v 5) := by
  refine next_none (Or.inl (by decide)) ?_
  rw [step4]
  have h1 : NoLocks ((run.state v 4).take 5 (.block 1)) := take_none (none4 v) (by rw [has4, on1]; exact few2 5)
  exact take_none h1 (by rw [has_take, has4, show Pn.text = text from rfl, on1, on2]; exact few5 v)

/-! ### The votes -/

theorem view_zero {n : TodayCalls.State Pn} (hv : n.votes 0 = {((0, 0), 2)}) (hk : n.known = K1) (hc : n.came 0 = 0) : n.view 0 = full (one 0) 5 := by
  have a1 : ∀ d, 2 ≤ d → by' (n.votes 0) d = one 0 := fun d hd => by
    rw [hv]; ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨2, hd, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
  have a3 : (n.had 0 3 5).all = one 0 := a1 3 (by omega)
  have a4 : (n.had 0 3 5).resolved = one 0 := by
    change {y ∈ by' (n.votes 0) 3 | _} = _
    rw [a1 3 (by omega)]
    refine Set.ext fun y => ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [show y.2 = 0 from congrArg Prod.snd h, hk, hc]
    exact ⟨⟨Or.inl rfl, by omega⟩, le_rfl⟩
  have a5 : ∀ {T : Votes N2 Bl}, (∀ y ∈ T, y ∈ by' (n.votes 0) 5 ∨ y.1 ∈ votedTwice (by' (n.votes 0) 5)) → one 0 ∪ T = one 0 := fun {T} h =>
    Set.union_eq_left.2 fun y hy => by
      have h := h y hy
      rw [a1 5 (by omega), one_twice] at h
      exact h.resolve_right id
  unfold TodayCalls.State.view full
  dsimp only
  rw [show 4 * 0 + 5 = 5 from rfl, a3, a4, a5, a5]
  · rintro y ⟨⟨_, _, _, h⟩, _⟩; exact h
  · rintro y ⟨_, _, _, h⟩; exact h

theorem offers_one' {n : TodayCalls.State Pn} {Q : Proposal N2 Bl} : Q ∈ n.offers 1 → Q = text.proposal 1 := by
  rintro ⟨b, ⟨-, -, h⟩, rfl⟩
  have : ∀ b : Bl, (if b = 0 then 0 else if b = 1 then 1 else 3) = 1 → b = 1 := by decide
  rw [this b h]; rfl

theorem tryEarly_goes {n : TodayCalls.State Pn} {t s : Nat} (h : Goes (n.confirm t) t s) : n.tryEarly t = (n.confirm t).settle s := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : t / 4 - 1 = s := by omega
  unfold TodayCalls.State.tryEarly
  dsimp only
  rw [e]
  exact ite_eq_left ⟨by omega, h2, h3, h4⟩

/-- **Both nodes vote early** for block 1, as soon as they have it. -/
theorem goes (v : N2) : ∃ m : TodayCalls.State Pn, run.voting v 0 = m.settle 0 ∧ (run.within v 4 1).voted = 1 ∧
    (m.settle 0).IsVoteHead 0 0 ∧ text.proposal 1 ∈ (m.settle 0).open' 0 := by
  obtain ⟨c, -, ec, e⟩ := within_succ (r := run) (v := v) (t := 4) (i := 0) (by unfold len; rw [step4]; exact Nat.zero_lt_two)
  obtain rfl : Call.block (1 : Bl) = c := by rw [step4] at ec; exact Option.some.inj ec
  rw [within_zero] at e
  have hr : ¬ Refuses Pn.text (run.state v 4).known ((5 - 1) / 4) 1 := by
    rw [show (run.state v 4).known = K0 from congrArg (fun n => n.2.1) (has4 v)]; exact fresh1
  set m := got 5 (run.state v 4) (.block 1) with hm
  obtain ⟨m2, m3, -⟩ := got_same 5 (run.state v 4) (c := .block 1) (by simp)
  have hh : has m = (V2, K1, came5, 0) := by
    have e1 : has ((run.state v 4).take 5 (.block 1)) = has m := by
      rcases take_cases 5 (run.state v 4) (.block (1 : Bl)) with e | ⟨-, s, -, e⟩ <;> rw [e]
      exact has_view (settle_view _ s)
    rw [← e1, has_take, has4]; exact on1
  have hl : NoLocks m := got_none (none4 v) (by rw [has4, on1]; exact few2 5)
  have hv4 : (run.state v 4).voted ≠ 1 := fun h => by have := (voted_late (r := run) v 0 4).1 h; omega
  have k : m.known = K1 := congrArg (fun n => n.2.1) hh
  have kc : m.came = came5 := congrArg (fun n => n.2.2.1) hh
  have kv : m.votes = V2 := congrArg Prod.fst hh
  have ks : m.since = 0 := congrArg (fun n => n.2.2.2) hh
  have off : m.offers 1 = {text.proposal 1} := Set.ext fun Q => ⟨offers_one', fun h => ⟨1, ⟨by rw [k]; exact Or.inr rfl, by rw [k]; exact Fin.zero_le _, rfl⟩, h.symm⟩⟩
  have c0 : m.came 0 = 0 := by rw [kc]; exact Function.update_of_ne (by decide) ..
  have d0 : 0 ∈ m.domain 0 := ⟨by rw [k]; exact Or.inl rfl, Or.inl (by rw [c0]; omega)⟩
  have d1 : 1 ∈ m.domain 0 := ⟨by rw [k]; exact Or.inr rfl, Or.inr ⟨text.proposal 1, by rw [off]; rfl, le_rfl⟩⟩
  have hs := settle_none hl 0
  have rd := (settle_view m 0).reads
  have hview : m.view 0 = full (one 0) (4 * 0 + 5) := view_zero (by rw [kv]; exact Function.update_self ..) k c0
  have el : (m.settle 0).limits.inside ((m.settle 0).domain 0) = ⟨0, {0, 1}⟩ := by
    rw [rd.1, rd.2.2.1, show m.limits = ⟨0, {0, 1}⟩ by unfold TodayCalls.State.limits; rw [k]; exact limits1.2, inside1 d0 d1]
  have hc : ((m.settle 0).limits.inside ((m.settle 0).domain 0)).cross = {0, 1} := by rw [el]; exact cross1
  have hd : (m.settle 0).IsVoteHead 0 0 := by
    unfold TodayCalls.State.IsVoteHead State.IsHead
    rw [el, rd.2.1, hview, cross1, show Pn.keeper.binds (m.settle 0).locks 0 = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun X ⟨i, L, h, _⟩ => by
        rw [show LockState.locks (B := Bl) (m.settle 0).locks = ∅ from hs] at h; exact h]
    have := walk (s := 0) (t := 4 * 0 + 5) (X := 0) (by decide)
    rwa [show ({0} : Set Bl) = insert 0 ∅ from (insert_empty_eq _).symm] at this
  have op : text.proposal 1 ∈ (m.settle 0).open' 0 := by
    refine ⟨by rw [rd.2.2.2.2.1, off]; rfl, ?_⟩
    rw [hc]; exact Or.inr rfl
  have go : Goes m 5 0 := by
    refine ⟨rfl, ⟨by omega, ks.le.trans (Nat.zero_le _)⟩, by rw [m2]; exact hv4, text.proposal 1, ?_, 0, hd, Or.inl rfl⟩
    exact rd.2.2.2.2.2 0 ▸ op
  have e2 : run.within v 4 1 = m.settle 0 := by
    obtain ⟨m₀, e1, e2⟩ : ∃ m₀ : TodayCalls.State Pn, m = m₀.confirm 5 ∧ (run.state v 4).take 5 (.block 1) = m₀.tryEarly 5 := by
      rw [hm]
      unfold got TodayCalls.State.take
      exact ⟨_, ite_eq_right hr, ite_eq_right hr⟩
    rw [e, e2, tryEarly_goes (e1 ▸ go), ← e1]
  have he : (run.within v (4 * 0 + 4) 1).voted = 0 + 1 := by rw [show 4 * 0 + 4 = 4 from rfl, e2]; rfl
  refine ⟨m, ?_, he, hd, op⟩
  rcases voting_cases (r := run) v 0 with ⟨i, -, h1, -, h3, -⟩ | ⟨h1, -⟩
  · obtain rfl : i = 0 := by
      by_contra hi
      exact h1 1 (by omega) he
    exact h3.trans e2
  · exact absurd he (h1 1)

theorem turn (v : N2) : untilVote run v 1 = 1 := by
  classical
  have h1 : (run.within v (4 * 1) 1).voted = 1 := by obtain ⟨-, -, h, -⟩ := goes v; exact h
  have h0 : (run.within v (4 * 1) 0).voted ≠ 1 := fun h => by have := (voted_late (r := run) v 0 4).1 h; omega
  unfold untilVote
  rw [dite_eq_left ⟨1, h1⟩]
  refine (Nat.find_eq_iff _).2 ⟨h1, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact h0

/-! ### The early confirmation -/

theorem below1 : ∀ b : Bl, b ≤ 1 → b ≠ 1 → b = 0 := by decide

/-- **Each node confirms block 1** when the vote of the other comes in. -/
theorem confirms (v : N2) : ∃ w, confirmed run v 5 0 = some w ∧ w.block = 1 := by
  classical
  have hw : run.within v 5 1 = (run.state v 5).take 6 (.vote 1 (1 - v) 1) := by unfold Run.within; rw [step5]; rfl
  have hh : has (run.within v 5 1) = (V6 v, K1, came5, 0) := by rw [hw, has_take, has5]; exact on3 v
  have k : (run.within v 5 1).known = K1 := congrArg (fun n => n.2.1) hh
  have kv : (run.within v 5 1).votes 1 = {((1 - v, 1), 6), ((v, 1), 5)} := by
    rw [show (run.within v 5 1).votes = V6 v from congrArg Prod.fst hh]; exact Function.update_self ..
  have kc : (run.within v 5 1).came 1 = 5 := by
    rw [show (run.within v 5 1).came = came5 from congrArg (fun n => n.2.2.1) hh]; exact Function.update_self ..
  have ks : (run.within v 5 1).since = 0 := congrArg (fun n => n.2.2.2) hh
  set S := (run.within v 5 1).had 1 2 6
  set l := (run.within v 5 1).limits
  have hS : ∀ y X, (y, X) ∈ S.resolved → X = 1 := by
    rintro y X ⟨⟨i, -, h⟩, -⟩
    rw [kv] at h
    rcases h with h | h <;> exact congrArg (fun z => z.1.2) h
  have hall : ∀ y, (y, 1) ∈ S.resolved := fun y => by
    have : ∀ v y : N2, y = 1 - v ∨ y = v := by decide
    refine ⟨?_, ⟨by rw [k]; exact Or.inr rfl, by rw [kc]; omega⟩, by rw [k]; exact Fin.zero_le _⟩
    rcases this v y with h | h <;> subst h
    · exact ⟨6, by omega, by rw [kv]; exact Or.inl rfl⟩
    · exact ⟨5, by omega, by rw [kv]; exact Or.inr rfl⟩
  have hl : l.root = 0 := by change (run.within v 5 1).known.root = 0; rw [k]; rfl
  let M := may (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) (run.state v 5).locks l 1 S
  have m1 : (1 : Bl) ∈ M := by
    refine ⟨by rw [hl]; exact Fin.zero_le _, ?_, ?_⟩
    · change 3 * (Set.univ : Set N2).ncard ≤ 4 * (backers S 1 ∩ Set.univ).ncard
      rw [show backers S 1 = Set.univ from Set.eq_univ_of_forall fun y => ⟨1, hall y, le_rfl⟩, Set.inter_univ]
      omega
    · rintro y ⟨L, h, -⟩
      rw [show LockState.locks (B := Bl) (run.state v 5).locks = ∅ from none5 v] at h; exact h.elim
  have m0 : ∀ D ∈ M, D ≠ 1 → D = 0 := by
    rintro D ⟨-, h, -⟩ hD
    change 3 * (Set.univ : Set N2).ncard ≤ 4 * (backers S D ∩ Set.univ).ncard at h
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    obtain ⟨y, ⟨X, hX, hDX⟩, -⟩ := Set.nonempty_of_ncard_ne_zero (s := backers S D ∩ Set.univ) (by omega)
    rw [hS y X hX] at hDX
    exact below1 D hDX hD
  have n0 : ({A | A ≤ (0 : Bl)} : Set Bl).ncard = 1 := by
    rw [show ({A | A ≤ (0 : Bl)} : Set Bl) = {0} from Set.ext fun A => ⟨fun h => le_bot_iff.1 h, fun h => (Set.mem_singleton_iff.1 h).le⟩, Set.ncard_singleton]
  have n1 : ({A | A ≤ (1 : Bl)} : Set Bl).ncard = 2 := by
    rw [show ({A | A ≤ (1 : Bl)} : Set Bl) = {0, 1} from Set.ext fun A => ⟨fun h => le_one A h, by rintro (h | h) <;> rw [h] <;> decide⟩, Set.ncard_pair (by decide)]
  have d1 : Deepest text.rank M 1 := ⟨m1, fun D hD hne => Or.inl (by rw [m0 D hD hne, n0, n1]; omega)⟩
  have hp : pick (fun _ A => A.ncard) (fun _ => (Set.univ : Set N2)) text.rank (run.state v 5).locks l 1 S = some 1 := by
    have hex : ∃ C, Deepest text.rank M C := ⟨1, d1⟩
    refine (dite_eq_left hex).trans (congrArg some ?_)
    by_contra hne
    have h1 := hex.choose_spec
    rcases h1.2 1 m1 (Ne.symm hne) with h | ⟨h, -⟩ <;> rw [m0 _ h1.1 hne, n0, n1] at h <;> omega
  refine ⟨⟨1, S, l⟩, ?_, rfl⟩
  unfold confirmed
  dsimp only
  rw [ite_eq_left]
  · exact congrArg (Option.map fun C => (⟨C, S, l⟩ : Write N2 Bl)) hp
  · refine ⟨⟨.vote 1 (1 - v) 1, by rw [step5]; rfl, by simp, by simp⟩, Or.inr rfl, by decide, ?_⟩
    exact ks.le.trans (Nat.zero_le _)

/-! ### The rules -/

theorem no_restart {v : N2} {t : Nat} : .restart ∉ run.calls v t := by
  change _ ∉ calls v t
  unfold calls
  split <;> (try split) <;> (try split) <;> simp
theorem vote_calls {v : N2} {t s : Nat} {y : N2} {X : Bl} (h : .vote s y X ∈ calls v t) : s = 0 ∧ y = 0 ∧ X = 0 ∨ s = 1 ∧ X = 1 := by
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all
theorem block_calls {v : N2} {t : Nat} {b : Bl} (h : .block b ∈ calls v t) : b = 1 ∧ t = 5 := by
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all
theorem blocks {v : N2} {t : Nat} {b : Bl} (h : run.own v t = some b ∨ .block b ∈ run.calls v t) : b = 1 ∧ 4 ≤ t := by
  rcases h with h | h
  · change (if v = 0 ∧ t = 4 then some 1 else none) = some b at h
    split at h
    · next h' => exact ⟨(Option.some.inj h).symm, h'.2.ge⟩
    · cases h
  · exact ⟨(block_calls h).1, by have := (block_calls h).2; omega⟩

theorem follows_run : run.Follows where
  start := fun _ _ => rfl
  votes := by
    rintro (_ | s) v hv
    · obtain ⟨m, e, he, hd, op⟩ := goes v
      exact ⟨Or.inr ⟨rfl, 1, he⟩, 0, by rw [e]; exact hd, Or.inl ⟨text.proposal 1, by rw [e]; exact op, rfl, rfl⟩⟩
    · change v ∈ (if s + 1 + 1 = 0 then ({0} : Set N2) else if s + 1 + 1 = 1 then Set.univ else ∅) at hv
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hv; exact hv.elim
  proposes := by
    rintro (_ | s) p Q hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hl)
      refine ⟨⟨fun t _ h => show t ≤ 6 by omega, fun t _ _ => no_restart⟩, ?_, rfl⟩
      have hk : (run.state 0 4).known = K0 := congrArg (fun n => n.2.1) (has4 0)
      have hv : (run.state 0 4).had 0 4 (4 * 0 + 4) = full (one 0) (4 * 0 + 4) := by
        have a1 : by' ((run.state 0 4).votes 0) (4 * 0 + 4) = one 0 := by
          rw [show (run.state 0 4).votes = V2 from congrArg Prod.fst (has4 0), show V2 0 = {((0, 0), 2)} from Function.update_self ..]
          ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨2, by omega, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
        unfold TodayCalls.State.had full
        rw [a1]
        refine congrArg (fun S => (⟨one 0, S, _⟩ : Look N2 Bl)) (Set.ext fun y => ⟨And.left, fun h => ⟨h, ?_⟩⟩)
        rw [show y.2 = 0 from congrArg Prod.snd h, hk, show (run.state 0 4).came = fun _ => 0 from congrArg (fun n => n.2.2.1) (has4 0)]
        exact ⟨⟨rfl, Nat.zero_le _⟩, le_rfl⟩
      refine ⟨rfl, rfl, (by decide : (0 : Bl) < 1), hv.symm, 0, ?_, .refl, Set.eq_empty_iff_forall_notMem.2 ?_⟩
      · refine ⟨Or.inl (by unfold TodayCalls.State.limits; rw [hk]; rfl), ?_⟩
        rintro X (h | ⟨i, L, ⟨L', h, -⟩, -⟩)
        · rw [h]; unfold TodayCalls.State.limits; rw [hk]; exact le_rfl
        · rw [show LockState.locks (B := Bl) (run.state 0 4).locks = ∅ from none4 0] at h; exact h.elim
      · rintro D ⟨h1, ⟨-, W, ⟨hW, -⟩, h2⟩, -⟩
        change W ∈ (run.state 0 4).known.chains at hW
        rw [hk] at hW
        obtain rfl : W = 0 := hW
        exact absurd (h1.lt.trans_le h2) (lt_irrefl _)
    · change (p, Q) ∈ (if s + 1 + 1 = 1 then ({(0, text.proposal 1)} : Set (N2 × Proposal N2 Bl)) else ∅) at hl
      rw [ite_eq_right (by omega)] at hl; exact hl.elim
  signed := by
    rintro v - t p ⟨rfl, rfl⟩
    refine ⟨show 3 ≤ 6 by omega, 0, fun _ h => absurd h List.not_mem_nil, 0, Or.inr ?_, rfl, ⟨le_rfl, rfl⟩, fun _ _ => Fin.zero_le _⟩
    have e : has (run.state v 3) = (V2, K0, fun _ => 0, 0) := by rw [has_succ, steps, has2]; simp [calls]
    change 0 = (run.state v 3).known.root
    rw [show (run.state v 3).known = K0 from congrArg (fun n => n.2.1) e]; rfl
  sleeps := by
    intro v t h
    have h : 6 < t := not_le.1 h
    refine ⟨ite_eq_right (by omega), Or.inl ⟨?_, fun h' => ?_⟩⟩
    · change calls v (t + 1) = []
      unfold calls
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have h' : t + 1 ≤ 6 := h'
      omega
  genuine := by
    intro v t s y X _ _ h
    rcases vote_calls h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨Or.inl (by first | rfl | exact Set.mem_univ _), fun _ => rfl⟩
  unforged := by
    rintro v t b h u - p hp
    obtain ⟨rfl, ht⟩ := blocks h
    rcases hp with ⟨-, hp⟩ | ⟨h, -⟩
    · exact ⟨3, by omega, rfl, hp⟩
    · exact absurd h (by decide)

theorem assumed : Assumed run (fun _ => Set.univ) finals where
  members := fun _ _ _ => Set.mem_univ _
  many := fun _ => by rw [Set.ncard_univ]; simp
  direct := by
    intro b hb
    have : ∀ b : Bl, b ≠ 0 → (if b = 2 then (1 : Bl) else 0) < b ∧ ∀ d, (if b = 2 then (1 : Bl) else 0) < d → ¬ d < b := by decide
    exact ⟨(this b hb).1, fun d => (this b hb).2 d⟩
  order := by
    intro s
    refine ⟨fun _ => 0, fun v hv u _ X h => ?_⟩
    rcases s with _ | _ | s
    · have h := List.mem_of_mem_take h
      rw [steps] at h
      simp [calls] at h
    · change .vote 1 u X ∈ (run.step v (4 * 1)).take (untilVote run v 1) at h
      rw [turn, show 4 * 1 = 4 from rfl, step4] at h
      simp at h
    · exact hv.elim
  justified := by
    rintro u - t p ⟨rfl, rfl⟩
    refine ⟨0, fun _ h => absurd h List.not_mem_nil, 1, ?_, all_passed fun _ => Or.inl ⟨le_rfl, rfl⟩⟩
    change 1 ∈ (run.state u 5).known.chains
    rw [show (run.state u 5).known = K1 from congrArg (fun n => n.2.1) (has5 u)]; exact Or.inr rfl
  unforged := by
    rintro v t b h u - p hp
    obtain ⟨rfl, -⟩ := blocks h
    exact absurd hp.1 (by decide)
  genesis := Set.eq_empty_iff_forall_notMem.2 fun _ h => absurd h.1 (by decide)

/-- **The rules can be met with an early confirmation.** There is a run that meets all that
`NodeClaims` asks for, in which every node confirms the only new block of slot 1 early. Both vote for
it early, and both sign to finalize a block. -/
theorem confirmOccurs : ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B) (k c : Nat) (committee : Nat → Set V) (x : Text V B)
    (r : TodayCalls.Run (nodes k c committee x)) (finals : V → Nat → Set (Nat × B)),
    2 ≤ k ∧ 2 ≤ c ∧ x.Valid ∧ r.Follows ∧ Assumed r committee finals ∧ 3 * r.honestᶜ.ncard < 2 * Nat.card V ∧ (∀ s, 2 * (r.others s).ncard < (committee s).ncard) ∧
      ∃ p Q, (p, Q) ∈ r.leaders 1 ∧ Q.block ≠ ⊥ ∧ ∀ v, v ∈ r.voters 1 ∧ v ∈ r.early 1 ∧ (writes r).Shows v 1 Q.block ∧ ∃ t, (finals v t).Nonempty := by
  refine ⟨N2, Bl, inferInstance, inferInstance, inferInstance, 2, 2, fun _ => Set.univ, text, run, finals, le_rfl, le_rfl, valid, follows_run, assumed, ?_, fun s => ?_,
    0, text.proposal 1, rfl, (by decide : (1 : Bl) ≠ 0), fun v => ⟨Set.mem_univ v, ?_, ?_, 5, _, rfl, rfl⟩⟩
  · rw [show run.honest = Set.univ from rfl, Set.compl_univ, Set.ncard_empty]; simp
  · rw [show run.others s = ∅ from rfl, Set.ncard_empty, Set.ncard_univ]; simp
  · obtain ⟨-, -, h, -⟩ := goes v
    exact ⟨1, h⟩
  · obtain ⟨w, h, hb⟩ := confirms v
    refine ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨0, ?_, h⟩)), hb.ge⟩
    rw [show 4 * 1 + 1 = 5 from rfl, step5]; exact List.mem_range.2 Nat.zero_lt_one

/-- info: 'Consensus.Layers.Optimistic.Both.confirmOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmOccurs

end Consensus.Layers.Optimistic.Both
end
