module
public import ConsensusLeanLayers.Check.TodayCallsOccurs
public import ConsensusLeanLayers.Check.NodesRead

@[expose] public section

/-! # Two runs of nodes that confirm a block early

Not part of the design and not measured. Both runs meet all rules and all that is assumed of a run.
They differ only in who votes in slot 1 (`Case`).
* `confirmOccurs`: both nodes vote early for the block of slot 1. Each confirms it in the next
delay, when the vote of the other comes in.
* `aloneOccurs`: a single node is the whole committee. It proposes the block, votes for it, confirms
it on this one vote, and signs with the new lock, all at the start of the slot. -/

set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace Consensus.Layers.Optimistic.Both

open Chain Finality Framed Node TodayCalls TodayCalls.Two Link

/-! ### The runs -/

/-- Who votes in slot 1, and when these votes come in. -/
structure Case where
  committee : Set N2
  /-- Whose vote a node gets with the block, at time 5. -/
  first : N2 → N2
  /-- Whose vote it gets a delay later, if any. -/
  last : N2 → Option N2
  /-- Who signs to leave the height of the block at time 4. -/
  more : Set N2

/-- All votes come from the committee, and node 0 is in it. -/
structure Case.Fine (c : Case) : Prop where
  zero : 0 ∈ c.committee
  first : ∀ v, c.first v ∈ c.committee
  last : ∀ v, ∀ y ∈ c.last v, y ∈ c.committee

def both : Case := ⟨Set.univ, id, fun v => some (1 - v), ∅⟩
def alone : Case := ⟨{0}, fun _ => 0, fun _ => none, {0}⟩
theorem both_fine : both.Fine := ⟨Set.mem_univ _, fun _ => Set.mem_univ _, fun _ _ _ => Set.mem_univ _⟩
theorem alone_fine : alone.Fine := ⟨rfl, fun _ => rfl, fun _ _ h => by cases h⟩

noncomputable abbrev Pn (c : Case) : TodayCalls.Parts N2 Bl := nodes 2 2 (fun _ => c.committee) text

def calls (c : Case) (v : N2) (t : Nat) : List (Call N2 Bl) :=
  if t = 2 then [.vote 0 0 0]
  else if t = 5 then if v = 0 then [.vote 1 (c.first v) 1] else [.block 1, .vote 1 (c.first v) 1]
  else if t = 6 then (c.last v).toList.map (.vote 1 · 1)
  else []

noncomputable def run (c : Case) : TodayCalls.Run (Pn c) where
  honest := Set.univ
  up _ t := t ≤ 6
  voters s := if s = 0 then {0} else if s = 1 then c.committee else ∅
  others _ := ∅
  vote s _ := if s = 0 then 0 else 1
  leaders s := if s = 1 then {(0, text.proposal 1)} else ∅
  own v t := if v = 0 ∧ t = 4 then some 1 else none
  signs v t := {p | t = 3 ∧ p = (1, 0) ∨ t = 4 ∧ v ∈ c.more ∧ p = (2, 1)}
  calls := calls c

variable {c : Case}

theorem steps (v : N2) (t : Nat) : (run c).step v t = (if v = 0 ∧ t = 4 then [.block 1] else []) ++ calls c v (t + 1) := by
  unfold Run.step run
  dsimp only
  split <;> rfl
theorem step4 (v : N2) : (run c).step v 4 = [.block 1, .vote 1 (c.first v) 1] := by
  rw [steps]
  rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;> rfl
theorem step5 (v : N2) : (run both).step v 5 = [.vote 1 (1 - v) 1] := by rw [steps]; simp [calls, both]

/-! ### What the nodes have -/

def none' : Nat → Set ((N2 × Bl) × Nat) := fun _ => ∅
def V2 : Nat → Set ((N2 × Bl) × Nat) := Function.update none' 0 {((0, 0), 2)}
def V5 (v : N2) : Nat → Set ((N2 × Bl) × Nat) := Function.update V2 1 {((v, 1), 5)}
def V6 (v : N2) : Nat → Set ((N2 × Bl) × Nat) := Function.update (V5 v) 1 {((1 - v, 1), 6), ((v, 1), 5)}
def came5 : Bl → Nat := Function.update (fun _ => 0) 1 5

theorem has0 (v : N2) : has ((run c).state v 0) = (none', K0, fun _ => 0, 0) := rfl
theorem has1 (v : N2) : has ((run c).state v 1) = (none', K0, fun _ => 0, 0) := by
  rw [has_succ, steps, has0]; simp [calls]
theorem has2 (v : N2) : has ((run c).state v 2) = (V2, K0, fun _ => 0, 0) := by
  rw [has_succ, steps, has1]
  rw [show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls c v (1 + 1) = [.vote 0 0 0] by simp [calls]]
  change onCall text 2 (none', K0, fun _ => 0, 0) (.vote 0 0 0) = _
  rw [on_vote (by decide) fun Y i (h : _ ∈ (∅ : Set ((N2 × Bl) × Nat))) => h]
  exact congrArg (fun S => (Function.update none' 0 S, K0, fun _ => 0, 0)) (insert_empty_eq _)
theorem has4 (v : N2) : has ((run c).state v 4) = (V2, K0, fun _ => 0, 0) := by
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
theorem has5 (v : N2) : has ((run c).state v 5) = (V5 (c.first v), K1, came5, 0) := by
  rw [has_succ, step4, has4]
  change onCall text 5 (onCall text 5 (V2, K0, fun _ => 0, 0) (.block 1)) (.vote 1 (c.first v) 1) = _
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

/-- The votes of the slot of time `t` are too few to confirm a block early. In slot 0 no node does. -/
def Few (c : Case) (S : Nat → Set ((N2 × Bl) × Nat)) (t : Nat) : Prop :=
  t / 4 = 0 ∨ 4 * ({u | ∃ y ∈ S (t / 4), y.1.1 = u} ∩ c.committee).ncard < 3 * c.committee.ncard
abbrev NoLocks (n : TodayCalls.State (Pn c)) : Prop := LockState.locks (B := Bl) n.locks = ∅

theorem few_pick {n : TodayCalls.State (Pn c)} {t : Nat} (h0 : 1 ≤ t / 4) (h : Few c n.votes t) (st : LockState Bl) (l : Limits Bl) :
    pick (fun _ A => A.ncard) (fun _ => c.committee) text.rank st l (t / 4) (n.had (t / 4) (t % 4) t) = none := by
  refine dite_eq_right ?_
  rintro ⟨C, ⟨-, h1, -⟩, -⟩
  change 3 * c.committee.ncard ≤ 4 * (backers (n.had (t / 4) (t % 4) t) C ∩ c.committee).ncard at h1
  have h2 : (backers (n.had (t / 4) (t % 4) t) C ∩ c.committee).ncard ≤ ({u | ∃ y ∈ n.votes (t / 4), y.1.1 = u} ∩ c.committee).ncard :=
    Set.ncard_le_ncard (fun u ⟨⟨X, ⟨⟨i, _, hi⟩, _⟩, _⟩, h⟩ => ⟨⟨_, hi, rfl⟩, h⟩) (Set.toFinite _)
  rcases h with h | h <;> omega
theorem few_confirm {n : TodayCalls.State (Pn c)} {t : Nat} (h : Few c n.votes t) : n.confirm t = n := by
  have e : 1 ≤ t / 4 → ∀ (st : LockState Bl) (l : Limits Bl), check (addsUp 2 2) (fun _ A => A.ncard) (fun _ => c.committee) text.rank st l (t / 4) (n.had (t / 4) (t % 4) t) = st := fun h0 st l => by
    unfold check
    rw [few_pick h0 h st l]
  unfold TodayCalls.State.confirm
  by_cases hc : (t % 4 = 1 ∨ t % 4 = 2) ∧ n.Joined t
  · exact (ite_eq_left hc).trans (congrArg (fun l : (Pn c).keeper.State => { n with locks := l }) (e hc.2.1 n.locks n.limits))
  · exact ite_eq_right hc
theorem settle_none {n : TodayCalls.State (Pn c)} (h : NoLocks n) (s : Nat) : NoLocks (n.settle s) :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨L, hL, _⟩ => by
    rw [show LockState.locks (B := Bl) n.locks = ∅ from h] at hL; exact hL
theorem got_none {n : TodayCalls.State (Pn c)} {t : Nat} {d : Call N2 Bl} (h : NoLocks n) (hf : Few c (onCall text t (has n) d).1 t) : NoLocks (got t n d) := by
  have hg : Few c (got t n d).votes t := by
    have e : has (n.take t d) = has (got t n d) := by
      rcases take_cases t n d with e | ⟨-, s, -, e⟩ <;> rw [e]
      exact has_view (settle_view _ s)
    rw [has_take] at e
    rw [show (got t n d).votes = _ from (congrArg Prod.fst e).symm]; exact hf
  cases d with
  | restart => exact h
  | block b =>
    by_cases hr : Refuses (Pn c).text n.known ((t - 1) / 4) b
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
theorem take_none {n : TodayCalls.State (Pn c)} {t : Nat} {d : Call N2 Bl} (h : NoLocks n) (hf : Few c (onCall text t (has n) d).1 t) : NoLocks (n.take t d) := by
  rcases take_cases t n d with e | ⟨-, s, -, e⟩ <;> rw [e]
  · exact got_none h hf
  · exact settle_none (got_none h hf) s
theorem act_none {n : TodayCalls.State (Pn c)} {t : Nat} (ht : t % 4 ≠ 2 ∨ t < 4) (h : NoLocks n) : NoLocks (n.act t) := by
  rcases act_cases n t with ⟨e, -⟩ | ⟨-, s, -, -, e⟩ | ⟨-, s, h', -⟩
  · rw [e]; exact h
  · rw [e]; exact settle_none h s
  · omega
theorem next_none {v : N2} {t : Nat} (ht : (t + 1) % 4 ≠ 2 ∨ t + 1 < 4) (h : NoLocks (((run c).step v t).foldl (TodayCalls.State.take (t + 1)) ((run c).state v t))) : NoLocks ((run c).state v (t + 1)) := by
  have e := within_len (r := run c) (v := v) (t := t) le_rfl
  rcases state_succ (r := run c) v t with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · refine act_none ht ?_
    unfold Run.within len; rw [List.take_length]; exact h
  · unfold Run.within len; rw [List.take_length]; exact h

theorem few2 (hc : c.Fine) (t : Nat) : Few c V2 t := by
  by_cases h : t / 4 = 0
  · exact Or.inl h
  · refine Or.inr ?_
    have := (Set.ncard_pos (Set.toFinite _)).2 ⟨0, hc.zero⟩
    rw [show {u | ∃ y ∈ V2 (t / 4), y.1.1 = u} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun u ⟨y, hy, _⟩ => by
      unfold V2 at hy; rw [Function.update_of_ne h] at hy; exact hy, Set.empty_inter, Set.ncard_empty]
    omega
theorem few5 (v : N2) : Few both (V5 v) 5 := Or.inr <| by
  have h : ({u | ∃ y ∈ V5 v (5 / 4), y.1.1 = u} ∩ both.committee).ncard ≤ ({v} : Set N2).ncard :=
    Set.ncard_le_ncard (fun u ⟨⟨y, hy, h⟩, _⟩ => by
      rw [show V5 v (5 / 4) = {((v, 1), 5)} from Function.update_self ..] at hy; rw [← h, Set.mem_singleton_iff.1 hy]; rfl) (Set.toFinite _)
  rw [Set.ncard_singleton] at h
  rw [show both.committee.ncard = 2 by change (Set.univ : Set N2).ncard = 2; rw [Set.ncard_univ]; simp]
  omega

theorem none4 (hc : c.Fine) (v : N2) : NoLocks ((run c).state v 4) := by
  have h1 : NoLocks ((run c).state v 1) := next_none (Or.inl (by decide)) (by rw [steps]; simp only [calls]; simp; rfl)
  have h2 : NoLocks ((run c).state v 2) := next_none (Or.inr (by decide)) (by
    rw [steps, show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls c v (1 + 1) = [.vote 0 0 0] by simp [calls]]
    change NoLocks (((run c).state v 1).take 2 (.vote 0 0 0))
    refine take_none h1 ?_
    have e : has ((run c).state v 2) = onCall text 2 (has ((run c).state v 1)) (.vote 0 0 0) := by
      rw [has_succ, steps, show (if v = 0 ∧ 1 = 4 then [Call.block (1 : Bl)] else []) ++ calls c v (1 + 1) = [.vote 0 0 0] by simp [calls]]; rfl
    rw [← e, has2]; exact few2 hc 2)
  have h3 : NoLocks ((run c).state v 3) := next_none (Or.inl (by decide)) (by rw [steps]; simpa [calls] using h2)
  exact next_none (Or.inl (by decide)) (by rw [steps]; simpa [calls] using h3)
theorem within41 (v : N2) : (run c).within v 4 1 = ((run c).state v 4).take 5 (.block 1) := by unfold Run.within; rw [step4]; rfl
theorem none41 (hc : c.Fine) (v : N2) : NoLocks ((run c).within v 4 1) := by
  rw [within41]; exact take_none (none4 hc v) (by rw [has4, on1]; exact few2 hc 5)
theorem none5 (v : N2) : NoLocks ((run both).state v 5) := by
  refine next_none (Or.inl (by decide)) ?_
  rw [step4]
  exact take_none (within41 v ▸ none41 both_fine v) (by rw [has_take, has4, show (Pn both).text = text from rfl, on1, on2]; exact few5 v)

/-! ### The votes -/

theorem view_zero {n : TodayCalls.State (Pn c)} (hv : n.votes 0 = {((0, 0), 2)}) (hk : n.known = K1) (hc : n.came 0 = 0) : n.view 0 = full (one 0) 5 := by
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

theorem offers_one' {n : TodayCalls.State (Pn c)} {Q : Proposal N2 Bl} : Q ∈ n.offers 1 → Q = text.proposal 1 := by
  rintro ⟨b, ⟨-, -, h⟩, rfl⟩
  have : ∀ b : Bl, (if b = 0 then 0 else if b = 1 then 1 else 3) = 1 → b = 1 := by decide
  rw [this b h]; rfl

theorem tryEarly_goes {n : TodayCalls.State (Pn c)} {t s : Nat} (h : Goes (n.confirm t) t s) : n.tryEarly t = (n.confirm t).settle s := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : t / 4 - 1 = s := by omega
  unfold TodayCalls.State.tryEarly
  dsimp only
  rw [e]
  exact ite_eq_left ⟨by omega, h2, h3, h4⟩

/-- **Both nodes vote early** for block 1, as soon as they have it. -/
theorem goes (hc : c.Fine) (v : N2) : ∃ m : TodayCalls.State (Pn c), (run c).voting v 0 = m.settle 0 ∧ ((run c).within v 4 1).voted = 1 ∧
    (m.settle 0).IsVoteHead 0 0 ∧ text.proposal 1 ∈ (m.settle 0).open' 0 ∧ (m.settle 0).known = K1 := by
  obtain ⟨d, -, ec, e⟩ := within_succ (r := run c) (v := v) (t := 4) (i := 0) (by unfold len; rw [step4]; exact Nat.zero_lt_two)
  obtain rfl : Call.block (1 : Bl) = d := by rw [step4] at ec; exact Option.some.inj ec
  rw [within_zero] at e
  have hr : ¬ Refuses (Pn c).text ((run c).state v 4).known ((5 - 1) / 4) 1 := by
    rw [show ((run c).state v 4).known = K0 from congrArg (fun n => n.2.1) (has4 v)]; exact fresh1
  set m := got 5 ((run c).state v 4) (.block 1) with hm
  obtain ⟨m2, m3, -⟩ := got_same 5 ((run c).state v 4) (c := .block 1) (by simp)
  have hh : has m = (V2, K1, came5, 0) := by
    have e1 : has (((run c).state v 4).take 5 (.block 1)) = has m := by
      rcases take_cases 5 ((run c).state v 4) (.block (1 : Bl)) with e | ⟨-, s, -, e⟩ <;> rw [e]
      exact has_view (settle_view _ s)
    rw [← e1, has_take, has4]; exact on1
  have hl : NoLocks m := got_none (none4 hc v) (by rw [has4, on1]; exact few2 hc 5)
  have hv4 : ((run c).state v 4).voted ≠ 1 := fun h => by have := (voted_late (r := run c) v 0 4).1 h; omega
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
  have hl2 : ((m.settle 0).limits.inside ((m.settle 0).domain 0)).cross = {0, 1} := by rw [el]; exact cross1
  have hd : (m.settle 0).IsVoteHead 0 0 := by
    unfold TodayCalls.State.IsVoteHead State.IsHead
    rw [el, rd.2.1, hview, cross1, show (Pn c).keeper.binds (m.settle 0).locks 0 = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun X ⟨i, L, h, _⟩ => by
        rw [show LockState.locks (B := Bl) (m.settle 0).locks = ∅ from hs] at h; exact h]
    have := walk (s := 0) (t := 4 * 0 + 5) (X := 0) (by decide)
    rwa [show ({0} : Set Bl) = insert 0 ∅ from (insert_empty_eq _).symm] at this
  have op : text.proposal 1 ∈ (m.settle 0).open' 0 := by
    refine ⟨by rw [rd.2.2.2.2.1, off]; rfl, ?_⟩
    rw [hl2]; exact Or.inr rfl
  have go : Goes m 5 0 := by
    refine ⟨rfl, ⟨by omega, ks.le.trans (Nat.zero_le _)⟩, by rw [m2]; exact hv4, text.proposal 1, ?_, 0, hd, Or.inl rfl⟩
    exact rd.2.2.2.2.2 0 ▸ op
  have e2 : (run c).within v 4 1 = m.settle 0 := by
    obtain ⟨m₀, e1, e2⟩ : ∃ m₀ : TodayCalls.State (Pn c), m = m₀.confirm 5 ∧ ((run c).state v 4).take 5 (.block 1) = m₀.tryEarly 5 := by
      rw [hm]
      unfold got TodayCalls.State.take
      exact ⟨_, ite_eq_right hr, ite_eq_right hr⟩
    rw [e, e2, tryEarly_goes (e1 ▸ go), ← e1]
  have he : ((run c).within v (4 * 0 + 4) 1).voted = 0 + 1 := by rw [show 4 * 0 + 4 = 4 from rfl, e2]; rfl
  refine ⟨m, ?_, he, hd, op, (settle_view m 0).2.1.trans k⟩
  rcases voting_cases (r := run c) v 0 with ⟨i, -, h1, -, h3, -⟩ | ⟨h1, -⟩
  · obtain rfl : i = 0 := by
      by_contra hi
      exact h1 1 (by omega) he
    exact h3.trans e2
  · exact absurd he (h1 1)

theorem turn (hc : c.Fine) (v : N2) : untilVote (run c) v 1 = 1 := by
  classical
  have h1 : ((run c).within v (4 * 1) 1).voted = 1 := by obtain ⟨-, -, h, -⟩ := goes hc v; exact h
  have h0 : ((run c).within v (4 * 1) 0).voted ≠ 1 := fun h => by have := (voted_late (r := run c) v 0 4).1 h; omega
  unfold untilVote
  rw [dite_eq_left ⟨1, h1⟩]
  refine (Nat.find_eq_iff _).2 ⟨h1, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact h0

/-! ### The early confirmation -/

theorem below1 : ∀ b : Bl, b ≤ 1 → b ≠ 1 → b = 0 := by decide

theorem fits1 {n : TodayCalls.State (Pn c)} (k : n.known = K1) : n.limits.Fits 1 := by
  rw [show n.limits = ⟨0, {0, 1}⟩ by unfold TodayCalls.State.limits; rw [k]; exact limits1.2]
  refine Or.inl ?_
  rw [cross1]; exact Or.inr rfl

/-- **A node confirms block 1** with the vote that completes the committee, and fits a lock on it. -/
theorem confirms_with (hc : c.Fine) {v y : N2} {t i d : Nat} (ht : t = 3 + d) (hd : d = 1 ∨ d = 2) (e : ((run c).step v t)[i]? = some (.vote 1 y 1)) (none : NoLocks ((run c).within v t i))
    {S : Nat → Set ((N2 × Bl) × Nat)} (hh : has ((run c).within v t (i + 1)) = (S, K1, came5, 0)) (h1 : ∀ z ∈ S 1, z.1.2 = 1) (h2 : ∀ u ∈ c.committee, ∃ j ≤ 4 + d, ((u, 1), j) ∈ S 1) :
    ∃ w, confirmed (run c) v t i = some w ∧ w.block = 1 ∧ w.limits.Fits 1 := by
  classical
  subst ht
  set n := (run c).within v (3 + d) (i + 1)
  have k : n.known = K1 := congrArg (fun n => n.2.1) hh
  have kv : n.votes = S := congrArg Prod.fst hh
  have kc : n.came 1 = 5 := by rw [show n.came = came5 from congrArg (fun n => n.2.2.1) hh]; exact Function.update_self ..
  have ks : n.since = 0 := congrArg (fun n => n.2.2.2) hh
  have t1 : (3 + d + 1) / 4 = 1 ∧ (3 + d + 1) % 4 = d := by omega
  set S' := n.had 1 d (3 + d + 1)
  have hS : ∀ y X, (y, X) ∈ S'.resolved → X = 1 := by
    rintro y X ⟨⟨i, -, h⟩, -⟩
    rw [kv] at h
    exact h1 _ h
  have hall : ∀ u ∈ c.committee, (u, 1) ∈ S'.resolved := fun u hu => by
    obtain ⟨j, h3, h4⟩ := h2 u hu
    exact ⟨⟨j, by omega, by rw [kv]; exact h4⟩, ⟨by rw [k]; exact Or.inr rfl, by rw [kc]; omega⟩, by rw [k]; exact Fin.zero_le _⟩
  have el : n.limits = ⟨0, {0, 1}⟩ := by unfold TodayCalls.State.limits; rw [k]; exact limits1.2
  let M := may (fun _ A => A.ncard) (fun _ => c.committee) ((run c).within v (3 + d) i).locks n.limits 1 S'
  have m1 : (1 : Bl) ∈ M := by
    refine ⟨by rw [el]; exact Fin.zero_le _, ?_, ?_⟩
    · change 3 * c.committee.ncard ≤ 4 * (backers S' 1 ∩ c.committee).ncard
      rw [Set.inter_eq_right.2 (show c.committee ⊆ backers S' 1 from fun u hu => ⟨1, hall u hu, le_rfl⟩)]
      omega
    · rintro y ⟨L, h, -⟩
      rw [show LockState.locks (B := Bl) ((run c).within v (3 + d) i).locks = ∅ from none] at h; exact h.elim
  have m0 : ∀ D ∈ M, D ≠ 1 → D = 0 := by
    rintro D ⟨-, h, -⟩ hD
    change 3 * c.committee.ncard ≤ 4 * (backers S' D ∩ c.committee).ncard at h
    have := (Set.ncard_pos (Set.toFinite c.committee)).2 ⟨0, hc.zero⟩
    obtain ⟨y, ⟨X, hX, hDX⟩, -⟩ := Set.nonempty_of_ncard_ne_zero (s := backers S' D ∩ c.committee) (by omega)
    rw [hS y X hX] at hDX
    exact below1 D hDX hD
  have n0 : ({A | A ≤ (0 : Bl)} : Set Bl).ncard = 1 := by
    rw [show ({A | A ≤ (0 : Bl)} : Set Bl) = {0} from Set.ext fun A => ⟨fun h => le_bot_iff.1 h, fun h => (Set.mem_singleton_iff.1 h).le⟩, Set.ncard_singleton]
  have n1 : ({A | A ≤ (1 : Bl)} : Set Bl).ncard = 2 := by
    rw [show ({A | A ≤ (1 : Bl)} : Set Bl) = {0, 1} from Set.ext fun A => ⟨fun h => le_one A h, by rintro (h | h) <;> rw [h] <;> decide⟩, Set.ncard_pair (by decide)]
  have d1 : Deepest text.rank M 1 := ⟨m1, fun D hD hne => Or.inl (by rw [m0 D hD hne, n0, n1]; omega)⟩
  have hp : pick (fun _ A => A.ncard) (fun _ => c.committee) text.rank ((run c).within v (3 + d) i).locks n.limits 1 S' = some 1 := by
    have hex : ∃ C, Deepest text.rank M C := ⟨1, d1⟩
    refine (dite_eq_left hex).trans (congrArg some ?_)
    by_contra hne
    have h1 := hex.choose_spec
    rcases h1.2 1 m1 (Ne.symm hne) with h | ⟨h, -⟩ <;> rw [m0 _ h1.1 hne, n0, n1] at h <;> omega
  refine ⟨⟨1, S', n.limits⟩, ?_, rfl, fits1 k⟩
  unfold confirmed
  dsimp only
  rw [t1.1, t1.2, ite_eq_left]
  · exact congrArg (Option.map fun C => (⟨C, S', n.limits⟩ : Write N2 Bl)) hp
  · refine ⟨⟨_, e, by simp, by simp⟩, hd, by omega, ?_⟩
    exact ks.le.trans (Nat.zero_le _)

/-- In the first run each node confirms block 1 when the vote of the other comes in. -/
theorem both_confirms (v : N2) : ∃ w, confirmed (run both) v 5 0 = some w ∧ w.block = 1 ∧ w.limits.Fits 1 := by
  have hw : (run both).within v 5 1 = ((run both).state v 5).take 6 (.vote 1 (1 - v) 1) := by unfold Run.within; rw [step5]; rfl
  have hv : V6 v 1 = {((1 - v, 1), 6), ((v, 1), 5)} := Function.update_self ..
  refine confirms_with both_fine (y := 1 - v) (d := 2) rfl (Or.inr rfl) (by rw [step5]; rfl) (none5 v) (by rw [hw, has_take, has5]; exact on3 v) (fun z hz => ?_) fun u _ => ?_
  · rw [hv] at hz; rcases hz with h | h <;> rw [h]
  · have : ∀ v u : N2, u = 1 - v ∨ u = v := by decide
    rw [hv]
    rcases this v u with rfl | rfl
    exacts [⟨6, by omega, Or.inl rfl⟩, ⟨5, by omega, Or.inr rfl⟩]

theorem alone42 (v : N2) : (run alone).within v 4 2 = ((run alone).within v 4 1).take 5 (.vote 1 0 1) := by unfold Run.within; rw [step4]; rfl
/-- In the second run a node confirms block 1 on the vote that comes with it. -/
theorem alone_confirms (v : N2) : ∃ w, confirmed (run alone) v 4 1 = some w ∧ w.block = 1 ∧ w.limits.Fits 1 := by
  have hv : V5 0 1 = {((0, 1), 5)} := Function.update_self ..
  refine confirms_with alone_fine (y := 0) (d := 1) rfl (Or.inl rfl) (by rw [step4]; rfl) (none41 alone_fine v) (by rw [alone42, within41, has_take, has_take, has4, show (Pn alone).text = text from rfl, on1]; exact on2 0) (fun z hz => ?_) fun u hu => ?_
  · rw [hv] at hz; rw [hz]
  · obtain rfl : u = 0 := hu
    exact ⟨5, by omega, by rw [hv]; rfl⟩

/-- Then it holds a lock on the block, still at the start of the slot. -/
theorem alone_lock (v : N2) : ∃ L, (1, L) ∈ LockState.locks (B := Bl) ((run alone).within v 4 2).locks ∧ L.block = 1 ∧ 1 ≤ L.last := by
  obtain ⟨w, hw, hb, hf⟩ := alone_confirms v
  have e : (run alone).within v 4 (1 + 1) = ((run alone).within v 4 1).take (4 + 1) (.vote 1 0 1) := alone42 v
  obtain ⟨-, -, ⟨h, -⟩ | ⟨-, -, w', h, hp, hl⟩⟩ := call_locks (r := run alone) (v := v) (t := 4) (i := 1) (by rw [step4]; rfl) e
  · rw [hw] at h; cases h
  obtain rfl := Option.some.inj (hw.symm.trans h)
  rw [show (run alone).within v 4 2 = _ from e]
  rcases take_cases (4 + 1) ((run alone).within v 4 1) (.vote 1 0 1) with e' | ⟨-, s, hg, -⟩
  · rw [e']
    change ∃ L, (1, L) ∈ (lks (got (4 + 1) ((run alone).within v 4 1) (.vote 1 0 1))).locks ∧ _
    rw [hl]
    unfold check
    rw [hp]
    refine ⟨_, Or.inr rfl, (pull_eq (by rw [hb]; exact hf) le_rfl).trans hb, ?_⟩
    refine (Nat.le_succ 1).trans (addsUp_next (n := 0) (by omega) (by omega) ?_)
    rintro L ⟨j, hj, M, hM, -⟩
    rw [show (lks ((run alone).within v 4 1)).locks = ∅ from none41 alone_fine v] at hM; exact hM.elim
  · obtain ⟨h1, -, h3, -⟩ := hg
    obtain rfl : s = 0 := by omega
    rw [(got_same (4 + 1) ((run alone).within v 4 1) (by simp)).1] at h3
    obtain ⟨-, -, h, -⟩ := goes alone_fine v
    exact absurd h h3

/-! ### The rules -/

theorem no_restart {v : N2} {t : Nat} : .restart ∉ (run c).calls v t := by
  change _ ∉ calls c v t
  unfold calls
  split <;> (try split) <;> (try split) <;> simp
theorem vote_calls (hc : c.Fine) {v : N2} {t s : Nat} {y : N2} {X : Bl} (h : .vote s y X ∈ calls c v t) : s = 0 ∧ y = 0 ∧ X = 0 ∨ s = 1 ∧ y ∈ c.committee ∧ X = 1 := by
  have h1 := hc.first v
  have h2 := hc.last v
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all <;> grind
theorem block_calls {v : N2} {t : Nat} {b : Bl} (h : .block b ∈ calls c v t) : b = 1 ∧ t = 5 := by
  unfold calls at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all
theorem blocks {v : N2} {t : Nat} {b : Bl} (h : (run c).own v t = some b ∨ .block b ∈ (run c).calls v t) : b = 1 ∧ 4 ≤ t := by
  rcases h with h | h
  · change (if v = 0 ∧ t = 4 then some 1 else none) = some b at h
    split at h
    · next h' => exact ⟨(Option.some.inj h).symm, h'.2.ge⟩
    · cases h
  · exact ⟨(block_calls h).1, by have := (block_calls h).2; omega⟩

/-- What both runs have in common of the rules. All that is left is what is signed at time 4. -/
theorem follows_run (hc : c.Fine) (more : ∀ v ∈ c.more, ∃ i, (run c).OwnFirst v 4 i ∧ ((run c).within v 4 i).MaySign 1 2 1) : (run c).Follows where
  start := fun _ _ => rfl
  votes := by
    rintro (_ | s) v hv
    · obtain ⟨m, e, he, hd, op, -⟩ := goes hc v
      exact ⟨Or.inr ⟨rfl, 1, he⟩, 0, by rw [e]; exact hd, Or.inl ⟨text.proposal 1, by rw [e]; exact op, rfl, rfl⟩⟩
    · change v ∈ (if s + 1 + 1 = 0 then ({0} : Set N2) else if s + 1 + 1 = 1 then c.committee else ∅) at hv
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hv; exact hv.elim
  proposes := by
    rintro (_ | s) p Q hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hl)
      refine ⟨⟨fun t _ h => show t ≤ 6 by omega, fun t _ _ => no_restart⟩, ?_, rfl⟩
      have hk : ((run c).state 0 4).known = K0 := congrArg (fun n => n.2.1) (has4 0)
      have hv : ((run c).state 0 4).had 0 4 (4 * 0 + 4) = full (one 0) (4 * 0 + 4) := by
        have a1 : by' (((run c).state 0 4).votes 0) (4 * 0 + 4) = one 0 := by
          rw [show ((run c).state 0 4).votes = V2 from congrArg Prod.fst (has4 0), show V2 0 = {((0, 0), 2)} from Function.update_self ..]
          ext y; exact ⟨fun ⟨_, _, h⟩ => congrArg Prod.fst h, fun h => ⟨2, by omega, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩
        unfold TodayCalls.State.had full
        rw [a1]
        refine congrArg (fun S => (⟨one 0, S, _⟩ : Look N2 Bl)) (Set.ext fun y => ⟨And.left, fun h => ⟨h, ?_⟩⟩)
        rw [show y.2 = 0 from congrArg Prod.snd h, hk, show ((run c).state 0 4).came = fun _ => 0 from congrArg (fun n => n.2.2.1) (has4 0)]
        exact ⟨⟨rfl, Nat.zero_le _⟩, le_rfl⟩
      refine ⟨rfl, rfl, (by decide : (0 : Bl) < 1), hv.symm, 0, ?_, .refl, Set.eq_empty_iff_forall_notMem.2 ?_⟩
      · refine ⟨Or.inl (by unfold TodayCalls.State.limits; rw [hk]; rfl), ?_⟩
        rintro X (h | ⟨i, L, ⟨L', h, -⟩, -⟩)
        · rw [h]; unfold TodayCalls.State.limits; rw [hk]; exact le_rfl
        · rw [show LockState.locks (B := Bl) ((run c).state 0 4).locks = ∅ from none4 hc 0] at h; exact h.elim
      · rintro D ⟨h1, ⟨-, W, ⟨hW, -⟩, h2⟩, -⟩
        change W ∈ ((run c).state 0 4).known.chains at hW
        rw [hk] at hW
        obtain rfl : W = 0 := hW
        exact absurd (h1.lt.trans_le h2) (lt_irrefl _)
    · change (p, Q) ∈ (if s + 1 + 1 = 1 then ({(0, text.proposal 1)} : Set (N2 × Proposal N2 Bl)) else ∅) at hl
      rw [ite_eq_right (by omega)] at hl; exact hl.elim
  signed := by
    rintro v - t p (⟨rfl, rfl⟩ | ⟨rfl, hv, rfl⟩)
    swap; · exact ⟨show 4 ≤ 6 by omega, more v hv⟩
    refine ⟨show 3 ≤ 6 by omega, 0, fun _ h => absurd h List.not_mem_nil, 0, Or.inr ?_, rfl, ⟨le_rfl, rfl⟩, fun _ _ => Fin.zero_le _⟩
    have e : has ((run c).state v 3) = (V2, K0, fun _ => 0, 0) := by rw [has_succ, steps, has2]; simp [calls]
    change 0 = ((run c).state v 3).known.root
    rw [show ((run c).state v 3).known = K0 from congrArg (fun n => n.2.1) e]; rfl
  sleeps := by
    intro v t h
    have h : 6 < t := not_le.1 h
    refine ⟨ite_eq_right (by omega), Or.inl ⟨?_, fun h' => ?_⟩⟩
    · change calls c v (t + 1) = []
      unfold calls
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have h' : t + 1 ≤ 6 := h'
      omega
  genuine := by
    intro v t s y X _ _ h
    rcases vote_calls hc h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hy, rfl⟩
    exacts [⟨Or.inl rfl, fun _ => rfl⟩, ⟨Or.inl hy, fun _ => rfl⟩]
  unforged := by
    rintro v t b h u - p hp
    obtain ⟨rfl, ht⟩ := blocks h
    rcases hp with ⟨-, hp⟩ | ⟨h, -⟩
    · exact ⟨3, by omega, Or.inl ⟨rfl, hp⟩⟩
    · exact absurd h (by decide)

/-- What both runs have in common of what is assumed. `finals` are their votes to finalize genesis, which block 1 has justified. -/
theorem assumed (hc : c.Fine) {finals : N2 → Nat → Set (Nat × Bl)} (hf : ∀ v t, ∀ p ∈ finals v t, p = (1, 0) ∧ ∃ i, (run c).OwnFirst v t i ∧
    ((run c).within v t i).known = K1 ∧ ∃ L, (t / 4, L) ∈ LockState.locks (B := Bl) ((run c).within v t i).locks ∧ L.block = 1 ∧ t / 4 ≤ L.last) :
    Assumed (run c) (fun _ => c.committee) finals where
  members := by
    rintro s v (h | h)
    · change v ∈ (if s = 0 then ({0} : Set N2) else if s = 1 then c.committee else ∅) at h
      split at h
      · rw [Set.mem_singleton_iff.1 h]; exact hc.zero
      split at h
      exacts [h, h.elim]
    · exact h.elim
  peopled := fun _ => (Set.ncard_pos (Set.toFinite _)).2 ⟨0, hc.zero⟩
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
    · change .vote 1 u X ∈ ((run c).step v (4 * 1)).take (untilVote (run c) v 1) at h
      rw [turn hc, show 4 * 1 = 4 from rfl, step4] at h
      simp at h
    · exact hv.elim
  casts := by
    rintro s u - v t X h
    rcases vote_calls hc h with ⟨h, -⟩ | ⟨h, -, rfl⟩
    · omega
    obtain rfl : s = 0 := by omega
    obtain ⟨m, e, -, -, -, k⟩ := goes hc u
    refine ⟨by rw [e, k]; exact Or.inr rfl, fun Y h => ?_⟩
    rw [turn hc, show 4 * (0 + 1) = 4 from rfl, step4] at h
    simp at h
  justified := by
    rintro u - t p hp
    obtain ⟨rfl, i, h1, k, L, h2, h3, h4⟩ := hf u t p hp
    exact ⟨i, h1, 1, by rw [k]; exact Or.inr rfl, Or.inl ⟨L, ⟨_, h2, h4⟩, h3.ge⟩, all_passed fun _ => Or.inl ⟨le_rfl, rfl⟩⟩
  unforged := by
    rintro v t b h u - p hp
    obtain ⟨rfl, -⟩ := blocks h
    exact absurd hp.1 (by decide)
  genesis := Set.eq_empty_iff_forall_notMem.2 fun _ h => absurd h.1 (by decide)

/-! ### Both nodes vote -/

theorem both_follows : (run both).Follows := follows_run both_fine fun _ h => h.elim

/-- Both sign to finalize genesis, once they have confirmed block 1. -/
def finals (_ : N2) (t : Nat) : Set (Nat × Bl) := {p | t = 6 ∧ p = (1, 0)}

theorem both_assumed : Assumed (run both) (fun _ => both.committee) finals := assumed both_fine <| by
  rintro v t p ⟨rfl, rfl⟩
  obtain ⟨w, hw, hb, -⟩ := both_confirms v
  have e6 : (run both).step v 6 = [] := by rw [steps]; simp [calls]
  have k5 : ∀ i, 1 ≤ i → ((run both).within v 5 i).known = K1 := fun i hi => by
    have : (run both).within v 5 i = (run both).within v 5 1 := by
      have e : len (run both) v 5 = 1 := by unfold len; rw [step5]; rfl
      rw [within_len (e.trans_le hi), e]
    rw [this]
    have hw : (run both).within v 5 1 = ((run both).state v 5).take 6 (.vote 1 (1 - v) 1) := by unfold Run.within; rw [step5]; rfl
    exact congrArg (fun n => n.2.1) (show has ((run both).within v 5 1) = (V6 v, K1, came5, 0) by rw [hw, has_take, has5]; exact on3 v)
  have k6 : ∀ i, ((run both).within v 6 i).known = K1 := fun i => by
    have : (run both).within v 6 i = (run both).state v 6 := by unfold Run.within; rw [e6]; simp
    rw [this, show ((run both).state v 6).known = _ from (succ_view (r := run both) v 5).2.1]
    exact k5 _ (by unfold len; rw [step5]; exact le_rfl)
  obtain ⟨L, h1, h2, h3, -⟩ := own_lock both_follows le_rfl le_rfl hw 6 0 (Or.inl (by omega)) (by omega) fun t' i' h1 h2 => by
    have k : ((run both).within v t' i').known = K1 := by
      rcases (by omega : t' = 5 ∧ 1 ≤ i' ∨ t' = 6) with ⟨rfl, h⟩ | rfl
      exacts [k5 _ h, k6 _]
    rw [hb]; exact fits1 k
  exact ⟨rfl, 0, fun _ h => absurd h List.not_mem_nil, k6 0, L, h1, h2.trans hb, by omega⟩

/-- **The rules can be met with an early confirmation.** There is a run that meets all that
`NodeClaims` asks for, in which every node confirms the only new block of slot 1 early. Both vote for
it early, and both sign to finalize a block. -/
theorem confirmOccurs : ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B) (k c : Nat) (committee : Nat → Set V) (x : Text V B)
    (r : TodayCalls.Run (nodes k c committee x)) (finals : V → Nat → Set (Nat × B)),
    2 ≤ k ∧ 2 ≤ c ∧ x.Valid ∧ r.Follows ∧ Assumed r committee finals ∧ 3 * r.honestᶜ.ncard < 2 * Nat.card V ∧ Chain.FewOthers (fun _ A => A.ncard) committee r.others ∧
      ∃ p Q, (p, Q) ∈ r.leaders 1 ∧ Q.block ≠ ⊥ ∧ ∀ v, v ∈ r.voters 1 ∧ v ∈ r.early 1 ∧ (writes r).Shows v 1 Q.block ∧ ∃ t, (finals v t).Nonempty := by
  refine ⟨N2, Bl, inferInstance, inferInstance, inferInstance, 2, 2, fun _ => both.committee, text, run both, finals, le_rfl, le_rfl, valid, both_follows, both_assumed, ?_, fun s _ => ?_,
    0, text.proposal 1, rfl, (by decide : (1 : Bl) ≠ 0), fun v => ⟨Set.mem_univ v, ?_, ?_, 6, _, rfl, rfl⟩⟩
  · rw [show (run both).honest = Set.univ from rfl, Set.compl_univ, Set.ncard_empty]; simp
  · beta_reduce
    rw [show (run both).others s = ∅ from rfl, Set.ncard_empty]; exact (Set.ncard_pos (Set.toFinite _)).2 ⟨0, both_fine.zero⟩
  · obtain ⟨-, -, h, -⟩ := goes both_fine v
    exact ⟨1, h⟩
  · obtain ⟨w, h, hb, -⟩ := both_confirms v
    refine ⟨w, List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨0, ?_, h⟩)), hb.ge⟩
    rw [show 4 * 1 + 1 = 5 from rfl, step5]; exact List.mem_range.2 Nat.zero_lt_one

/-- info: 'Consensus.Layers.Optimistic.Both.confirmOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms confirmOccurs

/-! ### One node is the committee -/

/-- The first two calls of the proposer are its own block and its own vote. -/
theorem alone_first : (run alone).OwnFirst 0 4 2 := fun a h => by
  rw [step4] at h
  rcases h with _ | ⟨_, _ | ⟨_, h⟩⟩
  exacts [Or.inl ⟨1, rfl, rfl⟩, Or.inr ⟨1, rfl⟩, by cases h]

theorem alone_follows : (run alone).Follows := follows_run alone_fine <| by
  rintro v (rfl : v = 0)
  obtain ⟨L, h1, h2, h3⟩ := alone_lock 0
  refine ⟨2, alone_first, 1, Or.inl ⟨L, ⟨_, h1, h3⟩, h2.ge⟩, rfl, ⟨le_rfl, rfl⟩, fun A ⟨_, h⟩ => ?_⟩
  have h : A.val + 1 = 2 := h
  rw [Fin.le_def]; change 1 ≤ A.val; omega

/-- It also signs to finalize genesis with this lock. -/
def aloneFinals (v : N2) (t : Nat) : Set (Nat × Bl) := {p | v = 0 ∧ t = 4 ∧ p = (1, 0)}

theorem alone_assumed : Assumed (run alone) (fun _ => alone.committee) aloneFinals := assumed alone_fine <| by
  rintro v t p ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, 2, alone_first, ?_, alone_lock 0⟩
  exact congrArg (fun n => n.2.1) (show has ((run alone).within 0 4 2) = (V5 0, K1, came5, 0) by
    rw [alone42, within41, has_take, has_take, has4, show (Pn alone).text = text from rfl, on1]; exact on2 0)

/-- **A committee of one member can do all of it at once.** There is a run that meets all that
`NodeClaims` asks for, in which the leader of slot 1 is the whole committee. It proposes a block, votes
for it and confirms it early. At the start of the slot it already signs with the new lock, to leave the
height of this block and to finalize the one before. -/
theorem aloneOccurs : ∃ (V B : Type) (_ : Finite V) (_ : PartialOrder B) (_ : OrderBot B) (k c : Nat) (committee : Nat → Set V) (x : Text V B)
    (r : TodayCalls.Run (nodes k c committee x)) (finals : V → Nat → Set (Nat × B)),
    2 ≤ k ∧ 2 ≤ c ∧ x.Valid ∧ r.Follows ∧ Assumed r committee finals ∧ 3 * r.honestᶜ.ncard < 2 * Nat.card V ∧ Chain.FewOthers (fun _ A => A.ncard) committee r.others ∧
      ∃ v Q, committee 1 = {v} ∧ (v, Q) ∈ r.leaders 1 ∧ Q.block ≠ ⊥ ∧ v ∈ r.voters 1 ∧ (writes r).Shows v 1 Q.block ∧
        (x.record.height Q.block, Q.block) ∈ r.signs v (4 * 1) ∧ (finals v (4 * 1)).Nonempty := by
  refine ⟨N2, Bl, inferInstance, inferInstance, inferInstance, 2, 2, fun _ => alone.committee, text, run alone, aloneFinals, le_rfl, le_rfl, valid, alone_follows, alone_assumed, ?_, fun s _ => ?_,
    0, text.proposal 1, rfl, rfl, (by decide : (1 : Bl) ≠ 0), rfl, ?_, Or.inr ⟨rfl, rfl, rfl⟩, _, rfl, rfl, rfl⟩
  · rw [show (run alone).honest = Set.univ from rfl, Set.compl_univ, Set.ncard_empty]; simp
  · beta_reduce
    rw [show (run alone).others s = ∅ from rfl, Set.ncard_empty]; exact (Set.ncard_pos (Set.toFinite _)).2 ⟨0, alone_fine.zero⟩
  · obtain ⟨w, h, hb, -⟩ := alone_confirms 0
    refine ⟨w, List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨1, ?_, h⟩)), hb.ge⟩
    rw [turn alone_fine, show 4 * 1 = 4 from rfl, step4]; exact .head _

/-- info: 'Consensus.Layers.Optimistic.Both.aloneOccurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aloneOccurs

end Consensus.Layers.Optimistic.Both
end
