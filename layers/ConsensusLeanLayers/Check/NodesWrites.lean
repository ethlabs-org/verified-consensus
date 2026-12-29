module
public import ConsensusLeanLayers.Check.NodesLocksRun

@[expose] public section

/-! # What nodes had when they confirmed a block early

Not part of the design and not measured. The votes and limits of each early confirmation, their
order, and that a node confirms when it has to (`must_ok`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}
  {r : TodayCalls.Run (nodes k c committee x)}

theorem confirmed_is {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) : let n := r.within v t (i + 1)
    ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) ∧ n.Joined (t + 1) ∧ w.votes = n.had ((t + 1) / 4) ((t + 1) % 4) (t + 1) ∧ w.limits = n.limits ∧
      pick cnt committee x.rank (lks (r.within v t i)) n.limits ((t + 1) / 4) (n.had ((t + 1) / 4) ((t + 1) % 4) (t + 1)) = some w.block := by
  unfold confirmed at h
  dsimp only at h
  split at h
  · next hc =>
    obtain ⟨C, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨hc.2.1, hc.2.2, rfl, rfl, hp⟩
  · cases h

/-- Only a call confirms. -/
theorem confirmed_lt {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) : i < len r v t := by
  unfold confirmed at h
  dsimp only at h
  split at h
  · next hc =>
    obtain ⟨a, ha, -⟩ := hc.1
    exact (List.getElem?_eq_some_iff.1 ha).1
  · cases h

theorem writes_from {v : V} {s d : Nat} {w : Write V B} (h : w ∈ writes r v s d) :
    (d = 1 ∧ ∃ i < untilVote r v s, i < len r v (4 * s) ∧ confirmed r v (4 * s) i = some w) ∨
    (d = 2 ∧ ∃ t i, (t = 4 * s ∨ t = 4 * s + 1) ∧ i < len r v t ∧ confirmed r v t i = some w) := by
  unfold writes at h
  dsimp only at h
  split at h
  · next hd =>
    obtain ⟨i, hi, hw⟩ := List.mem_filterMap.1 h
    rw [List.take_range, List.mem_range] at hi
    exact Or.inl ⟨hd, i, hi.trans_le (Nat.min_le_left ..), hi.trans_le (Nat.min_le_right ..), hw⟩
  split at h
  · next hd =>
    refine Or.inr ⟨hd, ?_⟩
    rcases List.mem_append.1 h with h | h <;> obtain ⟨i, hi, hw⟩ := List.mem_filterMap.1 h
    · exact ⟨_, i, Or.inl rfl, List.mem_range.1 (List.mem_of_mem_drop hi), hw⟩
    · exact ⟨_, i, Or.inr rfl, List.mem_range.1 hi, hw⟩
  · cases h

theorem in_writes {v : V} {s t i : Nat} {w : Write V B} (ht : t = 4 * s ∨ t = 4 * s + 1) (hi : i < len r v t) (h : confirmed r v t i = some w) : w ∈ (writes r).all v s := by
  unfold Quick.all writes
  dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
  rcases ht with rfl | rfl
  · rw [← List.append_assoc, ← List.filterMap_append, List.take_append_drop]
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, h⟩)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, h⟩))

theorem all_from {v : V} {s : Nat} {w : Write V B} (h : w ∈ (writes r).all v s) : ∃ t i, (t = 4 * s ∨ t = 4 * s + 1) ∧ i < len r v t ∧ confirmed r v t i = some w := by
  rcases List.mem_append.1 h with h | h <;> rcases writes_from h with ⟨-, i, -, h1, h2⟩ | ⟨-, h⟩
  exacts [⟨_, i, Or.inl rfl, h1, h2⟩, h, ⟨_, i, Or.inl rfl, h1, h2⟩, h]

/-- There are none in slot 0. -/
theorem start_ok (v : V) (d : Nat) : writes r v 0 d = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
  obtain ⟨t, i, ht, h⟩ : ∃ t i, t ≤ 1 ∧ confirmed r v t i = some w := by
    rcases writes_from hw with ⟨-, i, -, -, h⟩ | ⟨-, t, i, ht, -, h⟩
    · exact ⟨_, i, by omega, h⟩
    · exact ⟨t, i, by omega, h⟩
  have := (confirmed_is h).2.1.1
  omega

/-! ### Votes -/

/-- A vote that a node has came in the calls so far. -/
theorem within_fine (v : V) (t : Nat) : ∀ i, Fine (t + 1) (fun a d => a ≤ t ∧ Calls r v a d ∨ a = t + 1 ∧ d ∈ (r.step v t).take i) (r.within v t i) := by
  intro i
  induction i with
  | zero => exact (fine (r := r) v t).1.mono (Nat.le_succ t) fun a ha d hd => Or.inl ⟨ha, hd⟩
  | succ i ih =>
    have mono : ∀ a ≤ t + 1, ∀ d, (a ≤ t ∧ Calls r v a d ∨ a = t + 1 ∧ d ∈ (r.step v t).take i) → (a ≤ t ∧ Calls r v a d ∨ a = t + 1 ∧ d ∈ (r.step v t).take (i + 1)) :=
      fun a _ d h => h.imp_right fun h => ⟨h.1, List.take_subset_take_left _ (Nat.le_succ i) h.2⟩
    rcases Nat.lt_or_ge i (len r v t) with hi | hi
    · obtain ⟨d, -, ed, e⟩ := within_succ hi
      rw [e]
      exact (take_ok (Nat.lt_succ_self t) (ih.mono le_rfl mono) (Or.inr ⟨rfl, List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt (Nat.lt_succ_self i)]; exact ed)⟩)).1
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih.mono le_rfl mono

/-! ### Growing within a slot -/

theorem slot_within {v : V} {s t i : Nat} (ht : t = 4 * s ∨ t = 4 * s + 1) : Grows (r.state v (4 * s)).known (r.within v t i).known :=
  (later_state (r := r) v (show 4 * s ≤ t by omega)).1.grows.trans (later_within v t (Nat.zero_le i)).1.grows
/-- **A node votes with what it knows after the calls until its vote**, with the one that makes it vote. -/
theorem voting_within (v : V) (s : Nat) : (r.voting v s).known = (r.within v (4 * s + 4) (untilVote r v (s + 1))).known ∧ (r.voting v s).votes = (r.within v (4 * s + 4) (untilVote r v (s + 1))).votes := by
  classical
  rcases voting_cases (r := r) v s with ⟨j, -, h1, h2, e, -⟩ | ⟨h1, e, -⟩
  · have hn : untilVote r v (s + 1) = j + 1 := by
      unfold untilVote
      rw [dite_eq_left ⟨j + 1, h2⟩]
      exact (Nat.find_eq_iff _).2 ⟨h2, fun l hl => h1 l (by omega)⟩
    rw [e, hn]; exact ⟨rfl, rfl⟩
  · have hn : untilVote r v (s + 1) = len r v (4 * s + 4) := by
      unfold untilVote
      exact dite_eq_right fun ⟨j, hj⟩ => h1 j hj
    have sv := succ_view (r := r) v (4 * s + 4)
    rw [e, hn]; exact ⟨sv.2.1, sv.1⟩
/-- What it is by the end of the calls that count for the vote, or for the slot. -/
theorem within_one {v : V} {s i : Nat} (hi : i < untilVote r v (s + 1)) : ∃ n, (r.voting v s).known = (r.within v (4 * s + 4) n).known ∧ (r.voting v s).votes = (r.within v (4 * s + 4) n).votes ∧ i + 1 ≤ n :=
  ⟨_, (voting_within v s).1, (voting_within v s).2, hi⟩
theorem within_two {v : V} {s t i : Nat} (ht : t = 4 * s ∨ t = 4 * s + 1) : Grows (r.within v t i).known (r.state v (4 * s + 2)).known := by
  have h1 : Grows (r.within v t i).known (r.state v (t + 1)).known := by
    rw [(succ_view (r := r) v t).2.1, within_min v t i]
    exact (later_within v t (Nat.min_le_right ..)).1.grows
  exact h1.trans (later_state v (by omega)).1.grows

theorem slot_pos {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) : 1 ≤ (t + 1) / 4 := (confirmed_is h).2.1.1

/-- **At each write a node goes by what it knows then.** -/
theorem moments_ok (v : V) (s d : Nat) (w : Write V B) (hw : w ∈ writes r v s d) : ∃ N, Between x.record x.justified r.knows r.paper v (4 * s) (4 * s + d) N ∧
    w.limits = N.limits x.record ∧ w.votes.resolved = {y ∈ w.votes.all | y.2 ∈ N.chains ∧ N.root ≤ y.2} := by
  obtain ⟨t, i, ht, hc, up⟩ : ∃ t i, (t = 4 * s ∨ t = 4 * s + 1) ∧ confirmed r v t i = some w ∧ Grows (r.within v t (i + 1)).known (r.at v (4 * s + d)).known := by
    rcases writes_from hw with ⟨rfl, i, h1, -, h3⟩ | ⟨rfl, t, i, ht, -, h3⟩
    · refine ⟨_, i, Or.inl rfl, h3, ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := slot_pos h3; omega⟩
      obtain ⟨n, e, -, hn⟩ := within_one h1
      rw [show 4 * (s + 1) + 1 = 4 * s + 5 by omega, at_vote, e]
      exact (later_within v _ hn).1.grows
    · refine ⟨t, i, ht, h3, ?_⟩
      rw [at_id (by omega)]; exact within_two ht
  obtain ⟨-, -, e1, e2, -⟩ := confirmed_is hc
  have F := (fine (r := r) v t).2 (i + 1)
  have lo : Grows (r.at v (4 * s)).known (r.within v t (i + 1)).known := by rw [at_id (by omega)]; exact slot_within ht
  refine ⟨(r.within v t (i + 1)).known, ⟨⟨lo.1, up.1⟩, F.sane.below, ⟨lo.2, up.2⟩, F.sane.root, F.sane.pair⟩, e2, ?_⟩
  rw [e1]
  refine Set.ext fun y => and_congr_right fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (F.came _ h.1).1.trans (by omega)⟩, h.2⟩⟩

/-- **A member of the committee voted for what a node confirms**, or for a block above it, and the node has this block. -/
theorem write_voter [Finite V] {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop} (ha : Assumed r committee finals enough) {v : V} {t i : Nat} {w : Write V B} (h : confirmed r v t i = some w) :
    ∃ y ∈ committee ((t + 1) / 4), ∃ X a, ((y, X), a) ∈ (r.within v t (i + 1)).votes ((t + 1) / 4) ∧ X ∈ (r.within v t (i + 1)).known.chains ∧ w.block ≤ X := by
  obtain ⟨-, -, -, -, hp⟩ := confirmed_is h
  obtain ⟨s, hs⟩ : ∃ s, (t + 1) / 4 = s + 1 := ⟨(t + 1) / 4 - 1, by have := slot_pos h; omega⟩
  rw [hs] at hp ⊢
  have h1 := (pick_deepest hp).1.2.1
  change 3 * (committee (s + 1)).ncard ≤ 4 * (backers _ w.block ∩ committee (s + 1)).ncard at h1
  have h2 := ha.peopled (s + 1)
  obtain ⟨y, ⟨X, ⟨⟨a, -, h4⟩, ⟨h5, -⟩, -⟩, h6⟩, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := backers ((r.within v t (i + 1)).had (s + 1) ((t + 1) % 4) (t + 1)) w.block ∩ committee (s + 1)) (by omega)
  exact ⟨y, hy, X, a, h4, h5, h6⟩

theorem genuine_ok (h : r.Follows) (v : V) (s : Nat) (w : Write V B) (hw : w ∈ (writes r).all v s) : w.votes.resolved ⊆ w.votes.all ∧
    ∀ y X, (y, X) ∈ w.votes.all → (y ∈ r.voters s ∨ y ∈ r.others s) ∧ (y ∈ r.voters s → X = r.vote s y) := by
  obtain ⟨t, i, ht, -, hc⟩ := all_from hw
  obtain ⟨-, -, e1, -⟩ := confirmed_is hc
  rw [e1]
  refine ⟨fun y hy => hy.1, ?_⟩
  rintro y X ⟨a, -, ha⟩
  rw [show (t + 1) / 4 = s by omega] at ha
  obtain ⟨h1, h2⟩ := ((fine (r := r) v t).2 (i + 1)).votes s _ ha
  exact h.genuine v a s y X ((late_votes v t).2 (i + 1) s _ ha) (h1.trans (by omega)) (from_calls h2)

/-- A node that stays awake still has these votes. -/
theorem own_ok (v : V) (s d : Nat) (hu : v ∈ r.paper.up s d) (w : Write V B) (hw : w ∈ writes r v s d) : w.votes.all ⊆ r.paper.seen v s d := by
  have key : ∀ {t i}, (t = 4 * s ∨ t = 4 * s + 1) → confirmed r v t i = some w → (r.within v t (i + 1)).votes s ⊆ (r.at v (4 * s + d)).votes s → d ≤ 6 → w.votes.all ⊆ r.paper.seen v s d := by
    intro t i ht hc hs hd
    obtain ⟨-, -, e1, -⟩ := confirmed_is hc
    rw [e1, seen_eq v hd]
    rintro y ⟨a, -, ha⟩
    rw [show (t + 1) / 4 = s by omega] at ha
    exact ⟨a, hs ha⟩
  rcases writes_from hw with ⟨rfl, i, h1, h2, h3⟩ | ⟨rfl, t, i, ht, h2, h3⟩
  · refine key (Or.inl rfl) h3 ?_ (by omega)
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := slot_pos h3; omega⟩
    obtain ⟨n, -, e, hn⟩ := within_one h1
    rw [show 4 * (s + 1) + 1 = 4 * s + 5 by omega, at_vote, e]
    have hu := (up_upTo (by omega)).1 hu
    exact ((later_within v (4 * s + 4) hn).2 fun l _ _ => no_restart (hu.2 _ (by omega) (by omega))).keeps _
  · refine key ht h3 ?_ (by omega)
    have hu := (up_upTo (by omega)).1 hu
    rw [at_id (by omega)]
    have h4 : (r.within v t (i + 1)).votes s ⊆ (r.state v (t + 1)).votes s := by
      rw [(succ_view (r := r) v t).1]
      exact ((later_within v t (show i + 1 ≤ len r v t from h2)).2 fun l _ _ => no_restart (hu.2 _ (by omega) (by omega))).keeps _
    exact h4.trans (((later_state v (show t + 1 ≤ 4 * s + 2 by omega)).2 fun τ a b => hu.2 τ (by omega) b).keeps s)

theorem order_ok {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop} (ha : Assumed r committee finals enough) (s : Nat) : ∃ place : V → Nat, ∀ v ∈ r.voters s, ∀ w ∈ writes r v s 1, ∀ y ∈ r.voters s,
    (y, r.vote s y) ∈ w.votes.all → place y < place v := by
  obtain ⟨place, hp⟩ := ha.order s
  refine ⟨place, fun v hv w hw y hy hm => ?_⟩
  obtain ⟨-, i, h1, h2, h3⟩ := (writes_from hw).resolve_right fun h => by have := h.1; omega
  obtain ⟨-, -, e1, -⟩ := confirmed_is h3
  rw [e1] at hm
  obtain ⟨a, -, hm⟩ := hm
  rw [show (4 * s + 1) / 4 = s by omega] at hm
  have h4 := (late_votes v (4 * s)).2 (i + 1) s _ hm
  rcases ((within_fine v (4 * s) (i + 1)).votes s _ hm).2 with ⟨h5, -⟩ | ⟨-, h5⟩
  · exact absurd h4 (not_lt.2 h5)
  · exact hp v hv y hy _ (List.take_subset_take_left _ (Nat.succ_le_of_lt h1) h5)

theorem direct_ok {P : TodayCalls.Parts V B} {r : TodayCalls.Run P} {enough : B → Set V → Prop} (hx : P.text.Valid enough) (hd : ∀ b ≠ ⊥, (P.text.proposal b).parent ⋖ b) (s : Nat) (v : V) (Q : Proposal V B) (hQ : Q ∈ r.paper.received s v) : Q.parent ⋖ Q.block := by
  rcases s with _ | s
  · exact hQ.elim
  obtain ⟨b, ⟨-, -, h2⟩, rfl⟩ := hQ
  have hb : b ≠ ⊥ := by rintro rfl; have := hx.genesis.2; have h2 : P.text.slot ⊥ = s + 1 := h2; omega
  exact (hx.proposes b hb).1.symm ▸ hd b hb

/-! ### What holds through the calls of a slot -/

/-- What each call of slot `s + 1` keeps, up to its count, and each vote, holds until then. -/
theorem slot_keeps {v : V} {s : Nat} (M : TodayCalls.State (nodes k c committee x) → Prop) (h0 : M (r.state v (4 * s + 4)))
    (call : ∀ t i d, (t = 4 * s + 4 ∨ t = 4 * s + 5) → i < len r v t → (r.step v t)[i]? = some d → r.within v t (i + 1) = (r.within v t i).take (t + 1) d → M (r.within v t i) → M (got (t + 1) (r.within v t i) d))
    (settle : ∀ n s', M n → M (n.settle s')) : (∀ i, M (r.within v (4 * s + 4) i)) ∧ M (r.state v (4 * s + 5)) ∧ ∀ i, M (r.within v (4 * s + 5) i) := by
  have step : ∀ t, (t = 4 * s + 4 ∨ t = 4 * s + 5) → M (r.state v t) → ∀ i, M (r.within v t i) := by
    intro t ht h i
    induction i with
    | zero => exact h
    | succ i ih =>
      rcases Nat.lt_or_ge i (len r v t) with hi | hi
      · obtain ⟨d, -, ed, e⟩ := within_succ hi
        have g := call t i d ht hi ed e ih
        rcases take_cases (t + 1) (r.within v t i) d with e' | ⟨-, s', -, e'⟩ <;> rw [e, e']
        exacts [g, settle _ _ g]
      · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih
  have h1 := step _ (Or.inl rfl) h0
  have h2 : M (r.state v (4 * s + 5)) := by
    rcases state_succ (r := r) v (4 * s + 4) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [show 4 * s + 5 = 4 * s + 4 + 1 by omega, e]
    · rcases act_cases (r.within v (4 * s + 4) (len r v (4 * s + 4))) (4 * s + 4 + 1) with ⟨e, -⟩ | ⟨-, s', -, -, e⟩ | ⟨-, s', ht, -⟩
      · rw [e]; exact h1 _
      · rw [e]; exact settle _ _ (h1 _)
      · omega
    · exact h1 _
  exact ⟨h1, h2, step _ (Or.inr rfl) h2⟩

/-- Each lock that still binds comes from one that the node had before slot `s + 1`, or from what it confirmed early in it. -/
def From (r : TodayCalls.Run (nodes k c committee x)) (v : V) (s : Nat) (n : TodayCalls.State (nodes k c committee x)) : Prop :=
  ∀ y ∈ (lks n).locks, s < y.2.last → (∃ L ∈ (stk r v s).all, y.2.block ≤ L.block) ∨ ∃ w ∈ (writes r).all v (s + 1), y.2.block ≤ w.block

theorem from_settle {v : V} {s : Nat} {n : TodayCalls.State (nodes k c committee x)} (s' : Nat) (h : From r v s n) : From r v s (n.settle s') := by
  rintro y ⟨L, h1, -, e⟩ hl
  rw [e] at hl ⊢
  have e2 : (n.limits.pull L (if y.1 < s' then givingUp cnt committee s' (n.view s') L else L)).last = L.last := by
    refine pull_le.2.trans ?_
    split
    · exact (backTo_le _ L).2
    · rfl
  rw [e2] at hl
  exact (h (y.1, L) h1 hl).imp (fun ⟨M, a, b⟩ => ⟨M, a, pull_le.1.trans b⟩) fun ⟨M, a, b⟩ => ⟨M, a, pull_le.1.trans b⟩

theorem from_call {v : V} {s t i : Nat} {d : Call V B} (ht : t = 4 * s + 4 ∨ t = 4 * s + 5) (hi : i < len r v t) (ed : (r.step v t)[i]? = some d) (e : r.within v t (i + 1) = (r.within v t i).take (t + 1) d)
    (h : From r v s (r.within v t i)) : From r v s (got (t + 1) (r.within v t i) d) := by
  intro y hy hl
  obtain ⟨-, -, ⟨-, g⟩ | ⟨-, -, w, g1, g2, g3⟩⟩ := call_locks ed e
  · rw [g] at hy; exact h y hy hl
  · rw [g3] at hy
    unfold check at hy
    rw [g2] at hy
    rcases hy with ⟨L, h1, h2, e⟩ | hy
    · rw [e] at hl ⊢
      exact (h (y.1, L) h1 hl).imp (fun ⟨M, a, b⟩ => ⟨M, a, pull_le.1.trans b⟩) fun ⟨M, a, b⟩ => ⟨M, a, pull_le.1.trans b⟩
    · rw [Set.mem_singleton_iff.1 hy]
      exact Or.inr ⟨w, in_writes (by omega) hi g1, pull_le.1⟩

theorem from_start (h : r.Follows) (hk : 1 ≤ k) (v : V) (s : Nat) : ∀ y ∈ (lk r v (4 * s + 2)).locks, s < y.2.last → ∃ L ∈ (stk r v s).all, y.2.block ≤ L.block :=
  fun y hy hl => ⟨y.2, (Rel.all (st := lk r v (4 * s + 2)) (fit h hk v s).rel y.2).2 ⟨⟨y.1, hy⟩, hl⟩, le_rfl⟩
theorem wait_locks (v : V) (s : Nat) : (lk r v (4 * s + 3)).locks = (lk r v (4 * s + 2)).locks ∧ (lk r v (4 * s + 4)).locks = (lk r v (4 * s + 2)).locks := by
  have h1 := (step_quiet (r := r) (v := v) (t := 4 * s + 2) (Q := False) (by omega) False.elim).1
  exact ⟨h1, ((step_quiet (r := r) (v := v) (t := 4 * s + 3) (Q := False) (by omega) False.elim).1).trans h1⟩

theorem slot_from (h : r.Follows) (hk : 1 ≤ k) (v : V) (s : Nat) :
    (∀ i, From r v s (r.within v (4 * s + 4) i)) ∧ From r v s (r.state v (4 * s + 5)) ∧ ∀ i, From r v s (r.within v (4 * s + 5) i) :=
  slot_keeps (From r v s) (fun y hy hl => Or.inl (from_start h hk v s y (by rw [← (wait_locks v s).2]; exact hy) hl)) (fun _ _ _ ht hi ed e h => from_call ht hi ed e h) fun _ s' h => from_settle s' h

/-! ### When a node has to confirm -/

theorem deepest_exists {rank : B → Nat} (hr : rank.Injective) {S : Set B} (hS : S.Finite) (hne : S.Nonempty) : ∃ C, Deepest rank S C := by
  obtain ⟨F, rfl⟩ := hS.exists_finset_coe
  obtain ⟨D, hD, h1⟩ := Finset.exists_max_image F (fun A => ({X | X ≤ A} : Set B).ncard) hne
  have hS' : ({A ∈ (F : Set B) | ({X | X ≤ A} : Set B).ncard = ({X | X ≤ D} : Set B).ncard} : Set B).Finite := F.finite_toSet.subset fun _ h => h.1
  obtain ⟨G, hG⟩ := hS'.exists_finset
  obtain ⟨C, hC, h2⟩ := Finset.exists_min_image G rank ⟨D, (hG D).2 ⟨hD, rfl⟩⟩
  obtain ⟨hC, hCD⟩ := (hG C).1 hC
  refine ⟨C, hC, fun A hA hne => ?_⟩
  rcases (h1 A hA).lt_or_eq with h | h
  · exact Or.inl (h.trans_eq hCD.symm)
  · exact Or.inr ⟨h.trans hCD.symm, (h2 A ((hG A).2 ⟨hA, h⟩)).lt_of_ne fun e => hne (hr e).symm⟩

theorem deepest_above {rank : B → Nat} {S : Set B} {C D : B} (hfin : ({A | A ≤ C} : Set B).Finite) (hD : Deepest rank S D) (hC : C ∈ S) (h : OneChain C D) : C ≤ D := by
  rcases h with h | h
  · exact h
  by_contra hn
  have hlt := Set.ncard_lt_ncard (s := {A | A ≤ D}) (t := {A | A ≤ C}) ⟨fun A hA => le_trans hA h, fun h' => hn (h' (le_refl C))⟩ hfin
  rcases hD.2 C hC (fun e => hn e.le) with h1 | ⟨h1, -⟩ <;> omega

/-- The votes of slot `s + 1` that count for a block, whatever the root is. -/
def Full (committee : Nat → Set V) (s : Nat) (C : B) (n : TodayCalls.State (nodes k c committee x)) : Prop :=
  3 * (committee (s + 1)).ncard ≤ 4 * ({u | ∃ X, (∃ a, ((u, X), a) ∈ n.votes (s + 1)) ∧ X ∈ n.known.chains ∧ C ≤ X} ∩ committee (s + 1)).ncard

/-- **A node confirms a block, or one above it, when three quarters are in**, if nothing is against it. -/
theorem must_ok [Finite V] {finals : V → Nat → Set (Nat × B)} {enough : B → Set V → Prop} (hx : x.Valid enough) (h : r.Follows) (ha : Assumed r committee finals enough) (hk : 1 ≤ k) {v : V} {s : Nat} (h1 : v ∈ r.paper.awake s) (h2 : v ∈ r.paper.up (s + 1) 2)
    {C : B} (hroot : (lim r v (4 * (s + 1) + 2)).root ≤ C) (h3 : ThreeQuarters cnt committee (s + 1) (r.paper.look v (s + 1) 2 (4 * (s + 1) + 2)) C)
    (h4 : ∀ M ∈ (stk r v s).all, OneChain C M.block) (h5 : ∀ w ∈ (writes r).all v (s + 1), OneChain C w.block) : ∃ w ∈ (writes r).all v (s + 1), C ≤ w.block := by
  classical
  rw [awake_eq] at h1
  have h2 := (up_upTo (by omega)).1 h2
  have ppl := ha.peopled (s + 1)
  have tree := hx.rules.tree
  have none : ∀ n : TodayCalls.State (nodes k c committee x), (∀ y, y ∉ n.votes (s + 1)) → ¬ Full committee s C n := by
    intro n hn hf
    unfold Full at hf
    rw [show {u | ∃ X, (∃ a, ((u, X), a) ∈ n.votes (s + 1)) ∧ X ∈ n.known.chains ∧ C ≤ X} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun u ⟨X, ⟨a, h⟩, _⟩ => hn _ h, Set.empty_inter, Set.ncard_empty] at hf
    omega
  have hrootE : (r.state v (4 * s + 6)).known.root ≤ C := by rw [lim_id' (by omega)] at hroot; exact hroot
  obtain ⟨F1, -, F2⟩ := slot_from h hk v s
  suffices K : ∀ i, (∃ w ∈ (writes r).all v (s + 1), C ≤ w.block) ∨ ¬ Full committee s C (r.within v (4 * s + 5) i) by
    -- at the end the votes are there
    refine (K (len r v (4 * s + 5))).resolve_right fun hn => hn ?_
    have sv := succ_view (r := r) v (4 * s + 5)
    change 3 * (committee (s + 1)).ncard ≤ 4 * (backers (r.paper.look v (s + 1) 2 (4 * (s + 1) + 2)) C ∩ committee (s + 1)).ncard at h3
    refine h3.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_) (Set.toFinite _)))
    rintro u ⟨X, ⟨h6, h7, -⟩, h8⟩
    rw [seen_eq v (by omega)] at h6
    obtain ⟨a, h6⟩ := h6
    rw [at_id (by omega)] at h6
    have h7 : X ∈ (r.at v (4 * (s + 1) + 2)).known.chains := h7
    rw [at_id (by omega)] at h7
    exact ⟨X, ⟨a, by rw [← sv.1]; exact h6⟩, by rw [← sv.2.1]; exact h7, h8⟩
  refine (slot_keeps (r := r) (v := v) (s := s) (fun n => (∃ w ∈ (writes r).all v (s + 1), C ≤ w.block) ∨ ¬ Full committee s C n) (Or.inr ?_) (fun t i d ht hi ed e hM => ?_) fun n s' hn => hn).2.2
  · -- at the start there are none
    refine none _ fun y hy => ?_
    have a1 := (late_votes (r := r) v (4 * s + 4)).1 _ y hy
    have a2 := ((fine (r := r) v (4 * s + 4)).1.votes _ y hy).1
    omega
  -- a call that brings them
  rcases hM with hM | hM
  · exact Or.inl hM
  by_cases hf : Full committee s C (got (t + 1) (r.within v t i) d)
  swap
  · exact Or.inr hf
  refine Or.inl ?_
  have sv : SameView (got (t + 1) (r.within v t i) d) (r.within v t (i + 1)) := by
    rw [e]
    rcases take_cases (t + 1) (r.within v t i) d with e' | ⟨-, s', -, e'⟩ <;> rw [e']
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact settle_view _ s'
  have hs : (t + 1) / 4 = s + 1 := by omega
  have checks : ∃ a, (r.step v t)[i]? = some a ∧ a ≠ .restart ∧ ∀ b, a = .block b → ¬ Refuses x (r.within v t i).known (t / 4) b := by
    refine ⟨d, ed, ?_, ?_⟩
    · rintro rfl; exact none _ (fun y (hy : y ∈ (∅ : Set ((V × B) × Nat))) => hy) hf
    · rintro b rfl hr
      refine hM ?_
      have e' : got (t + 1) (r.within v t i) (.block b) = r.within v t i := by unfold got; dsimp only; exact ite_eq_left hr
      rwa [e'] at hf
  have nr : ∀ l : Nat, (r.step v t)[l]? ≠ some Call.restart := fun l => no_restart (h2.2 (t + 1) (by omega) (by omega))
  have hj : (r.within v t (i + 1)).Joined (t + 1) := by
    refine ⟨by omega, ?_⟩
    rw [same_since fun l _ => nr l, show 4 * ((t + 1) / 4 - 1) = 4 * s by omega]
    refine (since_iff h (by omega) ?_).2 ⟨fun t' a b => ?_, fun t' a b => ?_⟩
    · exact h2.1 t (by omega) (by omega)
    · by_cases ht' : t' ≤ 4 * s + 6
      · exact h1.1 t' a ht'
      · omega
    · exact h1.2 t' a (by omega)
  have F := (fine (r := r) v t).2 (i + 1)
  have up : Grows (r.within v t (i + 1)).known (r.state v (4 * s + 6)).known := within_two (s := s + 1) (by omega)
  have hr1 : (r.within v t (i + 1)).known.root ≤ C := up.2.trans hrootE
  set S := (r.within v t (i + 1)).had ((t + 1) / 4) ((t + 1) % 4) (t + 1) with hS
  set l := (r.within v t (i + 1)).limits with hl
  let Y := may cnt committee (lks (r.within v t i)) l ((t + 1) / 4) S
  have hC : C ∈ Y := by
    refine ⟨hr1, ?_, ?_⟩
    · rw [hs]
      refine hf.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_) (Set.toFinite _)))
      rintro u ⟨X, ⟨a, h6⟩, h7, h8⟩
      rw [← sv.1] at h6
      rw [← sv.2.1] at h7
      refine ⟨X, ⟨⟨a, ?_, by rw [hs]; exact h6⟩, ⟨h7, ?_⟩, hr1.trans h8⟩, h8⟩
      · have := (F.votes _ _ h6).1; dsimp only at this; omega
      · exact (F.came _ h7).1.trans (by omega)
    · rintro y ⟨L, h6, h7, e6⟩
      rw [e6]
      have hfrom : From r v s (r.within v t i) := by rcases ht with rfl | rfl; exacts [F1 i, F2 i]
      rcases hfrom _ h6 (by dsimp only; omega) with ⟨M, h8, h9⟩ | ⟨w, h8, h9⟩
      · exact one_down tree (h4 M h8) le_rfl (pull_le.1.trans h9)
      · exact one_down tree (h5 w h8) le_rfl (pull_le.1.trans h9)
  have hYs : Y ⊆ (r.within v t (i + 1)).known.chains := by
    rintro D ⟨-, h6, -⟩
    rw [hs] at h6
    change 3 * (committee (s + 1)).ncard ≤ 4 * (backers S D ∩ committee (s + 1)).ncard at h6
    obtain ⟨u, ⟨X, ⟨-, h7, -⟩, h8⟩, -⟩ := Set.nonempty_of_ncard_ne_zero (s := backers S D ∩ committee (s + 1)) (by omega)
    exact F.sane.below X h7.1 D h8
  obtain ⟨D, hD⟩ : ∃ D, pick cnt committee x.rank (lks (r.within v t i)) l ((t + 1) / 4) S = some D := by
    have hex := deepest_exists hx.ranks (F.sane.finite.subset hYs) ⟨C, hC⟩
    exact ⟨_, dite_eq_left hex⟩
  have hw : confirmed r v t i = some ⟨D, S, l⟩ := by
    unfold confirmed
    dsimp only
    refine (ite_eq_left ⟨checks, by omega, hj⟩).trans ?_
    exact congrArg (Option.map fun C => (⟨C, S, l⟩ : Write V B)) hD
  have hin := in_writes (s := s + 1) (by omega) hi hw
  refine ⟨_, hin, ?_⟩
  unfold pick at hD
  split at hD
  · next hex =>
    obtain rfl := Option.some.inj hD
    exact deepest_above (hx.finite C) hex.choose_spec hC (h5 _ hin)
  · cases hD

end Consensus.Layers.Optimistic.Link
end
