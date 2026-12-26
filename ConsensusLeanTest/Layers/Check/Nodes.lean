module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.Node.Glue
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # A check of the step from nodes to the paper level

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Node

open Chain

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run P}

/-- What a node that is up holds at time `4 * s + d`. -/
structure Holds (r : Run P) (v : V) (s d : Nat) (n : State P) : Prop where
  current : ∀ x X a, ((x, X), a) ∈ n.current ↔ a ≤ d ∧ n.since ≤ 4 * s + a ∧ .vote s x X ∈ r.arrives v (4 * s + a)
  last : ∀ x X a, ((x, X), a) ∈ n.last ↔ ∃ s', s = s' + 1 ∧ a ≤ d + 4 ∧ n.since ≤ 4 * s' + a ∧ .vote s' x X ∈ r.arrives v (4 * s' + a)
  proposals : ∀ Q, Q ∈ n.proposals ↔ ∃ a ≤ d, n.since ≤ 4 * s + a ∧ .proposal s Q ∈ r.arrives v (4 * s + a)
  since : n.since ≤ 4 * s + d
  up : ∀ t, n.since ≤ t → t ≤ 4 * s + d → r.up v t
  woke : n.since = 0 ∨ ¬ r.up v (n.since - 1)

theorem hear_since (n : State P) (s d M) : (n.hear s d M).since = n.since := rfl

/-- One step of the invariant: the state before, at the time `4 * s + d` with the turn already made.
-/
theorem heard_holds {v : V} {s d : Nat} {n : State P} (hd : d < 4)
    (h1 : ∀ x X a, ((x, X), a) ∈ n.current ↔ a < d ∧ n.since ≤ 4 * s + a ∧ .vote s x X ∈ r.arrives v (4 * s + a))
    (h2 : ∀ x X a, ((x, X), a) ∈ n.last ↔ ∃ s', s = s' + 1 ∧ a < d + 4 ∧ n.since ≤ 4 * s' + a ∧ .vote s' x X ∈ r.arrives v (4 * s' + a))
    (h3 : ∀ Q, Q ∈ n.proposals ↔ ∃ a < d, n.since ≤ 4 * s + a ∧ .proposal s Q ∈ r.arrives v (4 * s + a))
    (h4 : n.since ≤ 4 * s + d) (h5 : ∀ t, n.since ≤ t → t ≤ 4 * s + d → r.up v t)
    (h6 : n.since = 0 ∨ ¬ r.up v (n.since - 1)) : Holds r v s d (n.hear s d (r.arrives v (4 * s + d))) := by
  refine ⟨fun x X a => ?_, fun x X a => ?_, fun Q => ?_, h4, h5, h6⟩
  · change ((x, X), a) ∈ n.current ∨ (_ ∧ a = d) ↔ _
    rw [h1, hear_since]
    constructor
    · rintro (⟨h, h', h''⟩ | ⟨h, rfl⟩)
      · exact ⟨h.le, h', h''⟩
      · exact ⟨le_rfl, h4, h⟩
    · rintro ⟨h, h', h''⟩
      rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨h, h', h''⟩
      · exact Or.inr ⟨h'', rfl⟩
  · change ((x, X), a) ∈ n.last ∨ (∃ s', s = s' + 1 ∧ _ ∧ a = d + 4) ↔ _
    rw [h2, hear_since]
    constructor
    · rintro (⟨s', e, h, h', h''⟩ | ⟨s', e, h, rfl⟩)
      · exact ⟨s', e, h.le, h', h''⟩
      · subst e
        have e : 4 * s' + (d + 4) = 4 * (s' + 1) + d := by omega
        exact ⟨s', rfl, le_rfl, by omega, e ▸ h⟩
    · rintro ⟨s', e, h, h', h''⟩
      rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨s', e, h, h', h''⟩
      · subst e
        have e : 4 * s' + (d + 4) = 4 * (s' + 1) + d := by omega
        exact Or.inr ⟨s', rfl, e ▸ h'', rfl⟩
  · change Q ∈ n.proposals ∨ _ ↔ _
    rw [h3, hear_since]
    constructor
    · rintro (⟨a, h, h', h''⟩ | h)
      · exact ⟨a, h.le, h', h''⟩
      · exact ⟨d, le_rfl, h4, h⟩
    · rintro ⟨a, h, h', h''⟩
      rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨a, h, h', h''⟩
      · exact Or.inr h''

theorem Holds.of_eq {v : V} {s d : Nat} {n n' : State P} (h : Holds r v s d n) (h1 : n'.current = n.current)
    (h2 : n'.last = n.last) (h3 : n'.proposals = n.proposals) (h4 : n'.since = n.since) : Holds r v s d n' :=
  ⟨by rw [h1, h4]; exact h.1, by rw [h2, h4]; exact h.2, by rw [h3, h4]; exact h.3, by rw [h4]; exact h.4,
    by rw [h4]; exact h.5, by rw [h4]; exact h.6⟩

/-- The parts of `act` that do not touch what was heard. -/
theorem act_eq (n : State P) (v : V) (t : Nat) (M) :
    let n' := (if t % 4 = 0 then n.turn else n).hear (t / 4) (t % 4) M
    (n.act v t M).current = n'.current ∧ (n.act v t M).last = n'.last ∧ (n.act v t M).proposals = n'.proposals ∧
      (n.act v t M).since = n'.since ∧ (n.act v t M).since = n.since := by
  unfold State.act
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split <;> split <;> try rfl
  all_goals split <;> rfl

/-- One delay into a slot the node settles which votes it uses. -/
theorem act_used (n : State P) (v : V) (t : Nat) (M) (h : t % 4 = 1) :
    (n.act v t M).used = (n.act v t M).view v (t / 4 - 1) := by
  unfold State.act
  dsimp only
  rw [ite_eq_left h, ite_eq_right (by omega)]
  rfl

theorem holds (h : r.Follows) (v : V) : ∀ t, r.up v t → Holds r v (t / 4) (t % 4) (r.state v t) := by
  intro t
  induction t with
  | zero =>
    intro hu
    rw [h.first v]
    obtain ⟨e1, e2, e3, e4, -⟩ := act_eq ((⟨∅, ∅, ∅, 0, none, full ∅ 0, P.keeper.init⟩ : State P).wake 0) v 0 (r.arrives v 0)
    refine Holds.of_eq ?_ e1 e2 e3 e4
    refine heard_holds (s := 0) (d := 0) (by omega) (fun x X a => ?_) (fun x X a => ?_) (fun Q => ?_) le_rfl
      (fun t _ ht => by obtain rfl : t = 0 := by omega
                        exact hu) (Or.inl rfl)
    · simp [State.turn, State.wake]
    · simp [State.turn, State.wake]
    · simp [State.turn, State.wake]
  | succ t ih =>
    intro hu
    by_cases hup : r.up v t
    · have H := ih hup
      rw [h.next v t hup hu]
      obtain ⟨e1, e2, e3, e4, -⟩ := act_eq (r.state v t) v (t + 1) (r.arrives v (t + 1))
      refine Holds.of_eq ?_ e1 e2 e3 e4
      have hup' : ∀ t', (r.state v t).since ≤ t' → t' ≤ t + 1 → r.up v t' := fun t' h1 h2 => by
        rcases h2.lt_or_eq with h2 | rfl
        · exact H.up t' h1 (by omega)
        · exact hu
      have hs := H.since
      have e : r.arrives v (t + 1) = r.arrives v (4 * ((t + 1) / 4) + (t + 1) % 4) := by congr 1; omega
      rw [e]
      by_cases hd : (t + 1) % 4 = 0
      · simp only [hd, ite_true]
        have hq : (t + 1) / 4 = t / 4 + 1 := by omega
        rw [hq]
        refine heard_holds (by omega) (fun x X a => ?_) (fun x X a => ?_) (fun Q => ?_) ?_ ?_ H.woke
        · simp [State.turn]
        · change ((x, X), a) ∈ (r.state v t).current ↔ _
          rw [H.current]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨t / 4, rfl, by omega, h2⟩
          · rintro ⟨s', h1, h2, h3⟩
            obtain rfl : t / 4 = s' := by omega
            exact ⟨by omega, h3⟩
        · simp [State.turn]
        · change (r.state v t).since ≤ _; omega
        · exact fun t' h1 h2 => hup' t' h1 (by omega)
      · simp only [hd, ite_false]
        have hq : (t + 1) / 4 = t / 4 := by omega
        have hm : (t + 1) % 4 = t % 4 + 1 := by omega
        rw [hq, hm]
        refine heard_holds (by omega) (fun x X a => ?_) (fun x X a => ?_) (fun Q => ?_) (by omega)
          (fun t' h1 h2 => hup' t' h1 (by omega)) H.woke
        · rw [H.current]; simp only [Nat.lt_succ_iff]
        · rw [H.last]
          simp only [show ∀ a, a < t % 4 + 1 + 4 ↔ a ≤ t % 4 + 4 from fun a => by omega]
        · rw [H.proposals]; simp only [Nat.lt_succ_iff]
    · rw [h.wakes v t hup hu]
      obtain ⟨e1, e2, e3, e4, -⟩ := act_eq ((r.state v t).wake (t + 1)) v (t + 1) (r.arrives v (t + 1))
      refine Holds.of_eq ?_ e1 e2 e3 e4
      have e : r.arrives v (t + 1) = r.arrives v (4 * ((t + 1) / 4) + (t + 1) % 4) := by congr 1; omega
      rw [e]
      have hw : ∀ n : State P, n = (if (t + 1) % 4 = 0 then ((r.state v t).wake (t + 1)).turn else (r.state v t).wake (t + 1)) →
          n.current = ∅ ∧ n.last = ∅ ∧ n.proposals = ∅ ∧ n.since = t + 1 := by
        rintro n rfl; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨w1, w2, w3, w4⟩ := hw _ rfl
      refine heard_holds (by omega) (fun x X a => ?_) (fun x X a => ?_) (fun Q => ?_) ?_ ?_ ?_
      · rw [w1, w4]; simp only [Set.mem_empty_iff_false, false_iff]; rintro ⟨h1, h2, _⟩; omega
      · rw [w2, w4]; simp only [Set.mem_empty_iff_false, false_iff]; rintro ⟨s', h0, h1, h2, _⟩; omega
      · rw [w3, w4]; simp only [Set.mem_empty_iff_false, false_iff]; rintro ⟨a, h1, h2, _⟩; omega
      · rw [w4]; omega
      · rw [w4]; intro t' h1 h2; obtain rfl : t' = t + 1 := by omega
        exact hu
      · rw [w4]; exact Or.inr (by simpa using hup)


theorem since_le {v : V} {s d t : Nat} {n : State P} (H : Holds r v s d n) (_ : t ≤ 4 * s + d)
    (hu : ∀ t', t ≤ t' → t' ≤ 4 * s + d → r.up v t') : n.since ≤ t := by
  by_contra hlt
  rcases H.woke with h | h
  · omega
  · exact h (hu _ (by omega) (by have := H.since; omega))

/-- What was seen of the slot, read off the messages. -/
theorem seen_iff {v : V} {s d : Nat} {x : V × B} (hu : ∀ t, 4 * s ≤ t → t ≤ 4 * s + d → r.up v t) :
    x ∈ r.paper.seen v s d ↔ ∃ a ≤ d, .vote s x.1 x.2 ∈ r.arrives v (4 * s + a) := by
  constructor
  · rintro ⟨t, h1, h2, -, h⟩
    exact ⟨t - 4 * s, by omega, by rwa [show 4 * s + (t - 4 * s) = t by omega]⟩
  · rintro ⟨a, h1, h⟩
    exact ⟨4 * s + a, by omega, by omega, hu _ (by omega) (by omega), h⟩

/-- The votes of the last slot that a node holds are those it has seen. -/
theorem last_eq {v : V} {s d d' : Nat} {n : State P} (H : Holds r v (s + 1) d n) (hd : d' ≤ d + 4)
    (hu : ∀ t, 4 * s ≤ t → t ≤ 4 * (s + 1) + d → r.up v t) : by' n.last d' = r.paper.seen v s d' := by
  have h0 := since_le H (t := 4 * s) (by omega) hu
  ext ⟨x, X⟩
  rw [seen_iff fun t h1 h2 => hu t h1 (by omega)]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨s', e, -, -, h⟩ := (H.last x X a).1 h
    obtain rfl : s = s' := by omega
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (H.last x X a).2 ⟨s, rfl, by omega, by omega, h⟩⟩

/-- A node counts slot `s` exactly if it was awake in it. -/
theorem act_count (n : State P) (v : V) (s : Nat) (M) (h : n.since ≤ 4 * s) :
    n.act v (4 * s + 6) M = (n.hear (s + 1) 2 M).count s := by
  unfold State.act
  have h1 : (4 * s + 6) % 4 = 2 := by omega
  have h2 : (4 * s + 6) / 4 = s + 1 := by omega
  rw [h1, h2]
  dsimp only
  rw [show (if 2 = 0 then n.turn else n) = n from ite_eq_right (by omega)]
  simp only [show ¬ (2 = 1) by omega, ite_false]
  exact ite_eq_left ⟨trivial, by omega, h⟩

theorem act_idle (n : State P) (v : V) (t : Nat) (M) (h : t % 4 = 2 → 1 ≤ t / 4 → ¬ n.since ≤ 4 * (t / 4 - 1)) :
    (n.act v t M).locks = n.locks := by
  unfold State.act
  dsimp only
  rw [ite_eq_right]
  · split <;> split <;> rfl
  · rintro ⟨h1, h2, h3⟩
    refine h h1 h2 ?_
    split at h3 <;> split at h3 <;> exact h3

/-- The state before the count of slot `s`, with the messages of its time. -/
theorem before_count (h : r.Follows) {v : V} {s : Nat} (hv : v ∈ r.awake s) :
    (r.state v (4 * s + 5)).since ≤ 4 * s ∧ r.state v (4 * s + 6) =
      ((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).count s := by
  have H := holds h v (4 * s + 5) (hv _ (by omega) (by omega))
  have h0 := since_le H (t := 4 * s) (by omega) (fun t h1 h2 => hv t h1 (by omega))
  exact ⟨h0, (h.next v (4 * s + 5) (hv _ (by omega) (by omega)) (hv _ (by omega) (by omega))).trans (act_count _ _ _ _ h0)⟩

theorem proposal_ok (h : r.Follows) (v : V) : ∀ t, ∀ Q ∈ (r.state v t).proposals, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all := by
  have key : ∀ (n : State P) t, (∀ Q ∈ n.proposals, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all) →
      ∀ Q ∈ (n.act v t (r.arrives v t)).proposals, Q.parent < Q.block ∧ Q.votes.resolved = Q.votes.all := by
    intro n t hn Q hQ
    rw [(act_eq n v t (r.arrives v t)).2.2.1] at hQ
    rcases hQ with hQ | hQ
    · split at hQ
      · exact absurd hQ (Set.notMem_empty Q)
      · exact hn Q hQ
    · exact h.onParent v _ _ Q hQ
  intro t
  induction t with
  | zero => rw [h.first v]; exact key _ 0 fun Q hQ => absurd hQ (Set.notMem_empty Q)
  | succ t ih =>
    by_cases hu : r.up v (t + 1)
    · by_cases hup : r.up v t
      · rw [h.next v t hup hu]; exact key _ _ ih
      · rw [h.wakes v t hup hu]; exact key _ _ fun Q hQ => absurd hQ (Set.notMem_empty Q)
    · rw [h.sleeps v t hu]; exact ih

theorem look_paper {v : V} {s d t : Nat} : r.paper.look v s d t = full (r.paper.seen v s d) t := look_full (fun _ _ => rfl) fun _ _ => rfl
/-- The view of the chain, read off the proposals. -/
theorem view_paper (h : r.Follows) (hb : Balloting P.ballot) {v : V} {s : Nat} : r.paper.view P.ballot v s =
    full (r.paper.seen v s 3 ∪ {x | (∃ Q ∈ P.ballot.takes (s + 1) v (r.state v (4 * s + 5)).proposals, x ∈ Q.votes.all) ∧
      (x ∈ r.paper.seen v s 5 ∨ x.1 ∈ votedTwice (r.paper.seen v s 5))}) (4 * s + 5) := by
  rw [view_full (fun _ _ => rfl) (fun _ _ => rfl) hb.among fun Q hQ => (proposal_ok h v _ Q hQ).2]
  refine congrArg (fun S => full (r.paper.seen v s 3 ∪ S) _) (Set.ext fun x => ?_)
  exact ⟨fun ⟨⟨Q, y⟩, ⟨h1, h2, h3⟩, e⟩ => by obtain rfl : y = x := e; exact ⟨⟨Q, h1, h2⟩, h3⟩, fun ⟨⟨Q, h1, h2⟩, h3⟩ => ⟨(Q, x), ⟨h1, h2, h3⟩, rfl⟩⟩

/-- The votes that a node uses in the next slot are those of the chain. -/
theorem used_eq (h : r.Follows) (hb : Balloting P.ballot) {v : V} {s : Nat} (hv : v ∈ r.awake s) :
    (r.state v (4 * s + 5)).used = r.paper.view P.ballot v s := by
  have H := holds h v (4 * s + 5) (hv _ (by omega) (by omega))
  rw [show (4 * s + 5) / 4 = s + 1 by omega, show (4 * s + 5) % 4 = 1 by omega] at H
  have e : ∀ d ≤ 5, by' (r.state v (4 * s + 5)).last d = r.paper.seen v s d := fun d hd =>
    last_eq H (by omega) (fun t h1 h2 => hv t h1 (by omega))
  have h1 : (r.state v (4 * s + 5)).used = (r.state v (4 * s + 5)).view v s := by
    rw [show 4 * s + 5 = (4 * s + 4) + 1 by omega, h.next v (4 * s + 4) (hv _ (by omega) (by omega)) (hv _ (by omega) (by omega)),
      act_used _ _ _ _ (by omega), show (4 * s + 4 + 1) / 4 - 1 = s by omega]
  rw [h1, State.view, e 3 (by omega), e 5 le_rfl, view_paper h hb]

open Classical in
/-- The note that a node writes is the note of the chain. -/
theorem note_eq (h : r.Follows) {v : V} {s : Nat} (hv : v ∈ r.awake s) :
    ((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).note s = r.paper.notes v s := by
  obtain ⟨h0, h1⟩ := before_count h hv
  have H := holds h v (4 * s + 6) (hv _ (by omega) (by omega))
  have e : 4 * s + 6 = 4 * (s + 1) + 2 := by omega
  have H' : Holds r v (s + 1) 2 (r.state v (4 * s + 6)) := by
    have := H; rwa [show (4 * s + 6) / 4 = s + 1 by omega, show (4 * s + 6) % 4 = 2 by omega] at this
  have hl : ∀ d ≤ 6, by' ((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).last d = r.paper.seen v s d := by
    intro d hd
    have := last_eq H' (d' := d) (by omega) (fun t h1 h2 => hv t h1 (by omega))
    rw [h1] at this
    exact this
  have hr : (r.paper.notes v s).result = (((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).note s).result := by
    change (if v ∈ r.awake s then (r.state v (4 * s + 6)).result else none) = _
    rw [ite_eq_left hv, h1]
    rfl
  have : ∀ n m : Note V B, n.early = m.early → n.all = m.all → n.result = m.result → n = m := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl; rfl
  exact this _ _ ((hl 2 (by omega)).trans (congrArg Look.resolved (look_paper (r := r) (d := 2))).symm) (hl 6 le_rfl) hr.symm

/-- After the count too, a node knows which votes it used. -/
theorem used_after (h : r.Follows) (hb : Balloting P.ballot) {v : V} {s : Nat} (hv : v ∈ r.awake s) :
    (r.state v (4 * s + 6)).used = r.paper.used P.ballot v s := by
  rw [(before_count h hv).2]
  exact (used_eq h hb hv).trans (used_view (P := simple P.size { writes := fun _ _ _ => ∅ } P.ballot) hv).symm

/-- A step without a count leaves the locks, except for a restart. -/
theorem locks_quiet (h : r.Follows) (v : V) (t : Nat)
    (hc : (t + 1) % 4 = 2 → 1 ≤ (t + 1) / 4 → v ∉ r.awake ((t + 1) / 4 - 1)) :
    (r.up v (t + 1) ∧ ¬ r.up v t → (r.state v (t + 1)).locks = P.keeper.restart (r.state v t).locks) ∧
      (¬ (r.up v (t + 1) ∧ ¬ r.up v t) → (r.state v (t + 1)).locks = (r.state v t).locks) := by
  by_cases hu : r.up v (t + 1)
  · by_cases hup : r.up v t
    · refine ⟨fun h' => absurd hup h'.2, fun _ => ?_⟩
      rw [h.next v _ hup hu, act_idle]
      intro h1 h2 hle
      have H := holds h v _ hup
      refine hc h1 h2 fun t' h3 h4 => ?_
      rcases (show t' ≤ t + 1 by omega).lt_or_eq with h5 | rfl
      · exact H.up t' (by omega) (by omega)
      · exact hu
    · refine ⟨fun _ => ?_, fun h' => absurd ⟨hu, hup⟩ h'⟩
      rw [h.wakes v _ hup hu, act_idle]
      · rfl
      · intro h1 h2 hle
        change t + 1 ≤ _ at hle
        omega
  · exact ⟨fun h' => absurd h'.1 hu, fun _ => by rw [h.sleeps v _ hu]⟩

/-- A node that is awake in a slot has the same locks until it counts the slot. -/
theorem locks_awake (h : r.Follows) {v : V} {s : Nat} (hv : v ∈ r.awake s) : ∀ d ≤ 3,
    (r.state v (4 * s + 2 + d)).locks = (r.state v (4 * s + 2)).locks
  | 0, _ => rfl
  | d + 1, hd => by
    rw [← locks_awake h hv d (by omega)]
    exact (locks_quiet h v (4 * s + 2 + d) (by omega)).2 fun h' => h'.2 (hv _ (by omega) (by omega))

/-- Between two counts a node that is not awake keeps its locks, or restarts. -/
theorem locks_asleep (h : r.Follows) {v : V} {s : Nat} (hv : v ∉ r.awake s) : ∀ d ≤ 4,
    ((∃ t, 4 * s + 2 ≤ t ∧ t < 4 * s + 2 + d ∧ ¬ r.up v t ∧ r.up v (t + 1)) →
      (r.state v (4 * s + 2 + d)).locks = P.keeper.restart (r.state v (4 * s + 2)).locks) ∧
    ((¬ ∃ t, 4 * s + 2 ≤ t ∧ t < 4 * s + 2 + d ∧ ¬ r.up v t ∧ r.up v (t + 1)) →
      (r.state v (4 * s + 2 + d)).locks = (r.state v (4 * s + 2)).locks)
  | 0, _ => ⟨fun ⟨t, h1, h2, _⟩ => by omega, fun _ => rfl⟩
  | d + 1, hd => by
    obtain ⟨i1, i2⟩ := locks_asleep h hv d (by omega)
    obtain ⟨q1, q2⟩ := locks_quiet h v (4 * s + 2 + d) (by
      intro h1 h2
      rwa [show (4 * s + 2 + d + 1) / 4 - 1 = s by omega])
    by_cases hw : r.up v (4 * s + 2 + d + 1) ∧ ¬ r.up v (4 * s + 2 + d)
    · refine ⟨fun _ => ?_, fun hn => absurd ⟨_, by omega, by omega, hw.2, hw.1⟩ hn⟩
      refine (q1 hw).trans ?_
      by_cases hb : ∃ t, 4 * s + 2 ≤ t ∧ t < 4 * s + 2 + d ∧ ¬ r.up v t ∧ r.up v (t + 1)
      · rw [i1 hb, P.keeper.restart_twice]
      · rw [i2 hb]
    · refine ⟨fun ⟨t, h1, h2, h3, h4⟩ => (q2 hw).trans (i1 ⟨t, h1, ?_, h3, h4⟩), fun hn => (q2 hw).trans
        (i2 fun ⟨t, h1, h2, h3⟩ => hn ⟨t, h1, by omega, h3⟩)⟩
      rcases (show t ≤ 4 * s + 2 + d by omega).lt_or_eq with h5 | rfl
      · exact h5
      · exact absurd ⟨h4, h3⟩ hw

/-- Nothing is locked before the first count. -/
theorem locks_first (h : r.Follows) (v : V) : ∀ t ≤ 2, (r.state v t).locks = P.keeper.init
  | 0, _ => by rw [h.first v, act_idle _ _ _ _ (by omega)]; exact P.keeper.restart_init
  | t + 1, ht => by
    obtain ⟨q1, q2⟩ := locks_quiet h v t (by omega)
    by_cases hw : r.up v (t + 1) ∧ ¬ r.up v t
    · rw [q1 hw, locks_first h v t (by omega), P.keeper.restart_init]
    · rw [q2 hw, locks_first h v t (by omega)]

theorem outcomesAgree : OutcomesAgree := by
  intro V B _ _ P r hb h
  have time : ∀ s, r.OnTime s → r.paper.OnTime r.slots.parts.toCount s := fun s hs => ⟨fun x hx v hv =>
    let ⟨t, h1, h2, h3⟩ := hs.votes x hx v hv
    ⟨t, h1, h2, hv t h1 (by omega), h3⟩, fun _ _ _ _ _ => trivial, hs.majority⟩
  refine ⟨fun s hs => ⟨time s hs.toOnTime, fun d h1 h2 v hv w hw _ => ⟨?_, fun _ _ _ => trivial⟩, fun _ _ _ _ _ _ _ => trivial, fun x hx v hv _ _ => ?_⟩, time,
    rfl, rfl, rfl, fun v s C => ?_, fun s p Q hs hl => ⟨hl.1, fun v hv Q' hQ' => ?_⟩, fun v s hh hv => ?_⟩
  · have e : ∀ {u}, u ∈ r.awake s → ∀ d ≤ 6, r.paper.seen u s d = r.got u s (4 * s + d) := fun hu d hd =>
      Set.ext fun y => ⟨fun ⟨t, h3, h4, _, h5⟩ => ⟨t, h3, h4, h5⟩, fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, h4, hu t h3 (by omega), h5⟩⟩
    change Backed (r.paper.seen v s d) (r.paper.seen w s (d + 1))
    rw [e hv d (by omega), e hw (d + 1) (by omega)]
    exact hs.relay v hv w hw _ (by omega) (by omega)
  · obtain ⟨t, h1, h2, h3⟩ := hs.proposals x hx v hv
    have H := holds h v (4 * (s + 1) + 1) (hv _ (by omega) (by omega))
    have h0 := since_le H (t := 4 * s) (by omega) (fun t h1 h2 => hv t h1 (by omega))
    refine (H.proposals _).2 ⟨t - 4 * (s + 1), by omega, by omega, ?_⟩
    rw [show (4 * (s + 1) + 1) / 4 = s + 1 by omega, show 4 * (s + 1) + (t - 4 * (s + 1)) = t by omega]
    exact h3
  · constructor
    · rintro ⟨hv, ⟨R, hR, hC⟩, hX⟩
      exact ⟨⟨R, Or.inl ((ite_eq_left hv).trans hR), hC⟩, fun X h' => hX X (used_after h hb hv ▸ h')⟩
    · rintro ⟨⟨R, hR | ⟨-, -, hR⟩, hC⟩, hX⟩
      swap; · cases hR
      have hv : v ∈ r.awake s := by
        by_contra hv
        exact Option.some_ne_none R (hR.symm.trans (ite_eq_right hv))
      exact ⟨hv, ⟨R, (ite_eq_left hv).symm.trans hR, hC⟩, fun X h' => hX X (show _ ∈ P.keeper.binds _ s (r.paper.used P.ballot v s) from used_after h hb hv ▸ h')⟩
  · have H := holds h v (4 * (s + 1) + 1) (hv _ (by omega) (by omega))
    obtain ⟨a, h1, -, h3⟩ := (H.proposals _).1 hQ'
    rw [show (4 * (s + 1) + 1) / 4 = s + 1 by omega] at h3
    exact hl.2 v hv _ Q' (by omega) h3
  · have := locks_awake h hv 3 le_rfl
    rw [show 4 * s + 2 + 3 = 4 * (s + 1) + 1 by omega] at this
    rw [this]
    exact fun S hS => hh S hS

/-- The highest block with a majority exists as soon as one has a majority. -/
theorem greatest [Finite V] {size : Nat → Set V → Nat} (hc : Counts size) (ht : Tree B)
    (fin : ∀ X : B, ({Y | Y ≤ X} : Set B).Finite) {s : Nat} {E S : Votes V B} (hES : E ⊆ S) {C : B}
    (hC : Majority size s E S C) : ∃ R, IsGreatest {C | Majority size s E S C} R := by
  classical
  have fmaj : {C | Majority size s E S C}.Finite := by
    refine (Set.finite_iUnion (f := fun v : V => {C | v ∈ support E S C}) fun v => ?_).subset fun C hC => ?_
    · by_cases hv : ∃ X, (v, X) ∈ E
      · obtain ⟨X, hX⟩ := hv
        exact (fin X).subset fun C ⟨⟨Y, hY, hCY⟩, hone⟩ => hone Y X (hES hY) (hES hX) ▸ hCY
      · exact Set.finite_empty.subset fun C ⟨⟨X, hX, _⟩, _⟩ => hv ⟨X, hX⟩
    · obtain ⟨v, hv⟩ : (support E S C).Nonempty := by
        by_contra hn
        have hC : Majority size s E S C := hC
        rw [Majority, Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at hC; omega
      exact Set.mem_iUnion.2 ⟨v, hv⟩
  obtain ⟨R, hR⟩ := fmaj.exists_maximal ⟨C, hC⟩
  refine ⟨R, hR.1, fun D hD => ?_⟩
  have hD : Majority size s E S D := hD
  have hR1 : Majority size s E S R := hR.1
  have sub : ∀ C, support E S C ⊆ heard S := fun C _ ⟨⟨X, hX, _⟩, _⟩ => ⟨X, hES hX⟩
  obtain ⟨v, ⟨⟨X, hX, hCX⟩, hv⟩, ⟨Y, hY, hDY⟩, -⟩ : (support E S D ∩ support E S R).Nonempty := by
    by_contra hn
    have h1 := hc.union s (support E S D) (support E S R)
    have h2 := hc.mono s _ _ (Set.union_subset (sub D) (sub R))
    rw [Set.not_nonempty_iff_eq_empty.1 hn, hc.empty] at h1
    unfold Majority at hD hR1; omega
  exact (ht _ _ X hCX (hv X Y (hES hX) (hES hY) ▸ hDY)).elim id fun h => hR.2 hD h

theorem nodesFollow : NodesFollow := by
  intro V B _ _ _ P r hc hb fin h
  have awake4 : ∀ {v s}, v ∈ r.awake s → ∀ {d}, d ≤ 1 → Holds r v (s + 1) d (r.state v (4 * (s + 1) + d)) := by
    intro v s hv d hd
    have := holds h v (4 * (s + 1) + d) (hv _ (by omega) (by omega))
    rwa [show (4 * (s + 1) + d) / 4 = s + 1 by omega, show (4 * (s + 1) + d) % 4 = d by omega] at this
  have lk : ∀ {v s d}, v ∈ r.awake s → d ≤ 1 → (r.state v (4 * (s + 1) + d)).locks = (r.state v (4 * s + 2)).locks :=
    fun {v s d} hv hd => by
      rw [show 4 * (s + 1) + d = 4 * s + 2 + (2 + d) by omega]
      exact locks_awake h hv _ (by omega)
  refine ⟨?_, fun _ => rfl, fun s v ⟨t, h1, h2, h3, h4⟩ hv => h3 (hv t (by omega) (by omega)), fun v => locks_first h v 2 le_rfl,
    fun s v hv => ?_, fun s v hv => ?_, fun s v hv hn => ?_⟩
  rotate_left
  · change (r.state v (4 * s + 6)).locks = _
    have hn := note_eq h hv
    have hl := locks_awake h hv 3 le_rfl
    rw [(before_count h hv).2]
    change P.keeper.step (r.state v (4 * s + 2 + 3)).locks s (r.state v (4 * s + 5)).used _ = _
    rw [hl, hn, (used_eq h hb hv).trans (used_view (P := simple P.size { writes := fun _ _ _ => ∅ } P.ballot) hv).symm]
    rfl
  · obtain ⟨t, h1, h2, h3⟩ := id hv
    exact (locks_asleep h (fun hv' => h3.1 (hv' t (by omega) (by omega))) 4 le_rfl).1 ⟨t, h1, by omega, h3⟩
  · exact (locks_asleep h hv 4 le_rfl).2 fun ⟨t, h1, h2, h3⟩ => hn ⟨t, h1, by omega, h3⟩
  refine ⟨h.tree, h.start, ?_, fun _ _ _ _ => subset_rfl, ?_, fun _ _ _ _ => subset_rfl, fun _ _ => rfl, fun _ _ _ _ => le_rfl, fun s v hv => (h.votes s v hv).1, ?_, fun s v hv => ite_eq_right hv, ?_, ?_, ?_⟩
  · rintro v s d x X ⟨t, _, _, _, ht⟩
    exact h.genuine v t s x X ht
  · rintro s d' _ v _ d hd x ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, by omega, h3⟩
  · intro s v hv C
    have hn := note_eq h hv
    have hsub : r.paper.seen v s 2 ⊆ r.paper.seen v s 6 := fun x ⟨t, h1, h2, h3⟩ => ⟨t, h1, by omega, h3⟩
    have hr : r.paper.result v s = (r.paper.notes v s).result := rfl
    change Majority P.size s (r.paper.look v s 2 (4 * s + 6)).resolved (r.paper.seen v s 6) C ↔
      ∃ R, r.paper.result v s = some R ∧ C ≤ R
    rw [look_paper, hr, ← hn]
    change Majority P.size s (r.paper.seen v s 2) (r.paper.seen v s 6) C ↔ _
    have e2 : by' ((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).last 2 = r.paper.seen v s 2 := (congrArg Note.early hn).trans (congrArg Look.resolved look_paper)
    have e6 : by' ((r.state v (4 * s + 5)).hear (s + 1) 2 (r.arrives v (4 * s + 6))).last 6 = r.paper.seen v s 6 := congrArg Note.all hn
    unfold State.note
    dsimp only
    rw [e2, e6]
    constructor
    · intro hC
      have hex := greatest hc h.tree fin hsub hC
      refine ⟨hex.choose, dite_eq_left hex, hex.choose_spec.2 hC⟩
    · rintro ⟨R, hR, hCR⟩
      split at hR
      · rename_i hex
        obtain rfl := Option.some.inj hR
        have h1 : Majority P.size s (r.paper.seen v s 2) (r.paper.seen v s 6) hex.choose := hex.choose_spec.1
        have h2 := hc.mono s _ _ (show support (r.paper.seen v s 2) (r.paper.seen v s 6) hex.choose ⊆ support (r.paper.seen v s 2) (r.paper.seen v s 6) C from
          fun x ⟨⟨X, hX, hx⟩, ho⟩ => ⟨⟨X, hX, hCR.trans hx⟩, ho⟩)
        unfold Majority at h1 ⊢
        exact h1.trans_le (Nat.mul_le_mul_left 2 h2)
      · exact absurd hR.symm (Option.some_ne_none R)
  · intro s v Q hQ
    exact ⟨(proposal_ok h v _ Q hQ).1, trivial⟩
  · intro s v hv
    obtain ⟨hva, H, hH, hp⟩ := h.votes s v hv
    refine ⟨H, ?_, by rw [Chain.Run.open_all _ _ rfl]; exact hp, fun he => he.elim⟩
    have e : ∀ d ≤ 5, by' (r.state v (4 * (s + 1) + 1)).last d = r.paper.seen v s d := fun d hd =>
      last_eq (awake4 hva le_rfl) (by omega) (fun t h1 h2 => hva t h1 (by omega))
    rw [State.view, e 3 (by omega), e 5 le_rfl, lk hva le_rfl] at hH
    change r.paper.Head r.slots.parts v s (r.paper.view P.ballot v s) H
    rw [view_paper h hb]
    exact hH
  · intro s p Q hl
    obtain ⟨hpa, hv, hlt, H, hH, hbd⟩ := h.proposes s p Q hl
    have e : by' (r.state p (4 * (s + 1))).last 4 = r.paper.seen p s 4 := last_eq (d := 0) (awake4 hpa (by omega)) (by omega) (fun t h1 h2 => hpa t h1 (by omega))
    refine ⟨hpa, hlt, hv.trans (e ▸ look_paper.symm), H, ?_, hbd⟩
    have := lk (v := p) (s := s) (d := 0) hpa (by omega)
    rw [show 4 * (s + 1) + 0 = 4 * (s + 1) by omega] at this
    rw [this] at hH
    exact hH

end Consensus.Layers.Node
end
