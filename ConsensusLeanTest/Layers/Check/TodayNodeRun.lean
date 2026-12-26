module
public import ConsensusLeanTest.Layers.Check.TodayNode

@[expose] public section

/-! # A check of the step from nodes: what a node reads, and its locks

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayNode

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B} {r : Run P}

/-! ### When a node is read -/

theorem at_cases (v : V) (t : Nat) : (r.at v t = t ∧ (t % 4 = 1 → ¬ (r.state v (t - 1)).voted)) ∨ (t % 4 = 1 ∧ (r.state v (t - 1)).voted ∧ r.at v t = t - 1) := by
  classical
  unfold Run.at
  by_cases h : t % 4 = 1 ∧ (r.state v (t - 1)).voted
  · exact Or.inr ⟨h.1, h.2, ite_eq_left h⟩
  · exact Or.inl ⟨ite_eq_right h, fun h1 h2 => h ⟨h1, h2⟩⟩
theorem at_id {v : V} {t : Nat} (h : t % 4 ≠ 1) : r.at v t = t := (at_cases v t).elim And.left fun h' => absurd h'.1 h
theorem at_le (v : V) (t : Nat) : r.at v t ≤ t ∧ t ≤ r.at v t + 1 := by
  rcases at_cases (r := r) v t with ⟨h, -⟩ | ⟨_, -, h⟩ <;> omega
theorem at_mono (v : V) {t t' : Nat} (h : t ≤ t') : r.at v t ≤ r.at v t' := by
  rcases h.lt_or_eq with h | rfl
  · have := at_le (r := r) v t; have := at_le (r := r) v t'; omega
  · exact le_rfl
theorem voteTime_eq (v : V) (s : Nat) : r.voteTime v s = r.at v (4 * s + 5) := by
  classical
  unfold Run.voteTime
  rcases at_cases (r := r) v (4 * s + 5) with ⟨h, h'⟩ | ⟨_, h', h⟩
  · rw [h]; exact ite_eq_right (h' (by omega))
  · rw [h]; exact ite_eq_left h'
/-- A voter is read at the start of the slot, or a delay later. -/
theorem vote_at (v : V) (s : Nat) : ∃ e ≤ 1, r.at v (4 * s + 5) = 4 * (s + 1) + e := by
  rcases at_cases (r := r) v (4 * s + 5) with ⟨h, -⟩ | ⟨_, -, h⟩
  · exact ⟨1, le_rfl, by omega⟩
  · exact ⟨0, by omega, by omega⟩

/-! ### What a node reads is what the chain reads -/

theorem has_iff (h : r.Follows) {v : V} {T t : Nat} (ht : t ≤ T) {b : B} : (b ∈ (r.state v T).known.chains ∧ (r.state v T).came b ≤ t) ↔ b ∈ (r.state v t).known.chains :=
  ⟨fun ⟨h1, h2⟩ => (came_iff h v T b h1 t ht).1 h2, fun h1 => have h2 := (grows h v ht).1 h1; ⟨h2, (came_iff h v T b h2 t ht).2 h1⟩⟩

theorem heard_all (h : r.Follows) {v : V} {s e d : Nat} (he : e ≤ 2) (hu : v ∈ r.upTo s (4 * (s + 1) + e)) (hd : min (4 * s + d) (4 * (s + 1) + e) = r.at v (4 * s + d)) :
    by' (r.state v (4 * (s + 1) + e)).last d = r.paper.seen v s d := by
  rw [last_eq h he hu, hd]; rfl

theorem had_look (h : r.Follows) {v : V} {s e d t : Nat} (he : e ≤ 2) (hu : v ∈ r.upTo s (4 * (s + 1) + e)) (h2 : 2 ≤ d) (h4 : d ≤ 4) (ht : r.at v t = 4 * (s + 1) + e) :
    (r.state v (4 * (s + 1) + e)).had s d t = r.paper.look v s d t := by
  have e1 : r.at v (4 * s + d) = 4 * s + d := at_id (by omega)
  have hl := heard_all h (d := d) he hu (by omega)
  refine congrArg₂ (fun S S' => (⟨S, S', t⟩ : Look V B)) hl ?_
  rw [hl]
  refine Set.ext fun y => and_congr_right fun _ => and_congr ?_ ?_
  · rw [has_iff h (by omega)]
    change _ ↔ y.2 ∈ (r.state v (r.at v (4 * s + d))).known.chains
    rw [e1]
  · change _ ↔ (r.state v (r.at v t)).known.root ≤ y.2
    rw [ht]

/-- The view of a node when it votes. -/
theorem view_eq (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (r.at v (4 * s + 5))) :
    (r.state v (r.at v (4 * s + 5))).view s = r.paper.view twoProposals v s := by
  obtain ⟨e, he, ha⟩ := vote_at (r := r) v s
  have hl := had_look h (d := 3) (by omega) (ha ▸ hu) (by omega) (by omega) ha
  have h5 := heard_all h (d := 5) (e := e) (by omega) (ha ▸ hu) (by omega)
  rw [← ha] at hl h5
  unfold State.view Chain.Run.view
  dsimp only
  rw [hl, h5]
  have t : {x : V × B | ∃ Q, (r.state v (r.at v (4 * s + 5))).open' = {Q} ∧ x ∈ Q.votes.all ∧ (x ∈ r.paper.seen v s 5 ∨ x.1 ∈ votedTwice (r.paper.seen v s 5))} =
      Prod.snd '' r.paper.taken twoProposals v s := by
    ext x
    constructor
    · rintro ⟨Q, h1, h2, h3⟩; exact ⟨(Q, x), ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨⟨Q, y⟩, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨Q, h1, h2, h3⟩
  refine congrArg₂ (fun S S' => (⟨_ ∪ S, _ ∪ S', 4 * s + 5⟩ : Look V B)) t ?_
  ext x
  constructor
  · rintro ⟨⟨Q, h1, h2, h3⟩, Q', h1', h4, h5, h6⟩
    obtain rfl : Q = Q' := Set.singleton_injective (h1.symm.trans h1')
    exact ⟨(Q, x), ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
  · rintro ⟨⟨Q, y⟩, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
    exact ⟨⟨Q, h1, h2, h3⟩, Q, h1, h4, h5, h6⟩

theorem domain_eq (h : r.Follows) (v : V) (s : Nat) : (r.state v (r.at v (4 * s + 5))).domain s = r.paper.domain v s := by
  ext C
  refine and_congr_right fun hC => or_congr ?_ Iff.rfl
  obtain ⟨e, he, ha⟩ := vote_at (r := r) v s
  have hC : C ∈ (r.state v (r.at v (4 * s + 5))).known.chains := hC
  change _ ↔ C ∈ (r.state v (r.at v (4 * s + 3))).known.chains
  rw [show r.at v (4 * s + 3) = 4 * s + 3 from at_id (by omega)]
  exact came_iff h v _ C hC _ (by omega)

/-! ### What a node does in a step -/

theorem SameView.reads {n n' : State P} (h : SameView n n') : n'.limits = n.limits ∧ (∀ s, n'.view s = n.view s) ∧ (∀ s, n'.domain s = n.domain s) ∧
    (∀ s d t, n'.had s d t = n.had s d t) ∧ n'.open' = n.open' := by
  obtain ⟨-, h2, h3, -, h5, h6, -⟩ := h
  have o : n'.open' = n.open' := by unfold State.open'; rw [h3, h5]
  have hd : ∀ s d t, n'.had s d t = n.had s d t := fun s d t => by unfold State.had; rw [h2, h5, h6]
  exact ⟨by unfold State.limits; rw [h5], fun s => by unfold State.view; rw [hd, o, h2, h5], fun s => by unfold State.domain; rw [h5, h6, o], hd, o⟩

/-- The slot before, up to now. -/
def Full (r : Run P) (v : V) (t : Nat) : Prop := 1 ≤ t / 4 ∧ v ∈ r.upTo (t / 4 - 1) t

/-- A step at which the locks stay. -/
structure Idle (r : Run P) (v : V) (t : Nat) : Prop where
  locks : (r.state v (t + 1)).locks = (r.state v t).locks ∨ ¬ (r.up v t ∧ r.up v (t + 1)) ∧ (r.state v (t + 1)).locks = P.keeper.restart (r.state v t).locks
  early : Full r v (t + 1) → (t + 1) % 4 = 0 → ¬ (r.state v (t + 1)).voted
  vote : Full r v (t + 1) → (t + 1) % 4 = 1 → (r.state v t).voted
  count : Full r v (t + 1) → (t + 1) % 4 ≠ 2

theorem step_cases (h : r.Follows) (v : V) (t : Nat) : Idle r v t ∨ (Full r v (t + 1) ∧ ∃ m, SameView m (r.state v (t + 1)) ∧ m.locks = (r.state v t).locks ∧
    (((t + 1) % 4 ≤ 1 ∧ r.state v (t + 1) = m.settle ((t + 1) / 4 - 1) ∧ ((t + 1) % 4 = 1 → ¬ (r.state v t).voted)) ∨
      ((t + 1) % 4 = 2 ∧ r.state v (t + 1) = m.count ((t + 1) / 4 - 1)))) := by
  by_cases hu : r.up v (t + 1)
  swap
  · have no : ¬ Full r v (t + 1) := fun h' => hu (h'.2 _ (by omega) le_rfl)
    exact Or.inl ⟨Or.inl (by rw [h.sleeps v t hu]), fun h' => absurd h' no, fun h' => absurd h' no, fun h' => absurd h' no⟩
  obtain ⟨n, e, hn⟩ := entry h v t hu
  have hs := sane h v t
  rw [← e.known.1] at hs
  have hv := act_view n (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) hs
  have g := before_got n (t + 1) (r.blocks v (t + 1)) hs
  set m := before n (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) with hm
  have ml : m.locks = n.locks := (g.same.2.2.2.2.2.2.2.1).trans (turned n (t + 1)).2.2.1
  have msince : m.since = n.since := before_since n (t + 1) _ _ hs
  have mv : (t + 1) % 4 = 0 → ¬ m.voted := fun h0 => by
    rw [show m.voted = _ from g.same.2.2.2.2.2.2.1, ite_eq_left h0]; exact id
  have full : Joined n (t + 1) ↔ Full r v (t + 1) := by
    refine and_congr_right fun h1 => ?_
    have h2 := since_iff h hu (τ := 4 * ((t + 1) / 4 - 1)) (by omega)
    rw [hn, hv.2.2.2.1, msince] at h2
    exact h2
  -- a node that takes part was up before
  have was : Full r v (t + 1) → r.up v t ∧ n = r.state v t := fun h1 => by
    have : r.up v t := h1.2 t (by have := h1.1; omega) (by omega)
    exact ⟨this, (e.resolve_right fun h' => h'.1 this).2⟩
  have lk : n.locks = (r.state v t).locks ∨ ¬ (r.up v t ∧ r.up v (t + 1)) ∧ n.locks = P.keeper.restart (r.state v t).locks := by
    rcases e with ⟨-, rfl⟩ | ⟨h1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fun h' => h1 h'.1, rfl⟩
  have idle : n.act (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) = m → (Full r v (t + 1) → (t + 1) % 4 = 1 → (r.state v t).voted) → (Full r v (t + 1) → (t + 1) % 4 ≠ 2) → Idle r v t :=
    fun h1 h2 h3 => ⟨by rw [hn, h1, ml]; exact lk, fun _ h0 => by rw [hn, h1]; exact mv h0, h2, h3⟩
  rcases act_eq n (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) hs with ⟨h1, e1⟩ | ⟨h1, h2⟩
  · exact Or.inl (idle e1 (fun h' => absurd (full.2 h') h1) fun h' => absurd (full.2 h') h1)
  have hf := full.1 h1
  obtain ⟨-, hw⟩ := was hf
  have act : ∀ {n'}, n.act (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) = n' → r.state v (t + 1) = n' := fun e1 => hn.trans e1
  have sv : SameView m (r.state v (t + 1)) := by rw [hn]; exact hv
  have ml' : m.locks = (r.state v t).locks := by rw [ml, hw]
  rcases h2 with ⟨h0, -, e1⟩ | ⟨h0, -, e1⟩ | ⟨h0, h3, e1⟩ | ⟨h0, h3, e1⟩ | ⟨h0, e1⟩ | ⟨h0, e1⟩
  · exact Or.inr ⟨hf, m, sv, ml', Or.inl ⟨by omega, act e1, fun h' => by omega⟩⟩
  · exact Or.inl (idle e1 (fun _ h' => by omega) fun _ => by omega)
  · exact Or.inl (idle e1 (fun _ _ => hw ▸ h3) fun _ => by omega)
  · exact Or.inr ⟨hf, m, sv, ml', Or.inl ⟨by omega, act e1, fun _ => hw ▸ h3⟩⟩
  · exact Or.inr ⟨hf, m, sv, ml', Or.inr ⟨h0, act e1⟩⟩
  · exact Or.inl (idle e1 (fun _ h' => by omega) fun _ => by omega)

/-- **The vote.** A node that is up until its vote settles then, with the locks that it had before.
-/
theorem vote_step (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (r.at v (4 * s + 5))) :
    ∃ m, SameView m (r.state v (r.at v (4 * s + 5))) ∧ m.locks = (r.state v (r.at v (4 * s + 5) - 1)).locks ∧ r.state v (r.at v (4 * s + 5)) = m.settle s := by
  rcases at_cases (r := r) v (4 * s + 5) with ⟨h1, h2⟩ | ⟨-, h2, h1⟩ <;> rw [h1] at hu ⊢
  · have hf : Full r v (4 * s + 4 + 1) := ⟨by omega, by rwa [show (4 * s + 4 + 1) / 4 - 1 = s by omega]⟩
    rcases step_cases h v (4 * s + 4) with hi | ⟨-, m, h3, h4, ⟨-, h5, -⟩ | ⟨h5, -⟩⟩
    · exact absurd (hi.vote hf (by omega)) (h2 (by omega))
    · rw [show (4 * s + 4 + 1) / 4 - 1 = s by omega] at h5
      exact ⟨m, h3, h4, h5⟩
    · omega
  · have hf : Full r v (4 * s + 3 + 1) := ⟨by omega, by rwa [show (4 * s + 3 + 1) / 4 - 1 = s by omega]⟩
    rcases step_cases h v (4 * s + 3) with hi | ⟨-, m, h3, h4, ⟨-, h5, -⟩ | ⟨h5, -⟩⟩
    · exact absurd h2 (hi.early hf (by omega))
    · rw [show (4 * s + 3 + 1) / 4 - 1 = s by omega] at h5
      exact ⟨m, h3, h4, h5⟩
    · omega

/-- **The count.** -/
theorem count_step (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.awake s) :
    ∃ m, SameView m (r.state v (4 * s + 6)) ∧ m.locks = (r.state v (4 * s + 5)).locks ∧ r.state v (4 * s + 6) = m.count s := by
  have hf : Full r v (4 * s + 5 + 1) := ⟨by omega, by rwa [show (4 * s + 5 + 1) / 4 - 1 = s by omega]⟩
  rcases step_cases h v (4 * s + 5) with hi | ⟨-, m, h3, h4, ⟨h5, -⟩ | ⟨-, h5⟩⟩
  · exact absurd (by omega) (hi.count hf)
  · omega
  · rw [show (4 * s + 5 + 1) / 4 - 1 = s by omega] at h5
    exact ⟨m, h3, h4, h5⟩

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

theorem lim_at {v : V} {t t' : Nat} (h : r.at v t = t') : lim r v t = (r.state v t').limits := by rw [← h]; rfl

/-- Moving a lock when a node votes in slot `s + 1`. -/
noncomputable abbrev mv (r : Run (goldilocks k c committee x)) (v : V) (s : Nat) (L : Lock B) : Lock B := (Lk k c committee r).moves v s (r.paper.view twoProposals v s) L

theorem idle_lk {v : V} {t : Nat} (h : Idle r v t) : (lk r v (t + 1)).locks = (lk r v t).locks ∧ (r.up v t → r.up v (t + 1) → lk r v (t + 1) = lk r v t) ∧
    ∀ i, (lk r v t).results i = none → (lk r v (t + 1)).results i = none := by
  rcases h.locks with h | ⟨h', h⟩
  · have h : lk r v (t + 1) = lk r v t := h
    exact ⟨by rw [h], fun _ _ => h, fun i hi => by rw [h]; exact hi⟩
  · have h : lk r v (t + 1) = ⟨fun _ => none, (lk r v t).locks⟩ := h
    exact ⟨by rw [h], fun a b => absurd ⟨a, b⟩ h', fun i _ => by rw [h]⟩

/-- Settling moves the locks as the chain does. -/
theorem settled_lk (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.upTo s (r.at v (4 * s + 5))) :
    (lk r v (r.at v (4 * s + 5))).locks = {y | ∃ L, (y.1, L) ∈ (lk r v (r.at v (4 * s + 5) - 1)).locks ∧ s < L.last ∧ y.2 = mv r v s L} ∧
      (lk r v (r.at v (4 * s + 5))).results = (lk r v (r.at v (4 * s + 5) - 1)).results ∧ (r.state v (r.at v (4 * s + 5))).used = r.paper.view twoProposals v s ∧
      (r.state v (r.at v (4 * s + 5))).voted := by
  obtain ⟨m, h1, h2, h3⟩ := vote_step h hu
  obtain ⟨r1, r2, -, -, -⟩ := h1.reads
  have hv : m.view s = r.paper.view twoProposals v s := (r2 s).symm.trans (view_eq h hu)
  have e : lk r v (r.at v (4 * s + 5)) = (goldilocks k c committee x).keeper.move m.locks m.limits s (m.view s) := congrArg State.locks h3
  rw [h2, hv, ← r1] at e
  refine ⟨by rw [e]; rfl, by rw [e]; rfl, (congrArg State.used h3).trans hv, ?_⟩
  rw [h3]; trivial

/-- **The locks after the vote**, 5 delays after the start of slot `s`. -/
theorem lk_five (h : r.Follows) (v : V) (s : Nat) :
    ((v ∈ r.paper.up s 5 ∧ (lk r v (4 * s + 5)).locks = {y | ∃ L, (y.1, L) ∈ (lk r v (4 * s + 2)).locks ∧ s < L.last ∧ y.2 = mv r v s L}) ∨
      (v ∉ r.paper.up s 5 ∧ (lk r v (4 * s + 5)).locks = (lk r v (4 * s + 2)).locks)) ∧
    (v ∈ r.awake s → (lk r v (4 * s + 5)).results = (lk r v (4 * s + 2)).results) ∧ ∀ i, (lk r v (4 * s + 2)).results i = none → (lk r v (4 * s + 5)).results i = none := by
  have i3 : Idle r v (4 * s + 2) := (step_cases h v (4 * s + 2)).resolve_right fun ⟨_, m, _, _, h'⟩ => by omega
  obtain ⟨a1, a2, a3⟩ := idle_lk i3
  have e3 : (4 * s + 3 + 1) / 4 - 1 = s := by omega
  have e4 : (4 * s + 4 + 1) / 4 - 1 = s := by omega
  by_cases hu : v ∈ r.paper.up s 5
  · have hu' : v ∈ r.upTo s (r.at v (4 * s + 5)) := hu
    obtain ⟨b1, b2, -, b4⟩ := settled_lk h hu'
    rcases at_cases (r := r) v (4 * s + 5) with ⟨h1, h2⟩ | ⟨-, h2, h1⟩ <;> rw [h1] at hu' b1 b2 b4
    · -- it did not vote early
      have i4 : Idle r v (4 * s + 3) := (step_cases h v (4 * s + 3)).resolve_right fun ⟨_, m, _, _, h'⟩ => by
        rcases h' with ⟨-, h', -⟩ | h'
        · exact h2 (by omega) (show (r.state v (4 * s + 3 + 1)).voted by rw [h']; trivial)
        · omega
      obtain ⟨c1, c2, c3⟩ := idle_lk i4
      rw [show 4 * s + 5 - 1 = 4 * s + 3 + 1 by omega] at b1 b2
      refine ⟨Or.inl ⟨hu, by rw [b1, c1, a1]⟩, fun hw => ?_, fun i hi => ?_⟩
      · rw [b2, c2 (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega)), a2 (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega))]
      · rw [b2]; exact c3 i (a3 i hi)
    · -- it voted early
      rw [show 4 * s + 5 - 1 - 1 = 4 * s + 2 + 1 by omega] at b1 b2
      have i5 : Idle r v (4 * s + 4) := (step_cases h v (4 * s + 4)).resolve_right fun ⟨_, m, _, _, h'⟩ => by
        rcases h' with ⟨-, -, h'⟩ | h'
        · exact h' (by omega) h2
        · omega
      obtain ⟨c1, c2, c3⟩ := idle_lk i5
      refine ⟨Or.inl ⟨hu, c1.trans (by rw [show 4 * s + 4 = 4 * s + 5 - 1 by omega, b1, a1])⟩, fun hw => ?_, fun i hi => c3 i ?_⟩
      · rw [show lk r v (4 * s + 5) = _ from c2 (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega)), show 4 * s + 4 = 4 * s + 5 - 1 by omega, b2,
          a2 (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega))]
      · rw [show 4 * s + 4 = 4 * s + 5 - 1 by omega, b2]; exact a3 i hi
  · have i4 : Idle r v (4 * s + 3) := (step_cases h v (4 * s + 3)).resolve_right fun ⟨hf, m, _, _, h'⟩ => by
      rcases h' with ⟨-, h', -⟩ | h'
      · refine hu ?_
        have hv : (r.state v (4 * s + 3 + 1)).voted := by rw [h']; trivial
        have : r.at v (4 * s + 5) = 4 * s + 4 := (at_cases v (4 * s + 5)).elim (fun h'' => absurd hv (h''.2 (by omega))) fun h'' => h''.2.2
        change v ∈ r.upTo s (r.at v (4 * s + 5))
        rw [this]
        have := hf.2
        rwa [e3] at this
      · omega
    have i5 : Idle r v (4 * s + 4) := (step_cases h v (4 * s + 4)).resolve_right fun ⟨hf, m, _, _, h'⟩ => by
      rcases h' with ⟨-, h', -⟩ | h'
      · refine hu fun t h1 h2 => ?_
        have := hf.2
        rw [e4] at this
        exact this t h1 (h2.trans (at_le v _).1)
      · omega
    obtain ⟨c1, c2, c3⟩ := idle_lk i4
    obtain ⟨d1, d2, d3⟩ := idle_lk i5
    exact ⟨Or.inr ⟨hu, d1.trans (c1.trans a1)⟩, fun hw => absurd (fun t h1 h2 => hw t h1 (by have := (at_le (r := r) v (4 * s + 5)).1; omega)) hu, fun i hi => d3 i (c3 i (a3 i hi))⟩

/-- What a node writes down when it counts is what the chain writes down. -/
theorem count_lk (h : r.Follows) {v : V} {s : Nat} (hu : v ∈ r.awake s) :
    lk r v (4 * s + 6) = (goldilocks k c committee x).keeper.write (lk r v (4 * s + 5)) (lim r v (4 * s + 6)) s (r.paper.notes v s) := by
  obtain ⟨m, h1, h2, h3⟩ := count_step h hu
  obtain ⟨r1, -, -, r4, -⟩ := h1.reads
  have e1 : r.at v (4 * s + 6) = 4 * (s + 1) + 2 := at_id (by omega)
  have a1 := had_look h (d := 2) (t := 4 * s + 6) le_rfl hu le_rfl (by omega) e1
  have a2 := heard_all h (d := 6) le_rfl hu (by omega)
  have a1 : m.had s 2 (4 * s + 6) = r.paper.look v s 2 (4 * s + 6) := (r4 _ _ _).symm.trans a1
  have a2 : by' m.last 6 = r.paper.seen v s 6 := (congrArg (by' · 6) h1.2.1).symm.trans a2
  have hr : r.paper.result v s = (m.count s).result := by rw [← h3]; exact ite_eq_left hu
  have e : lk r v (4 * s + 6) = (goldilocks k c committee x).keeper.write m.locks m.limits s ⟨(m.had s 2 (4 * s + 6)).resolved, by' m.last 6, (m.count s).result⟩ := congrArg State.locks h3
  rw [h2, a1, a2, ← hr, ← r1] at e
  rw [lim_at (r := r) (t := 4 * s + 6) (at_id (by omega))]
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
theorem lk_first (h : r.Follows) (v : V) : ∀ t ≤ 2, lk r v t = ⟨fun _ => none, ∅⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    have hs := fresh_sane (P := goldilocks k c committee x)
    have e1 : r.state v 0 = before Run.fresh 0 (r.blocks v 0) (r.arrives v 0) := by
      rw [h.first v]
      exact ((act_eq Run.fresh 0 (r.blocks v 0) (r.arrives v 0) hs).resolve_right fun h' => absurd h'.1.1 (by omega)).2
    have e2 := (before_got (Run.fresh : State (goldilocks k c committee x)) 0 (r.blocks v 0) hs).same.2.2.2.2.2.2.2.1
    exact (congrArg State.locks e1).trans (e2.trans (turned _ _).2.2.1)
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    have i : Idle r v t := (step_cases h v t).resolve_right fun ⟨hf, _⟩ => by have := hf.1; omega
    rcases i.locks with h' | ⟨-, h'⟩
    · exact (show lk r v (t + 1) = lk r v t from h').trans e
    · refine (show lk r v (t + 1) = ⟨fun _ => none, (lk r v t).locks⟩ from h').trans ?_
      rw [e]

theorem kept (h : r.Follows) (v : V) : ∀ s, Kept r v s (lk r v (4 * s + 2)) := by
  classical
  intro s
  induction s with
  | zero =>
    have e2 : lk r v (4 * 0 + 2) = ⟨fun _ => none, ∅⟩ := lk_first h v 2 le_rfl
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
    by_cases hw : v ∈ r.awake s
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
    · have i6 : Idle r v (4 * s + 5) := (step_cases h v (4 * s + 5)).resolve_right fun ⟨hf, _⟩ => hw (by
        have := hf.2
        rwa [show (4 * s + 5 + 1) / 4 - 1 = s by omega] at this)
      obtain ⟨g1, -, g3⟩ := idle_lk i6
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

end Consensus.Layers.TodayNode
end
