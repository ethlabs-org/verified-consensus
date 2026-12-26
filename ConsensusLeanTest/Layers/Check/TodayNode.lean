module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.Keeper
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Combined.TodayNodeGlue
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-! # A check of the step from nodes to today's Goldilocks on paper

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayNode

open Chain Finality Framed Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {P : Parts V B}

/-! ### What a node learns -/

/-- What holds of all that a node knows. -/
structure Sane (x : Text V B) (K : Known B) : Prop where
  finite : K.chains.Finite
  below : ∀ b ∈ K.chains, ∀ a ≤ b, a ∈ K.chains
  genesis : ⊥ ∈ K.chains
  root : K.root = ⊥ ∨ ∃ b ∈ K.chains, ∃ h, x.record.final b = some (h, K.root)
  pair : ∀ p, K.justified = some p → ∃ b ∈ K.chains, x.justified b = some p

/-- What a node knows only grows. -/
def Grows (K K' : Known B) : Prop := K.chains ⊆ K'.chains ∧ K.root ≤ K'.root
theorem Grows.refl (K : Known B) : Grows K K := ⟨subset_rfl, le_rfl⟩
theorem Grows.trans {K K' K'' : Known B} (h : Grows K K') (h' : Grows K' K'') : Grows K K'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Taking a new pair keeps all this, if it comes from the new block. -/
theorem sane_insert {x : Text V B} {K : Known B} (h : Sane x K) {b : B} (hb : ∀ a < b, a ∈ K.chains) {C : Prop} {_ : Decidable C} :
    Sane x ⟨insert b K.chains, K.root, if C then x.justified b else K.justified⟩ := by
  refine ⟨h.finite.insert b, ?_, Or.inr h.genesis, h.root.imp_right fun ⟨a, ha, h'⟩ => ⟨a, Or.inr ha, h'⟩, fun p hp => ?_⟩
  · rintro c (rfl | hc) a ha
    · exact ha.eq_or_lt.imp id fun ha => hb a ha
    · exact Or.inr (h.below c hc a ha)
  · change (if C then x.justified b else K.justified) = some p at hp
    split at hp
    · exact ⟨b, Or.inl rfl, hp⟩
    · obtain ⟨a, ha, h'⟩ := h.pair p hp
      exact ⟨a, Or.inr ha, h'⟩
theorem sane_root {x : Text V B} {K : Known B} (h : Sane x K) {b : B} (hb : b ∈ K.chains) {p : Nat × B} (hp : x.record.final b = some p) {C : Prop} {_ : Decidable C}
    (hC : C → K.root < p.2) : let K' := if C then { K with root := p.2 } else K
    Sane x K' ∧ Grows K K' ∧ K'.chains = K.chains := by
  intro K'
  change Sane x (if C then _ else _) ∧ Grows K (if C then _ else _) ∧ Known.chains (if C then _ else _) = _
  split
  · rename_i hc
    exact ⟨⟨h.finite, h.below, h.genesis, Or.inr ⟨b, hb, p.1, hp⟩, h.pair⟩, ⟨subset_rfl, (hC hc).le⟩, rfl⟩
  · exact ⟨h, .refl K, rfl⟩

theorem learn_ok (x : Text V B) {K : Known B} (h : Sane x K) (b : B) : Sane x (learn x K b) ∧ Grows K (learn x K b) ∧ (learn x K b).chains ⊆ insert b K.chains := by
  classical
  unfold learn
  by_cases hb : b ∈ K.chains ∨ ¬ (∀ a < b, a ∈ K.chains) ∨ ¬ K.root ≤ b
  · rw [ite_eq_left hb]
    exact ⟨h, .refl K, Set.subset_insert _ _⟩
  rw [ite_eq_right hb]
  push Not at hb
  have g : ∀ j, Grows K ⟨insert b K.chains, K.root, j⟩ := fun _ => ⟨Set.subset_insert _ _, le_rfl⟩
  dsimp only
  rcases hf : x.record.final b with _ | p
  · exact ⟨sane_insert h hb.2.1, g _, subset_rfl⟩
  · obtain ⟨h1, h2, h3⟩ := sane_root (sane_insert h hb.2.1) (Or.inl rfl) hf And.left
    exact ⟨h1, (g _).trans h2, h3.le⟩

/-- What getting blocks at time `t` does. -/
structure Got (t : Nat) (bs : List B) (n n' : State P) : Prop where
  sane : Sane P.text n'.known
  grows : Grows n.known n'.known
  only : ∀ b ∈ n'.known.chains, b ∈ n.known.chains ∨ b ∈ bs
  old : ∀ b ∈ n.known.chains, n'.came b = n.came b
  new : ∀ b ∈ n'.known.chains, b ∉ n.known.chains → n'.came b = t
  same : n'.current = n.current ∧ n'.last = n.last ∧ n'.offers = n.offers ∧ n'.since = n.since ∧ n'.result = n.result ∧ n'.used = n.used ∧
    n'.voted = n.voted ∧ n'.locks = n.locks ∧ n'.atStart = n.atStart

theorem getBlocks_ok (t : Nat) (bs : List B) (n : State P) (h : Sane P.text n.known) : Got t bs n (n.getBlocks t bs) := by
  classical
  induction bs generalizing n with
  | nil => exact ⟨h, .refl _, fun b hb => Or.inl hb, fun _ _ => rfl, fun b hb hn => absurd hb hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := learn_ok P.text h b
    set m : State P := { n with
      known := learn P.text n.known b
      came := if b ∈ (learn P.text n.known b).chains ∧ b ∉ n.known.chains then Function.update n.came b t else n.came } with hm
    have g := ih m h1
    have e : State.getBlocks n t (b :: bs) = m.getBlocks t bs := rfl
    rw [e]
    have hold : ∀ a ∈ n.known.chains, m.came a = n.came a := by
      intro a ha
      rw [hm]
      dsimp only
      split
      · rename_i h
        exact Function.update_of_ne (by rintro rfl; exact h.2 ha) _ _
      · rfl
    refine ⟨g.sane, h2.trans g.grows, fun a ha => ?_, fun a ha => (g.old a (h2.1 ha)).trans (hold a ha), fun a ha hn => ?_, g.same⟩
    · rcases g.only a ha with h | h
      · exact (h3 h).symm.imp id fun (h : a = b) => by rw [h]; exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · by_cases hma : a ∈ m.known.chains
      · obtain rfl : a = b := (h3 hma).resolve_right hn
        rw [g.old a hma, hm]
        dsimp only
        rw [ite_eq_left ⟨hma, hn⟩, Function.update_self]
      · exact g.new a ha hma

/-! ### One step -/

/-- The node after it got the blocks and the messages, before it acts on them. -/
noncomputable def before (n : State P) (t : Nat) (bs : List B) (M : Set (Msg V B)) : State P :=
  ((if t % 4 = 0 then n.turn else n).getBlocks t bs).hear (t / 4) (t % 4) M
/-- It is awake since the slot before began. -/
def Joined (n : State P) (t : Nat) : Prop := 1 ≤ t / 4 ∧ n.since ≤ 4 * (t / 4 - 1)

theorem before_got (n : State P) (t bs) (h : Sane P.text n.known) : Got t bs (if t % 4 = 0 then n.turn else n) ((if t % 4 = 0 then n.turn else n).getBlocks t bs) :=
  getBlocks_ok t bs _ (by split <;> exact h)
theorem before_since (n : State P) (t bs M) (h : Sane P.text n.known) : (before n t bs M).since = n.since := by
  change ((if t % 4 = 0 then n.turn else n).getBlocks t bs).since = _
  rw [(before_got n t bs h).same.2.2.2.1]; split <;> rfl

/-- Acting leaves what was heard and learned. -/
def SameView (n n' : State P) : Prop := n'.current = n.current ∧ n'.last = n.last ∧ n'.offers = n.offers ∧ n'.since = n.since ∧ n'.known = n.known ∧ n'.came = n.came ∧ n'.atStart = n.atStart

theorem act_eq (n : State P) (t bs M) (h : Sane P.text n.known) :
    (¬ Joined n t ∧ n.act t bs M = before n t bs M) ∨ (Joined n t ∧ (
      (t % 4 = 0 ∧ (before n t bs M).GoesEarly (t / 4 - 1) ∧ n.act t bs M = (before n t bs M).settle (t / 4 - 1)) ∨
      (t % 4 = 0 ∧ ¬ (before n t bs M).GoesEarly (t / 4 - 1) ∧ n.act t bs M = before n t bs M) ∨
      (t % 4 = 1 ∧ n.voted ∧ n.act t bs M = before n t bs M) ∨
      (t % 4 = 1 ∧ ¬ n.voted ∧ n.act t bs M = (before n t bs M).settle (t / 4 - 1)) ∨
      (t % 4 = 2 ∧ n.act t bs M = (before n t bs M).count (t / 4 - 1)) ∨
      (t % 4 = 3 ∧ n.act t bs M = before n t bs M))) := by
  classical
  have hs := before_since n t bs M h
  have hv : t % 4 ≠ 0 → (before n t bs M).voted = n.voted := fun h0 => by
    change ((if t % 4 = 0 then n.turn else n).getBlocks t bs).voted = _
    rw [(before_got n t bs h).same.2.2.2.2.2.2.1, ite_eq_right h0]
  have e : n.act t bs M = if 1 ≤ t / 4 ∧ (before n t bs M).since ≤ 4 * (t / 4 - 1) then
      if t % 4 = 0 then if (before n t bs M).GoesEarly (t / 4 - 1) then (before n t bs M).settle (t / 4 - 1) else before n t bs M
      else if t % 4 = 1 then if (before n t bs M).voted then before n t bs M else (before n t bs M).settle (t / 4 - 1)
      else if t % 4 = 2 then (before n t bs M).count (t / 4 - 1) else before n t bs M
    else before n t bs M := rfl
  rw [e, hs]
  by_cases hj : Joined n t
  · refine Or.inr ⟨hj, ?_⟩
    rw [ite_eq_left (show 1 ≤ t / 4 ∧ n.since ≤ 4 * (t / 4 - 1) from hj)]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h0 | h0 | h0 | h0
    · by_cases hg : (before n t bs M).GoesEarly (t / 4 - 1)
      · exact Or.inl ⟨h0, hg, by simp [h0, hg]⟩
      · exact Or.inr (Or.inl ⟨h0, hg, by simp [h0, hg]⟩)
    · rw [hv (by omega)]
      by_cases hg : n.voted
      · exact Or.inr (Or.inr (Or.inl ⟨h0, hg, by simp [h0, hg]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hg, by simp [h0, hg]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, by simp [h0]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, by simp [h0]⟩))))
  · exact Or.inl ⟨hj, ite_eq_right hj⟩

theorem act_view (n : State P) (t bs M) (h : Sane P.text n.known) : SameView (before n t bs M) (n.act t bs M) := by
  have r : ∀ m : State P, SameView m m := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases act_eq n t bs M h with ⟨-, e⟩ | ⟨-, ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e] <;>
    first | exact r _ | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### A run -/

variable {r : Run P}

/-- The state from which a node acts at time `t + 1`. -/
def Entry (r : Run P) (v : V) (t : Nat) (n : State P) : Prop :=
  (r.up v t ∧ n = r.state v t) ∨ (¬ r.up v t ∧ n = (r.state v t).wake (t + 1))

theorem entry (h : r.Follows) (v : V) (t : Nat) (hu : r.up v (t + 1)) : ∃ n, Entry r v t n ∧
    r.state v (t + 1) = n.act (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) := by
  by_cases hup : r.up v t
  · exact ⟨_, Or.inl ⟨hup, rfl⟩, h.next v t hup hu⟩
  · exact ⟨_, Or.inr ⟨hup, rfl⟩, h.wakes v t hup hu⟩
theorem Entry.known {v t n} (e : Entry r v t n) : n.known = (r.state v t).known ∧ n.came = (r.state v t).came := by
  rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem fresh_sane : Sane P.text (Run.fresh : State P).known :=
  ⟨Set.finite_singleton _, fun b hb a ha => by rw [Set.mem_singleton_iff.1 hb] at ha; exact le_bot_iff.1 ha, rfl, Or.inl rfl,
    fun p hp => absurd hp.symm (Option.some_ne_none p)⟩

theorem turned (n : State P) (t : Nat) : (if t % 4 = 0 then n.turn else n).known = n.known ∧ (if t % 4 = 0 then n.turn else n).came = n.came ∧
    (if t % 4 = 0 then n.turn else n).locks = n.locks ∧ (if t % 4 = 0 then n.turn else n).since = n.since := by
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- One act, for what is known. -/
theorem act_known (n : State P) (t bs M) (h : Sane P.text n.known) : let n' := n.act t bs M
    Sane P.text n'.known ∧ Grows n.known n'.known ∧ (∀ b ∈ n'.known.chains, b ∈ n.known.chains ∨ b ∈ bs) ∧
      (∀ b ∈ n.known.chains, n'.came b = n.came b) ∧ ∀ b ∈ n'.known.chains, b ∉ n.known.chains → n'.came b = t := by
  intro n'
  obtain ⟨-, -, -, -, e1, e2, -⟩ := act_view n t bs M h
  have g := before_got n t bs h
  obtain ⟨t1, t2, -, -⟩ := turned n t
  change Sane _ (n.act t bs M).known ∧ _
  rw [show n'.known = _ from e1, show n'.came = _ from e2]
  have g1 := g.grows; have g2 := g.only; have g3 := g.old; have g4 := g.new
  rw [t1] at g1 g2 g3 g4
  rw [t2] at g3
  exact ⟨g.sane, g1, g2, g3, g4⟩

theorem sane (h : r.Follows) (v : V) : ∀ t, Sane P.text (r.state v t).known
  | 0 => by rw [h.first v]; exact (act_known _ _ _ _ fresh_sane).1
  | t + 1 => by
    by_cases hu : r.up v (t + 1)
    · obtain ⟨n, e, hn⟩ := entry h v t hu
      rw [hn]
      exact (act_known _ _ _ _ (e.known.1 ▸ sane h v t)).1
    · rw [h.sleeps v t hu]; exact sane h v t

/-- One step, for what is known. -/
theorem step_known (h : r.Follows) (v : V) (t : Nat) : let n := r.state v t; let n' := r.state v (t + 1)
    Grows n.known n'.known ∧ (∀ b ∈ n'.known.chains, b ∈ n.known.chains ∨ b ∈ r.blocks v (t + 1)) ∧
      (∀ b ∈ n.known.chains, n'.came b = n.came b) ∧ ∀ b ∈ n'.known.chains, b ∉ n.known.chains → n'.came b = t + 1 := by
  intro n n'
  by_cases hu : r.up v (t + 1)
  · obtain ⟨m, e, hn⟩ := entry h v t hu
    have g := (act_known m (t + 1) (r.blocks v (t + 1)) (r.arrives v (t + 1)) (e.known.1 ▸ sane h v t)).2
    rw [← hn, e.known.1, e.known.2] at g
    exact g
  · rw [show n' = n from h.sleeps v t hu]
    exact ⟨.refl _, fun _ => Or.inl, fun _ _ => rfl, fun b hb hn => absurd hb hn⟩

theorem grows (h : r.Follows) (v : V) {t t' : Nat} (ht : t ≤ t') : Grows (r.state v t).known (r.state v t').known := by
  induction t', ht using Nat.le_induction with
  | base => exact .refl _
  | succ t' _ ih => exact ih.trans (step_known h v t').1

/-- A node knows when it got a block. -/
theorem came_iff (h : r.Follows) (v : V) : ∀ T, ∀ b ∈ (r.state v T).known.chains, ∀ i ≤ T, (r.state v T).came b ≤ i ↔ b ∈ (r.state v i).known.chains := by
  intro T
  induction T with
  | zero =>
    intro b hb i hi
    obtain rfl : i = 0 := by omega
    refine iff_of_true ?_ hb
    rw [h.first v] at hb ⊢
    obtain ⟨-, -, -, h1, h2⟩ := act_known Run.fresh 0 (r.blocks v 0) (r.arrives v 0) (fresh_sane (P := P))
    by_cases h0 : b ∈ (Run.fresh : State P).known.chains
    · exact (h1 b h0).le
    · exact (h2 b hb h0).le
  | succ T ih =>
    intro b hb i hi
    obtain ⟨-, -, h1, h2⟩ := step_known h v T
    rcases hi.lt_or_eq with hi | rfl
    · by_cases h0 : b ∈ (r.state v T).known.chains
      · rw [h1 b h0]; exact ih b h0 i (by omega)
      · rw [h2 b hb h0]
        exact iff_of_false (by omega) fun h' => h0 ((grows h v (by omega)).1 h')
    · refine iff_of_true ?_ hb
      by_cases h0 : b ∈ (r.state v T).known.chains
      · rw [h1 b h0]; exact ((ih b h0 T le_rfl).2 h0).trans (Nat.le_succ T)
      · exact (h2 b hb h0).le

theorem from_blocks (h : r.Follows) (v : V) : ∀ T, ∀ b ∈ (r.state v T).known.chains, b = ⊥ ∨ ∃ t ≤ T, b ∈ r.blocks v t := by
  intro T
  induction T with
  | zero =>
    intro b hb
    rw [h.first v] at hb
    exact ((act_known Run.fresh 0 _ _ (fresh_sane (P := P))).2.2.1 b hb).imp (fun h => h) fun h => ⟨0, le_rfl, h⟩
  | succ T ih =>
    intro b hb
    rcases (step_known h v T).2.1 b hb with h0 | h0
    · exact (ih b h0).imp_right fun ⟨t, h1, h2⟩ => ⟨t, h1.trans (Nat.le_succ T), h2⟩
    · exact Or.inr ⟨T + 1, le_rfl, h0⟩

/-! ### What a node has heard -/

/-- What a node that is up holds at time `4 * s + d`. -/
structure Holds (r : Run P) (v : V) (s d : Nat) (n : State P) : Prop where
  current : ∀ x X a, ((x, X), a) ∈ n.current ↔ a ≤ d ∧ n.since ≤ 4 * s + a ∧ .vote s x X ∈ r.arrives v (4 * s + a)
  last : ∀ x X a, ((x, X), a) ∈ n.last ↔ ∃ s', s = s' + 1 ∧ a ≤ d + 4 ∧ n.since ≤ 4 * s' + a ∧ .vote s' x X ∈ r.arrives v (4 * s' + a)
  offers : ∀ Q, Q ∈ n.offers ↔ ∃ a ≤ d, n.since ≤ 4 * s + a ∧ .offer s Q ∈ r.arrives v (4 * s + a)
  since : n.since ≤ 4 * s + d
  up : ∀ t, n.since ≤ t → t ≤ 4 * s + d → r.up v t
  woke : n.since = 0 ∨ ¬ r.up v (n.since - 1)

theorem heard_holds {v : V} {s d : Nat} {n : State P} (hd : d < 4)
    (h1 : ∀ x X a, ((x, X), a) ∈ n.current ↔ a < d ∧ n.since ≤ 4 * s + a ∧ .vote s x X ∈ r.arrives v (4 * s + a))
    (h2 : ∀ x X a, ((x, X), a) ∈ n.last ↔ ∃ s', s = s' + 1 ∧ a < d + 4 ∧ n.since ≤ 4 * s' + a ∧ .vote s' x X ∈ r.arrives v (4 * s' + a))
    (h3 : ∀ Q, Q ∈ n.offers ↔ ∃ a < d, n.since ≤ 4 * s + a ∧ .offer s Q ∈ r.arrives v (4 * s + a))
    (h4 : n.since ≤ 4 * s + d) (h5 : ∀ t, n.since ≤ t → t ≤ 4 * s + d → r.up v t)
    (h6 : n.since = 0 ∨ ¬ r.up v (n.since - 1)) : Holds r v s d (n.hear s d (r.arrives v (4 * s + d))) := by
  refine ⟨fun x X a => ?_, fun x X a => ?_, fun Q => ?_, h4, h5, h6⟩
  · change ((x, X), a) ∈ n.current ∨ (_ ∧ a = d) ↔ a ≤ d ∧ n.since ≤ _ ∧ _
    rw [h1]
    constructor
    · rintro (⟨h, h', h''⟩ | ⟨h, rfl⟩)
      · exact ⟨h.le, h', h''⟩
      · exact ⟨le_rfl, h4, h⟩
    · rintro ⟨h, h', h''⟩
      rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨h, h', h''⟩
      · exact Or.inr ⟨h'', rfl⟩
  · change ((x, X), a) ∈ n.last ∨ (∃ s', s = s' + 1 ∧ _ ∧ a = d + 4) ↔ ∃ s', s = s' + 1 ∧ a ≤ d + 4 ∧ n.since ≤ _ ∧ _
    rw [h2]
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
  · change Q ∈ n.offers ∨ _ ↔ ∃ a ≤ d, n.since ≤ _ ∧ _
    rw [h3]
    constructor
    · rintro (⟨a, h, h', h''⟩ | h)
      · exact ⟨a, h.le, h', h''⟩
      · exact ⟨d, le_rfl, h4, h⟩
    · rintro ⟨a, h, h', h''⟩
      rcases h.lt_or_eq with h | rfl
      · exact Or.inl ⟨a, h, h', h''⟩
      · exact Or.inr h''

theorem Holds.of_eq {v : V} {s d : Nat} {n n' : State P} (h : Holds r v s d n) (h1 : n'.current = n.current)
    (h2 : n'.last = n.last) (h3 : n'.offers = n.offers) (h4 : n'.since = n.since) : Holds r v s d n' :=
  ⟨by rw [h1, h4]; exact h.1, by rw [h2, h4]; exact h.2, by rw [h3, h4]; exact h.3, by rw [h4]; exact h.4,
    by rw [h4]; exact h.5, by rw [h4]; exact h.6⟩

/-- One step: from the state before, with the turn made. -/
theorem holds_act {v : V} {n : State P} (t : Nat) (hn : Sane P.text n.known) (H : Holds r v (t / 4) (t % 4) ((if t % 4 = 0 then n.turn else n).hear (t / 4) (t % 4) (r.arrives v t))) :
    Holds r v (t / 4) (t % 4) (n.act t (r.blocks v t) (r.arrives v t)) := by
  obtain ⟨e1, e2, e3, e4, -⟩ := act_view n t (r.blocks v t) (r.arrives v t) hn
  obtain ⟨g1, g2, g3, g4, -⟩ := (before_got n t (r.blocks v t) hn).same
  refine (Holds.of_eq H ?_ ?_ ?_ ?_).of_eq e1 e2 e3 e4
  · exact congrArg (· ∪ _) g1
  · exact congrArg (· ∪ _) g2
  · exact congrArg (· ∪ _) g3
  · exact g4

theorem holds (h : r.Follows) (v : V) : ∀ t, r.up v t → Holds r v (t / 4) (t % 4) (r.state v t) := by
  intro t
  induction t with
  | zero =>
    intro hu
    rw [h.first v]
    refine holds_act 0 fresh_sane ?_
    refine heard_holds (s := 0) (d := 0) (by omega) (fun x X a => ?_) (fun x X a => ?_) (fun Q => ?_) le_rfl
      (fun t _ ht => by obtain rfl : t = 0 := by omega
                        exact hu) (Or.inl rfl)
    · simp [State.turn, Run.fresh]
    · simp [State.turn, Run.fresh]
    · simp [State.turn, Run.fresh]
  | succ t ih =>
    intro hu
    have e : r.arrives v (t + 1) = r.arrives v (4 * ((t + 1) / 4) + (t + 1) % 4) := by congr 1; omega
    by_cases hup : r.up v t
    · have H := ih hup
      rw [h.next v t hup hu]
      refine holds_act (t + 1) (sane h v t) ?_
      have hup' : ∀ t', (r.state v t).since ≤ t' → t' ≤ t + 1 → r.up v t' := fun t' h1 h2 => by
        rcases h2.lt_or_eq with h2 | rfl
        · exact H.up t' h1 (by omega)
        · exact hu
      have hs := H.since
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
        · rw [H.offers]; simp only [Nat.lt_succ_iff]
    · rw [h.wakes v t hup hu]
      refine holds_act (t + 1) (sane h v t) ?_
      rw [e]
      have hw : ∀ n : State P, n = (if (t + 1) % 4 = 0 then ((r.state v t).wake (t + 1)).turn else (r.state v t).wake (t + 1)) →
          n.current = ∅ ∧ n.last = ∅ ∧ n.offers = ∅ ∧ n.since = t + 1 := by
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

/-- A node that is up knows since when. -/
theorem since_iff (h : r.Follows) {v : V} {t : Nat} (hu : r.up v t) {τ : Nat} (_ : τ ≤ t) :
    (r.state v t).since ≤ τ ↔ ∀ t', τ ≤ t' → t' ≤ t → r.up v t' := by
  have H := holds h v t hu
  have hs := H.since
  constructor
  · exact fun h1 t' h2 h3 => H.up t' (h1.trans h2) (by omega)
  · intro h1
    by_contra hlt
    rcases H.woke with h | h
    · omega
    · exact h (h1 _ (by omega) (by omega))

/-- The votes of slot `s` that arrived by time `T`. -/
def Heard (r : Run P) (v : V) (s T : Nat) : Votes V B := {x | ∃ t, 4 * s ≤ t ∧ t ≤ T ∧ r.up v t ∧ .vote s x.1 x.2 ∈ r.arrives v t}

theorem last_eq (h : r.Follows) {v : V} {s d e : Nat} (he : e ≤ 2) (hu : ∀ t, 4 * s ≤ t → t ≤ 4 * (s + 1) + e → r.up v t) :
    by' (r.state v (4 * (s + 1) + e)).last d = Heard r v s (min (4 * s + d) (4 * (s + 1) + e)) := by
  have H := holds h v (4 * (s + 1) + e) (hu _ (by omega) le_rfl)
  rw [show (4 * (s + 1) + e) / 4 = s + 1 by omega, show (4 * (s + 1) + e) % 4 = e by omega] at H
  have h0 := (since_iff h (hu _ (by omega) le_rfl) (by omega)).2 hu
  ext ⟨x, X⟩
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨s', e, h1, -, h⟩ := (H.last x X a).1 h
    obtain rfl : s = s' := by omega
    exact ⟨4 * s + a, by omega, by omega, hu _ (by omega) (by omega), h⟩
  · rintro ⟨t, h1, h2, -, h⟩
    exact ⟨t - 4 * s, by omega, (H.last x X _).2 ⟨s, rfl, by omega, by omega, by rwa [show 4 * s + (t - 4 * s) = t by omega]⟩⟩

theorem current_eq (h : r.Follows) {v : V} {s d : Nat} (hd : d < 4) (hu : ∀ t, 4 * s ≤ t → t ≤ 4 * s + d → r.up v t) :
    by' (r.state v (4 * s + d)).current d = Heard r v s (4 * s + d) := by
  have H := holds h v (4 * s + d) (hu _ (by omega) le_rfl)
  rw [show (4 * s + d) / 4 = s by omega, show (4 * s + d) % 4 = d by omega] at H
  have h0 := (since_iff h (hu _ (by omega) le_rfl) (by omega)).2 hu
  ext ⟨x, X⟩
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨h1, -, h⟩ := (H.current x X a).1 h
    exact ⟨4 * s + a, by omega, by omega, hu _ (by omega) (by omega), h⟩
  · rintro ⟨t, h1, h2, -, h⟩
    exact ⟨t - 4 * s, by omega, (H.current x X _).2 ⟨by omega, by omega, by rwa [show 4 * s + (t - 4 * s) = t by omega]⟩⟩

end Consensus.Layers.TodayNode
end
