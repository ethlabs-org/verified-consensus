module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.Keeper
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Combined.TodayCallsConfirm
public import ConsensusLeanTest.Layers.Combined.TodayCallsStep
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-! # A check of the step from nodes to today's Goldilocks on paper

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayCalls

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

theorem learn_ok (x : Text V B) {K : Known B} (h : Sane x K) {b : B} (hb : ∀ a < b, a ∈ K.chains) : Sane x (learn x K b) ∧ Grows K (learn x K b) ∧ (learn x K b).chains = insert b K.chains := by
  classical
  unfold learn
  have g : ∀ j, Grows K ⟨insert b K.chains, K.root, j⟩ := fun _ => ⟨Set.subset_insert _ _, le_rfl⟩
  dsimp only
  rcases hf : x.record.final b with _ | p
  · exact ⟨sane_insert h hb, g _, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := sane_root (sane_insert h hb) (Or.inl rfl) hf And.left
    exact ⟨h1, (g _).trans h2, h3⟩

/-! ### One call -/

/-- The node after a call, before it goes early. It may have confirmed a block early. -/
noncomputable def got (t : Nat) (n : State P) : Call V B → State P
  | .restart => { (State.fresh : State P) with
      known := n.known, came := n.came, locks := P.keeper.restart n.locks, since := t }
  | .block b => open Classical in if Refuses P.text n.known ((t - 1) / 4) b then n else
      ({ n with known := learn P.text n.known b, came := Function.update n.came b t } : State P).confirm t
  | .vote s x X => open Classical in
      let seen := by' (n.votes s) t
      (if (s = (t - 1) / 4 ∨ s + 1 = (t - 1) / 4) ∧ (x, X) ∉ seen ∧ x ∉ votedTwice seen then
        { n with votes := Function.update n.votes s (insert ((x, X), t) (n.votes s)) }
      else n).confirm t

/-- It goes early. -/
structure Goes (n : State P) (t s : Nat) : Prop where
  time : t = 4 * s + 5
  joined : n.Joined t
  first : n.voted ≠ s + 1
  goal : ∃ Q ∈ n.open' s, ∃ H, (n.settle s).IsVoteHead s H ∧ (Q.parent = H ∨ Q.block = H)

theorem tryEarly_cases (n : State P) (t : Nat) : n.tryEarly t = n.confirm t ∨ ∃ s, Goes (n.confirm t) t s ∧ n.tryEarly t = (n.confirm t).settle s := by
  classical
  unfold State.tryEarly
  dsimp only
  split
  · next h =>
    refine Or.inr ⟨t / 4 - 1, ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩, rfl⟩
    have := h.2.1.1; omega
  · exact Or.inl rfl

theorem take_cases (t : Nat) (n : State P) (c : Call V B) : n.take t c = got t n c ∨ c ≠ .restart ∧ ∃ s, Goes (got t n c) t s ∧ n.take t c = (got t n c).settle s := by
  classical
  cases c with
  | restart => exact Or.inl rfl
  | block b =>
    unfold State.take got
    dsimp only
    split
    · exact Or.inl rfl
    · exact (tryEarly_cases _ t).imp id fun h => ⟨by simp, h⟩
  | vote s x X =>
    unfold State.take got
    dsimp only
    split <;> exact (tryEarly_cases _ t).imp id fun h => ⟨by simp, h⟩

/-- What a call leaves as it was. -/
theorem got_same (t : Nat) (n : State P) {c : Call V B} (hc : c ≠ .restart) :
    (got t n c).voted = n.voted ∧ (got t n c).since = n.since ∧ (got t n c).result = n.result := by
  classical
  have key : ∀ m : State P, (m.confirm t).voted = m.voted ∧ (m.confirm t).since = m.since ∧ (m.confirm t).result = m.result := fun m => by
    obtain ⟨l, e⟩ := confirm_eq m t
    rw [e]; exact ⟨rfl, rfl, rfl⟩
  cases c with
  | restart => exact absurd rfl hc
  | block b => unfold got; dsimp only; split; exacts [⟨rfl, rfl, rfl⟩, key _]
  | vote s x X => unfold got; dsimp only; split <;> exact key _
theorem got_locks [Fact (P.early = none)] (t : Nat) (n : State P) {c : Call V B} (hc : c ≠ .restart) : (got t n c).locks = n.locks := by
  classical
  cases c with
  | restart => exact absurd rfl hc
  | block b => unfold got; dsimp only; rw [confirm_off]; split <;> rfl
  | vote s x X => unfold got; dsimp only; rw [confirm_off]; split <;> rfl

/-- **From a node to what it becomes later**, for what it knows. All that is new came after step
`T`. -/
structure Later (T : Nat) (n n' : State P) : Prop where
  grows : Grows n.known n'.known
  old : ∀ b ∈ n.known.chains, n'.came b = n.came b
  new : ∀ b ∈ n'.known.chains, b ∉ n.known.chains → T < n'.came b
/-- The same for its votes, if it did not restart. -/
structure Hears (T : Nat) (n n' : State P) : Prop where
  keeps : ∀ s, n.votes s ⊆ n'.votes s
  new : ∀ s, ∀ y ∈ n'.votes s, y ∉ n.votes s → T < y.2

theorem Later.refl (T : Nat) (n : State P) : Later T n n := ⟨.refl _, fun _ _ => rfl, fun _ h h' => absurd h h'⟩
theorem Hears.refl (T : Nat) (n : State P) : Hears T n n := ⟨fun _ => subset_rfl, fun _ _ h h' => absurd h h'⟩
theorem Later.trans {T T' : Nat} {n n' n'' : State P} (hT : T ≤ T') (h : Later T n n') (h' : Later T' n' n'') : Later T n n'' :=
  ⟨h.grows.trans h'.grows, fun b hb => (h'.old b (h.grows.1 hb)).trans (h.old b hb), fun b hb hn => by
    by_cases h1 : b ∈ n'.known.chains
    · rw [h'.old b h1]; exact h.new b h1 hn
    · exact hT.trans_lt (h'.new b hb h1)⟩
theorem Hears.trans {T T' : Nat} {n n' n'' : State P} (hT : T ≤ T') (h : Hears T n n') (h' : Hears T' n' n'') : Hears T n n'' :=
  ⟨fun s => (h.keeps s).trans (h'.keeps s), fun s y hy hn => by
    by_cases h1 : y ∈ n'.votes s
    · exact h.new s y h1 hn
    · exact hT.trans_lt (h'.new s y hy h1)⟩
/-- Acting leaves what was heard and learned. -/
def SameView (n n' : State P) : Prop := n'.votes = n.votes ∧ n'.known = n.known ∧ n'.came = n.came ∧ n'.since = n.since
theorem SameView.later {n n' : State P} (h : SameView n n') (T : Nat) : Later T n n' :=
  ⟨by rw [h.2.1]; exact .refl _, fun _ _ => by rw [h.2.2.1], fun b hb hn => absurd (h.2.1 ▸ hb) hn⟩
theorem SameView.hears {n n' : State P} (h : SameView n n') (T : Nat) : Hears T n n' :=
  ⟨fun _ => by rw [h.1], fun _ y hy hn => absurd (h.1 ▸ hy) hn⟩
theorem confirm_view (n : State P) (t : Nat) : SameView n (n.confirm t) := by
  obtain ⟨l, e⟩ := confirm_eq n t
  rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem settle_view (n : State P) (s : Nat) : SameView n (n.settle s) := ⟨rfl, rfl, rfl, rfl⟩
theorem count_view (n : State P) (s : Nat) : SameView n (n.count s) := ⟨rfl, rfl, rfl, rfl⟩

/-- What holds of a node after step `T`, or in it. `C` are the calls so far, each with its step. -/
structure Fine (T : Nat) (C : Nat → Call V B → Prop) (n : State P) : Prop where
  sane : Sane P.text n.known
  came : ∀ b ∈ n.known.chains, n.came b ≤ T ∧ (b = ⊥ ∨ C (n.came b) (.block b))
  votes : ∀ s, ∀ y ∈ n.votes s, y.2 ≤ T ∧ C y.2 (.vote s y.1.1 y.1.2)
  since : n.since ≤ T

theorem Fine.mono {T T' : Nat} {C C' : Nat → Call V B → Prop} {n : State P} (h : Fine T C n) (hT : T ≤ T') (hC : ∀ t ≤ T, ∀ c, C t c → C' t c) : Fine T' C' n :=
  ⟨h.sane, fun b hb => ⟨(h.came b hb).1.trans hT, (h.came b hb).2.imp_right (hC _ (h.came b hb).1 _)⟩, fun s y hy => ⟨(h.votes s y hy).1.trans hT, hC _ (h.votes s y hy).1 _ (h.votes s y hy).2⟩, h.since.trans hT⟩
theorem Fine.view {T : Nat} {C : Nat → Call V B → Prop} {n n' : State P} (h : Fine T C n) (e : SameView n n') : Fine T C n' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact ⟨e2 ▸ h.sane, by rw [e2, e3]; exact h.came, by rw [e1]; exact h.votes, e4 ▸ h.since⟩

theorem got_ok {T t : Nat} (hT : T < t) {C : Nat → Call V B → Prop} {n : State P} (h : Fine t C n) {c : Call V B} (hc : C t c) :
    Fine t C (got t n c) ∧ Later T n (got t n c) ∧ (c ≠ .restart → Hears T n (got t n c)) := by
  classical
  have wrap : ∀ m : State P, (Fine t C m ∧ Later T n m ∧ (c ≠ .restart → Hears T n m)) →
      Fine t C (m.confirm t) ∧ Later T n (m.confirm t) ∧ (c ≠ .restart → Hears T n (m.confirm t)) := fun m ⟨h1, h2, h3⟩ =>
    have v := confirm_view m t
    ⟨h1.view v, h2.trans le_rfl (v.later T), fun h => (h3 h).trans le_rfl (v.hears T)⟩
  cases c with
  | restart => exact ⟨⟨h.sane, h.came, fun _ _ h => h.elim, le_rfl⟩, ⟨.refl _, fun _ _ => rfl, fun _ h h' => absurd h h'⟩, fun h => absurd rfl h⟩
  | block b =>
    unfold got
    dsimp only
    split
    · exact ⟨h, .refl T n, fun _ => .refl T n⟩
    · next hb =>
      unfold Refuses at hb
      push Not at hb
      obtain ⟨h1, h2, h3⟩ := learn_ok P.text h.sane hb.2.1
      have old : ∀ a ∈ n.known.chains, Function.update n.came b t a = n.came a := fun a ha => Function.update_of_ne (by rintro rfl; exact hb.1 ha) _ _
      refine wrap _ ⟨⟨h1, fun a ha => ?_, h.votes, h.since⟩, ⟨h2, old, fun a ha hn => ?_⟩, fun _ => ⟨fun _ => subset_rfl, fun _ _ h h' => absurd h h'⟩⟩
      · change Function.update n.came b t a ≤ t ∧ (_ ∨ C (Function.update n.came b t a) _)
        rcases (h3 ▸ ha : a ∈ insert b n.known.chains) with rfl | ha
        · rw [Function.update_self]; exact ⟨le_rfl, Or.inr hc⟩
        · rw [old a ha]; exact h.came a ha
      · obtain rfl : a = b := (h3 ▸ ha : a ∈ insert b n.known.chains).resolve_right hn
        change T < Function.update n.came a t a
        rwa [Function.update_self]
  | vote s x X =>
    unfold got
    dsimp only
    refine wrap _ ?_
    split
    · have mem : ∀ {j : Nat} {y : (V × B) × Nat}, y ∈ (Function.update n.votes s (insert ((x, X), t) (n.votes s)) : Nat → Set ((V × B) × Nat)) j → y ∈ n.votes j ∨ j = s ∧ y = ((x, X), t) := fun {j y} hy => by
        by_cases hj : j = s
        · subst hj; rw [Function.update_self] at hy; exact hy.symm.imp id fun h => ⟨rfl, h⟩
        · rw [Function.update_of_ne hj] at hy; exact Or.inl hy
      refine ⟨⟨h.sane, h.came, fun j y hy => ?_, h.since⟩, ⟨.refl _, fun _ _ => rfl, fun _ h h' => absurd h h'⟩, fun _ => ⟨fun j y hy => ?_, fun j y hy hn => ?_⟩⟩
      · rcases mem hy with h' | ⟨rfl, rfl⟩
        · exact h.votes j y h'
        · exact ⟨le_rfl, hc⟩
      · change y ∈ (Function.update n.votes s (insert ((x, X), t) (n.votes s)) : Nat → Set ((V × B) × Nat)) j
        by_cases hj : j = s
        · subst hj; rw [Function.update_self]; exact Or.inr hy
        · rwa [Function.update_of_ne hj]
      · rcases mem hy with h' | ⟨rfl, rfl⟩
        · exact absurd h' hn
        · exact hT
    · exact ⟨h, .refl T n, fun _ => .refl T n⟩

theorem take_ok {T t : Nat} (hT : T < t) {C : Nat → Call V B → Prop} {n : State P} (h : Fine t C n) {c : Call V B} (hc : C t c) :
    Fine t C (n.take t c) ∧ Later T n (n.take t c) ∧ (c ≠ .restart → Hears T n (n.take t c)) := by
  obtain ⟨h1, h2, h3⟩ := got_ok hT h hc
  rcases take_cases t n c with e | ⟨-, s, -, e⟩ <;> rw [e]
  · exact ⟨h1, h2, h3⟩
  · have v := settle_view (got t n c) s
    exact ⟨h1.view v, h2.trans le_rfl (v.later T), fun h => (h3 h).trans le_rfl (v.hears T)⟩

theorem act_cases (n : State P) (t : Nat) : n.act t = n ∧ (n.Joined t → t % 4 = 1 → n.voted = t / 4) ∧ (n.Joined t → t % 4 ≠ 2) ∨
    (n.Joined t ∧ ∃ s, t = 4 * s + 5 ∧ n.voted ≠ s + 1 ∧ n.act t = n.settle s) ∨ n.Joined t ∧ ∃ s, t = 4 * s + 6 ∧ n.act t = n.count s := by
  classical
  unfold State.act
  by_cases hj : n.Joined t
  swap
  · rw [ite_eq_right hj]; exact Or.inl ⟨rfl, fun h => absurd h hj, fun h => absurd h hj⟩
  rw [ite_eq_left hj]
  have h1 := hj.1
  by_cases h : t % 4 = 1 ∧ n.voted ≠ t / 4
  · rw [ite_eq_left h]
    exact Or.inr (Or.inl ⟨hj, t / 4 - 1, by omega, by have := h.2; omega, rfl⟩)
  rw [ite_eq_right h]
  by_cases h2 : t % 4 = 2
  · rw [ite_eq_left h2]
    exact Or.inr (Or.inr ⟨hj, t / 4 - 1, by omega, rfl⟩)
  · rw [ite_eq_right h2]
    exact Or.inl ⟨rfl, fun _ h1 => not_not.1 fun h3 => h ⟨h1, h3⟩, fun _ => h2⟩
theorem act_view (n : State P) (t : Nat) : SameView n (n.act t) := by
  rcases act_cases n t with ⟨h, -⟩ | ⟨-, s, -, -, h⟩ | ⟨-, s, -, h⟩ <;> rw [h]
  exacts [⟨rfl, rfl, rfl, rfl⟩, settle_view n s, count_view n s]

/-! ### All calls -/

variable {r : Run P}

/-- The calls of node `v`, each with its step. -/
def Calls (r : Run P) (v : V) (t : Nat) (c : Call V B) : Prop := ∃ t', t = t' + 1 ∧ c ∈ r.step v t'
/-- The number of calls in step `t + 1`. -/
def len (r : Run P) (v : V) (t : Nat) : Nat := (r.step v t).length

theorem within_zero (v : V) (t : Nat) : r.within v t 0 = r.state v t := rfl
theorem within_succ {v : V} {t i : Nat} (hi : i < len r v t) : ∃ c ∈ r.step v t, (r.step v t)[i]? = some c ∧ r.within v t (i + 1) = (r.within v t i).take (t + 1) c := by
  have e : (r.step v t)[i]? = some (r.step v t)[i] := List.getElem?_eq_getElem hi
  refine ⟨_, List.getElem_mem hi, e, ?_⟩
  unfold Run.within
  rw [List.take_add_one, e]
  simp
theorem within_len {v : V} {t i : Nat} (hi : len r v t ≤ i) : r.within v t i = r.within v t (len r v t) := by
  unfold Run.within len at *
  rw [List.take_of_length_le hi, List.take_length]
theorem within_min (v : V) (t i : Nat) : r.within v t i = r.within v t (min i (len r v t)) := by
  rcases le_total i (len r v t) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, within_len h]
/-- A step ends with the act. -/
theorem state_succ (v : V) (t : Nat) : r.up v (t + 1) ∧ r.state v (t + 1) = (r.within v t (len r v t)).act (t + 1) ∨
    ¬ r.up v (t + 1) ∧ r.state v (t + 1) = r.within v t (len r v t) := by
  classical
  have e : r.within v t (len r v t) = (r.step v t).foldl (State.take (t + 1)) (r.state v t) := by unfold Run.within len; rw [List.take_length]
  rw [e]
  by_cases h : r.up v (t + 1)
  · exact Or.inl ⟨h, by rw [Run.state]; exact ite_eq_left h⟩
  · exact Or.inr ⟨h, by rw [Run.state]; exact ite_eq_right h⟩
theorem succ_view (v : V) (t : Nat) : SameView (r.within v t (len r v t)) (r.state v (t + 1)) := by
  rcases state_succ (r := r) v t with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exacts [act_view _ _, ⟨rfl, rfl, rfl, rfl⟩]

theorem fine (v : V) : ∀ t, Fine t (Calls r v) (r.state v t) ∧ ∀ i, Fine (t + 1) (Calls r v) (r.within v t i) := by
  have step : ∀ t, Fine t (Calls r v) (r.state v t) → ∀ i, Fine (t + 1) (Calls r v) (r.within v t i) := fun t h i => by
    induction i with
    | zero => exact h.mono (Nat.le_succ t) fun _ _ _ h => h
    | succ i ih =>
      rcases Nat.lt_or_ge i (len r v t) with hi | hi
      · obtain ⟨c, hc, -, e⟩ := within_succ hi
        rw [e]; exact (take_ok (Nat.lt_succ_self t) ih ⟨t, rfl, hc⟩).1
      · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ih
  intro t
  induction t with
  | zero =>
    have h : Fine 0 (Calls r v) (r.state v 0) := ⟨⟨Set.finite_singleton _, fun b hb a ha => by rw [Set.mem_singleton_iff.1 hb] at ha; exact le_bot_iff.1 ha, rfl, Or.inl rfl,
      fun p hp => absurd hp.symm (Option.some_ne_none p)⟩, fun b hb => ⟨le_rfl, Or.inl hb⟩, fun _ _ h => h.elim, le_rfl⟩
    exact ⟨h, step 0 h⟩
  | succ t ih =>
    have h := (ih.2 (len r v t)).view (succ_view v t)
    exact ⟨h, step _ h⟩

theorem later_within (v : V) (t : Nat) {i j : Nat} (h : i ≤ j) : Later t (r.within v t i) (r.within v t j) ∧
    ((∀ l, i ≤ l → l < j → (r.step v t)[l]? ≠ some .restart) → Hears t (r.within v t i) (r.within v t j)) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨.refl _ _, fun _ => .refl _ _⟩
  | succ j hij ih =>
    rcases Nat.lt_or_ge j (len r v t) with hj | hj
    · obtain ⟨c, hc, e', e⟩ := within_succ hj
      obtain ⟨-, h1, h2⟩ := take_ok (Nat.lt_succ_self t) ((fine v t).2 j) (c := c) ⟨t, rfl, hc⟩
      rw [e]
      exact ⟨ih.1.trans le_rfl h1, fun h => (ih.2 fun l a b => h l a (by omega)).trans le_rfl (h2 fun hc' => h j hij (Nat.lt_succ_self j) (hc' ▸ e'))⟩
    · rw [within_len (hj.trans (Nat.le_succ j)), ← within_len hj]
      exact ⟨ih.1, fun h => ih.2 fun l a b => h l a (by omega)⟩

/-- No restart in the steps after `t` up to `t'`. -/
def Stays (r : Run P) (v : V) (t t' : Nat) : Prop := ∀ τ, t < τ → τ ≤ t' → .restart ∉ r.calls v τ
theorem step_restart {v : V} {t : Nat} : .restart ∈ r.step v t ↔ .restart ∈ r.calls v (t + 1) := by
  unfold Run.step
  simp
theorem no_restart {v : V} {t l : Nat} (h : .restart ∉ r.calls v (t + 1)) : (r.step v t)[l]? ≠ some .restart :=
  fun h' => h (step_restart.1 (List.mem_of_getElem? h'))

theorem later_state (v : V) {t t' : Nat} (h : t ≤ t') : Later t (r.state v t) (r.state v t') ∧ (Stays r v t t' → Hears t (r.state v t) (r.state v t')) := by
  induction t', h using Nat.le_induction with
  | base => exact ⟨.refl _ _, fun _ => .refl _ _⟩
  | succ t' ht ih =>
    obtain ⟨h1, h2⟩ := later_within (r := r) v t' (Nat.zero_le (len r v t'))
    have e := succ_view (r := r) v t'
    exact ⟨ih.1.trans ht (h1.trans le_rfl (e.later t')), fun h => (ih.2 fun τ a b => h τ a (by omega)).trans ht
      ((h2 fun l _ _ => no_restart (h _ (by omega) le_rfl)).trans le_rfl (e.hears t'))⟩

/-! ### When a node takes part -/

/-- After a restart in this step. -/
theorem restarted {v : V} {t : Nat} : ∀ {i : Nat}, (∃ l < i, (r.step v t)[l]? = some .restart) → (r.within v t i).since = t + 1 := by
  intro i
  induction i with
  | zero => rintro ⟨l, h, _⟩; omega
  | succ i ihi =>
    rintro ⟨l, hl, hl'⟩
    rcases Nat.lt_or_ge i (len r v t) with hi | hi
    · obtain ⟨c, _, ec, e⟩ := within_succ hi
      rw [e]
      by_cases hc : c = .restart
      · subst hc; rfl
      · have hli : l < i := by
          rcases (Nat.lt_succ_iff.1 hl).eq_or_lt with rfl | h
          · rw [hl'] at ec; exact absurd (Option.some.inj ec).symm hc
          · exact h
        have s1 := (got_same (t + 1) (r.within v t i) hc).2.1
        rcases take_cases (t + 1) (r.within v t i) c with e | ⟨-, s, -, e⟩ <;> rw [e] <;> exact s1.trans (ihi ⟨l, hli, hl'⟩)
    · have : l < len r v t := (List.getElem?_eq_some_iff.1 hl').1
      rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]
      exact ihi ⟨l, by omega, hl'⟩
/-- Without one. -/
theorem same_since {v : V} {t : Nat} : ∀ {i : Nat}, (∀ l < i, (r.step v t)[l]? ≠ some .restart) → (r.within v t i).since = (r.state v t).since := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ihi =>
    intro h
    have ihi := ihi fun l hl => h l (by omega)
    rcases Nat.lt_or_ge i (len r v t) with hi | hi
    · obtain ⟨c, _, ec, e⟩ := within_succ hi
      rw [e]
      have hc : c ≠ .restart := by rintro rfl; exact h i (Nat.lt_succ_self i) ec
      have s1 := (got_same (t + 1) (r.within v t i) hc).2.1
      rcases take_cases (t + 1) (r.within v t i) c with e | ⟨-, s, -, e⟩ <;> rw [e] <;> exact s1.trans ihi
    · rw [within_len (hi.trans (Nat.le_succ i)), ← within_len hi]; exact ihi

/-- A node that is up knows since when. -/
theorem since_iff (h : r.Follows) {v : V} {τ : Nat} : ∀ {t : Nat}, τ ≤ t → r.up v t → ((r.state v t).since ≤ τ ↔ (∀ t', τ ≤ t' → t' ≤ t → r.up v t') ∧ Stays r v τ t) := by
  intro t
  induction t with
  | zero => exact fun h0 hu => iff_of_true (Nat.zero_le _) ⟨fun t' _ h => by rwa [Nat.le_zero.1 h], fun t' a b => by omega⟩
  | succ t ih =>
    intro ht hu
    rcases ht.eq_or_lt with rfl | ht
    · exact iff_of_true ((fine v (t + 1)).1.since) ⟨fun t' a b => by rwa [show t' = t + 1 by omega], fun t' a b => by omega⟩
    have e : (r.state v (t + 1)).since = (r.within v t (len r v t)).since := (succ_view v t).2.2.2
    by_cases hr : .restart ∈ r.calls v (t + 1)
    · refine iff_of_false (fun h' => ?_) fun h' => h'.2 (t + 1) (by omega) le_rfl hr
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 (step_restart.2 hr)
      have := restarted (r := r) (v := v) (t := t) (i := len r v t) ⟨l, (List.getElem?_eq_some_iff.1 hl).1, hl⟩
      omega
    · have same := same_since (r := r) (v := v) (t := t) (i := len r v t) fun l _ => no_restart hr
      have hu' : r.up v t := by
        by_contra hn
        rcases (h.sleeps v t hn).2 with ⟨-, h'⟩ | ⟨l, h'⟩
        · exact h' hu
        · exact hr (h' ▸ List.mem_cons_self)
      rw [e, same, ih (by omega) hu']
      refine and_congr ⟨fun h1 t' a b => ?_, fun h1 t' a b => h1 t' a (by omega)⟩ ⟨fun h1 t' a b => ?_, fun h1 t' a b => h1 t' a (by omega)⟩
      · rcases b.eq_or_lt with rfl | b
        · exact hu
        · exact h1 t' a (by omega)
      · rcases b.eq_or_lt with rfl | b
        · exact hr
        · exact h1 t' a (by omega)

end Consensus.Layers.TodayCalls
end
