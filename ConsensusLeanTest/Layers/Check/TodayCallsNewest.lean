module
public import ConsensusLeanTest.Layers.Check.TodayCalls
import ConsensusLeanTest.Layers.Framed.Glue
import Mathlib.Data.Set.Finite.Lattice

public section

/-! # The root of a node is the newest finalized block that it knows of

Not part of the design and not measured.

A node takes over the block that a new one finalized only if this is part of the justified block
that it goes by, and if some block above it is a place where the head may stop (`learn`). With few
offenders neither can fail:

* A chain that has left the height of a finalized block has left it with this block, so the block is
  on the chain (`final_below`).
* The pair that the node goes by is of this height or of a greater one, and so is a block of the
  greatest height that it has. So the finalized block is below both. -/

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed

variable {V B : Type} [PartialOrder B] [OrderBot B] {x : Text V B}

/-- **What is used of few offenders**: no chain leaves the height of a finalized block with another
one. -/
@[expose] def Undisputed (x : Text V B) : Prop := ∀ b b' h T T', x.record.final b = some (h, T) →
  Record.Passed (twoThirds V B) (x.record.leaving b') (h, T') → T = T'

/-- **What a node knows**, if it goes by the newest finalized block. -/
structure Newest (x : Text V B) (K : Known B) : Prop where
  sane : Sane x K
  newest : ∀ b ∈ K.chains, ∀ p, x.record.final b = some p → p.2 ≤ K.root

section Texts

variable (hx : x.Valid) (few : Undisputed x)
include hx few

/-- **A chain above the height of a finalized block contains it.** -/
theorem final_below {b c : B} {p : Nat × B} (hp : x.record.final b = some p)
    (hc : p.1 < x.record.height c) : p.2 ≤ c := by
  obtain ⟨T, h1, -, h2⟩ := hx.rules.leave c p.1 (hx.rules.finalize b p.1 p.2 hp).1 hc
  exact few b c p.1 p.2 T hp h2 ▸ h1

theorem final_height {b : B} {p : Nat × B} (hp : x.record.final b = some p) :
    x.record.height p.2 = p.1 := by
  obtain ⟨h1, h2, -, -, -⟩ := hx.rules.finalize b p.1 p.2 hp
  obtain ⟨T, -, h3, h4⟩ := hx.rules.leave b p.1 h1 h2
  exact few b b p.1 p.2 T hp h4 ▸ h3

/-- And so does a block that was justified at this height or at a greater one. -/
theorem final_justified {b c : B} {p q : Nat × B} (hp : x.record.final b = some p)
    (hq : x.justified c = some q) (hpq : p.1 ≤ q.1) : p.2 ≤ q.2 := by
  obtain ⟨-, h1, h2⟩ := hx.justifies c q.1 q.2 hq
  rcases hpq.lt_or_eq with h | h
  · exact final_below hx few hp (h.trans_eq h1.symm)
  · exact (few b c p.1 p.2 q.2 hp (by rw [h]; exact h2)).le

/-- **Finalized blocks are on one chain**, the higher one last. -/
theorem final_mono {b c : B} {p q : Nat × B} (hp : x.record.final b = some p)
    (hq : x.record.final c = some q) (hpq : p.1 ≤ q.1) : p.2 ≤ q.2 := by
  rcases hpq.lt_or_eq with h | h
  · exact final_below hx few hp (h.trans_eq (final_height hx few hq).symm)
  · refine (few b c p.1 p.2 q.2 hp ?_).le
    rw [h]
    exact (hx.rules.finalize c q.1 q.2 hq).2.2.2.1

/-- **It stays so with each block that a node takes.** Today a chain finalizes only what it has
justified (`later`). -/
theorem Newest.take (later : ∀ b p, x.record.final b = some p →
    ∃ q, x.justified b = some q ∧ p.1 ≤ q.1) {K : Known B} (h : Newest x K) {b : B}
    (hb : ∀ a < b, a ∈ K.chains) : Newest x (learn x K b) := by
  classical
  obtain ⟨sane, grows, chains⟩ := learn_ok x h.sane hb
  refine ⟨sane, ?_⟩
  -- it is enough to look at the new block
  suffices ∀ p, x.record.final b = some p → p.2 ≤ (learn x K b).root by
    intro c hc p hp
    rw [chains] at hc
    rcases hc with rfl | hc
    · exact this p hp
    · exact (h.newest c hc p hp).trans grows.2
  intro p hp
  by_contra hlt
  have hlt' : ¬ p.2 ≤ K.root := fun h' => hlt (h'.trans grows.2)
  have root : K.root < p.2 := by
    refine lt_of_le_not_ge ?_ hlt'
    rcases h.sane.root with e | ⟨a, ha, n, hn⟩
    · rw [e]; exact bot_le
    · rcases le_total n p.1 with h1 | h1
      · exact final_mono hx few hn hp h1
      · exact absurd (final_mono hx few hp hn h1) hlt'
  obtain ⟨q, hq, hpq⟩ := later b p hp
  refine hlt ?_
  unfold TodayCalls.learn
  simp only [hp]
  rw [ite_eq_left]
  refine ⟨root, ?_, ?_⟩
  · -- the pair that it goes by now is at least as high as `p`
    split
    · exact ⟨q, hq, final_justified hx few hp hq hpq⟩
    · next hno =>
      have : ∃ q', K.justified = some q' ∧ p.1 ≤ q'.1 := by
        by_contra hn
        push Not at hn
        exact hno ⟨q, hq, root.le.trans (final_justified hx few hp hq hpq), fun q' h1 =>
          Or.inl ((hn q' h1).trans_le hpq)⟩
      obtain ⟨q', h1, h2⟩ := this
      obtain ⟨a, -, h3⟩ := h.sane.pair q' h1
      exact ⟨q', h1, final_justified hx few hp h3 h2⟩
  · -- a block of the greatest height is above it
    obtain ⟨W, hW, hmax⟩ := (h.sane.finite.insert b).exists_maximalFor x.record.height _
      ⟨b, Or.inl rfl⟩
    replace hmax : ∀ c ∈ insert b K.chains, x.record.height c ≤ x.record.height W :=
      fun c hc => (le_total _ _).elim id (hmax hc)
    have hWp : p.2 ≤ W := final_below hx few hp
      ((hx.rules.finalize b p.1 p.2 hp).2.1.trans_le (hmax b (Or.inl rfl)))
    exact ⟨W, ⟨hW, root.le.trans hWp, Or.inl hmax⟩, hWp⟩

end Texts

/-! ## In a run of the nodes -/

section Runs

variable {P : Parts V B} {Q : Known B → Prop}

omit [OrderBot B] in
theorem known_confirm (n : State P) (t : Nat) : (n.confirm t).known = n.known := by
  unfold State.confirm
  split
  · rfl
  · split <;> rfl

omit [OrderBot B] in
theorem known_early (n : State P) (t : Nat) : (n.tryEarly t).known = n.known := by
  classical
  unfold State.tryEarly
  dsimp only
  split
  · exact known_confirm n t
  · exact known_confirm n t

omit [OrderBot B] in
theorem known_act (n : State P) (t : Nat) : (n.act t).known = n.known := by
  unfold State.act
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

variable (hQ : ∀ K b, Q K → (∀ a < b, a ∈ K.chains) → Q (learn P.text K b))
include hQ

/-- **What stays true with each block that a node takes, stays true with each call.** -/
theorem known_take {n : State P} (h : Q n.known) (t : Nat) (c : Call V B) :
    Q (n.take t c).known := by
  classical
  cases c with
  | restart => exact h
  | block b =>
    unfold State.take
    dsimp only
    split
    · exact h
    · next hr =>
      rw [known_early]
      refine hQ _ _ h ?_
      by_contra hb
      exact hr (Or.inr (Or.inl hb))
  | vote s x X =>
    unfold State.take
    dsimp only
    split <;> rw [known_early] <;> exact h

theorem known_foldl (t : Nat) (l : List (Call V B)) : ∀ {n : State P}, Q n.known →
    Q (l.foldl (State.take t) n).known := by
  induction l with
  | nil => exact id
  | cons c l ih => exact fun h => ih (known_take hQ h t c)

variable (h0 : Q ⟨{⊥}, ⊥, none⟩) (r : Run P)
include h0

theorem known_state (v : V) : ∀ t, Q (r.state v t).known
  | 0 => h0
  | t + 1 => by
    classical
    have h := known_foldl hQ (t + 1) (r.step v t) (known_state v t)
    unfold Run.state
    dsimp only
    split
    · rw [known_act]; exact h
    · exact h

theorem known_within (v : V) (t i : Nat) : Q (r.within v t i).known :=
  known_foldl hQ (t + 1) _ (known_state hQ h0 r v t)

theorem known_at (v : V) (t : Nat) : Q (r.at v t).known := by
  classical
  unfold Run.at Run.voting
  split
  · split
    · exact known_within hQ h0 r v _ _
    · exact known_state hQ h0 r v _
  · exact known_state hQ h0 r v t

end Runs

variable [Finite V] (hx : x.Valid)
  (few : 3 * {v | x.record.Offends v}.ncard < Nat.card V)
  (later : ∀ b p, x.record.final b = some p → ∃ q, x.justified b = some q ∧ p.1 ≤ q.1)
include hx few later

/-- **The root of a node is at or above every finalized block that it knows of**, at any time, also
between two calls, if fewer than a third of the validators offended. -/
theorem newest {P : Parts V B} (hP : P.text = x) (r : Run P) (v : V) (t : Nat) :
    (∀ b ∈ (r.knows v t).chains, ∀ p, x.record.final b = some p → p.2 ≤ (r.knows v t).root) ∧
      ∀ i, ∀ b ∈ (r.within v t i).known.chains, ∀ p, x.record.final b = some p →
        p.2 ≤ (r.within v t i).known.root := by
  subst hP
  have un : Undisputed P.text := undisputed hx.rules few
  have h0 : Newest P.text ⟨{⊥}, ⊥, none⟩ := by
    refine ⟨⟨Set.finite_singleton _, fun b hb a ha => ?_, rfl, Or.inl rfl, nofun⟩, ?_⟩
    · obtain rfl : b = ⊥ := hb
      exact le_bot_iff.1 ha
    · rintro b rfl p hp
      exact (hx.rules.finalize ⊥ p.1 p.2 hp).2.2.1
  have hQ := fun K b (h : Newest P.text K) hb => h.take hx un later (b := b) hb
  exact ⟨(known_at hQ h0 r v t).newest, fun i => (known_within hQ h0 r v t i).newest⟩

end Consensus.Layers.TodayCalls

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.TodayCalls.newest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.TodayCalls.newest
end
