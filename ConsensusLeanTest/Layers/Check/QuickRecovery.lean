module
public import ConsensusLeanTest.Layers.Check.QuickSlot
public import ConsensusLeanTest.Layers.Optimistic.Recovery
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Preorder.Finite

public section

/-! # A proof that the level with optimistic confirmation recovers

Not part of the design and not measured.

As in `Check/TodayRecovery`, a block is *firm* after a slot if a lock on it could be written
there. There is a third reason now: three quarters of the committee backed it in this slot. All
votes of good slots extend every earlier firm block above height `H` (`fol`). After the renewal each
good slot is a `Round`, and the claims follow. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

/-- The limits of all nodes. -/
abbrev lim {V B : Type} [PartialOrder B] (f : Record V B) (K : V → Nat → Known B) : V → Nat → Limits B := fun v t => (K v t).limits f

/-- What the level gives on every run with few others. -/
theorem given {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}
    (hr : Runs k c committee rank r f justified K honest q) (few : Today.FewOthers committee r) : Given k c committee rank (lim f K) r.domain q r := by
  let P₀ := goldilocks k c committee rank (lim f K) r.domain q
  set Φ := fun v t => (K v t).limits f
  set P := wide k c committee rank Φ r.domain q
  have hP : r.Follows P := wide_follows hr.chain
  have hk := hr.tied.knows
  have ht := hr.chain.tree
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  have down : ∀ w t (T T' : B), T ≤ T' → q.locked P₀ r w t T' → q.locked P₀ r w t T := fun w t T T' hT h => h.imp (fun ⟨h2, X, hX, h3⟩ => ⟨h2, X, hX, hT.trans h3⟩) fun ⟨h2, L, hL, h3⟩ => ⟨h2, L, hL, hT.trans h3⟩
  obtain ⟨l0, l1, l2, l3⟩ := lawAt hr.finality hr.tied hr.enough down hr.chain.stores
  -- a finalized block rests on what is older by one vote, since it was justified first
  have final : ∀ v s t, t ≤ 4 * s + 2 → ∀ b ∈ r.has v t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ u, ∃ i < s, ∃ X ∈ P.holds r u i, T ≤ X := by
    intro v s t hts b hb h T hF
    obtain ⟨u, hu, hv⟩ := honest_in (hr.finality.finalize b h T hF).2.2.2.2 hr.enough
    obtain ⟨t', h1, b', hq, hs⟩ := hr.finalizes v t b hb h T u hu hv
    obtain ⟨x, hx, hv'⟩ := honest_in hq hr.enough
    obtain ⟨t'', h2, w, h3⟩ := hs x hx hv'
    have : T = ⊥ ∨ Old (q.locked P₀ r) t' T := h3.elim (fun h3 => Or.inr ⟨t'', h2, w, h3⟩) fun h3 => (l1 w t'').imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, u', h5⟩ => ⟨i, by omega, u', down _ _ _ _ h3 h5⟩
    exact this.imp_right fun h2 => (quick_old h2).1 (by omega)
  have law : UntilVote Φ P r := by
    refine ⟨fun v s => ?_, fun v s t hts i hi C hC hu D hD hCD hlocks => ?_, fun v s t hts C hC hv => ?_⟩
    · rcases hr.tied.root v (4 * s + 2) with h0 | ⟨b, hb, h, hF⟩
      · exact Or.inl h0
      · exact final v s _ le_rfl b hb h _ hF
    · refine l2 v t i hi C hC (fun T hT => ?_) D hD hCD fun T hT hrT => ?_
      · obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
        exact one_down ht (hu u i hi X hX) le_rfl h1
      · obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
        exact hD X (hlocks u i hi X hX (hrT.trans h1)) T h1
    · refine l3 v t C hC fun T hT => ?_
      obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 hts
      exact h1.trans (hv u i hi X hX)
  have late : ∀ v s, ∀ t ≤ 4 * s + 2, ∀ i ≤ t, ∀ C, C ∈ r.has v i → r.Uncontested P s C → (∀ u, ∀ w ∈ q.all u s, OneChain C w.block) → (Φ v t).Fits C := by
    intro v s t hts i hi C hC hu hq
    have := l2 v t i hi C (Or.inl hC) (fun T hT => ?_) Set.univ (fun _ _ _ _ => trivial) trivial fun _ _ _ => trivial
    · rwa [inside_univ] at this
    · rcases (quick_old hT).2 hts with ⟨u, i, hi, X, hX, h1⟩ | ⟨w, L, hL, h1⟩
      · exact one_down ht (hu u i hi X hX) le_rfl h1
      · exact one_down ht (hq w L hL) le_rfl h1
  -- what a node knows at a write rules out no more than what it knows at full delays
  have atWrite : ∀ v s d, d = 1 ∨ d = 2 → ∀ w ∈ q v (s + 1) d, ∀ C, C ∈ r.has v (4 * (s + 1)) → (∀ T, Old (q.locked P₀ r) (4 * (s + 1) + d) T → OneChain C T) → w.limits.Fits C := by
    intro v s d hd w hw C hC one
    obtain ⟨N, hN, e, -⟩ := hr.moments v (s + 1) d hd w hw
    have signed : ∀ b ∈ N.chains, ∀ e T, Record.Passed (twoThirds V B) (f.leaving b) (e, T) → T = ⊥ ∨ Old (q.locked P₀ r) (4 * (s + 1) + d) T := fun b hb e T => l0 v _ b e T (hN.blocks.2 hb)
    have := fitsKnown hr.finality hr.tied.grows hr.tied.justifies ((hk.finite v _).subset hN.blocks.2) hN.below (hN.root.elim Or.inl fun ⟨b, hb, h, hF⟩ => signed b hb h _ (hr.finality.finalize b h _ hF).2.2.2.1)
      hN.pair signed (hN.blocks.1 hC) one (D := Set.univ) trivial fun _ _ _ => trivial
    rw [inside_univ] at this
    exact e ▸ this
  refine ⟨hP, hr.quick, few, (domains V B P r hP hk).1, hk, hf, law, late, fun v s w hw C hC hu hq => ?_, fun v s w hw C hC hu => ?_, fun v s w hw x hx => ?_⟩
  · refine atWrite v s 2 (Or.inr rfl) w hw C hC fun T hT => ?_
    rcases (quick_old hT).2 le_rfl with ⟨u, i, hi, X, hX, h1⟩ | ⟨u, w', hw', h1⟩
    · exact one_down ht (hu u i hi X hX) le_rfl h1
    · exact one_down ht (hq u w' hw') le_rfl h1
  · refine atWrite v s 1 (Or.inl rfl) w hw C hC fun T hT => ?_
    obtain ⟨u, i, hi, X, hX, h1⟩ := (quick_old hT).1 le_rfl
    exact one_down ht (hu u i hi X hX) le_rfl h1
  · obtain ⟨d, hd, hw⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ q v (s + 1) d := (List.mem_append.1 hw).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
    obtain ⟨N, hN, -, e⟩ := hr.moments v (s + 1) d hd w hw
    rw [e] at hx
    exact hr.chain.stores v _ _ (by omega) (hN.blocks.2 hx.2.1)

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {rank : B → Nat}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

/-! ## Firm blocks -/

/-- A lock on `X` could be written at the count of slot `j`. -/
@[expose] def Written (k : Nat) (committee : Nat → Set V) (r : Run V B) (j : Nat) (X : B) : Prop := ∃ u R, r.result u j = some R ∧ X ≤ R ∧
  ((committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X).ncard ∨ ∀ i ≤ j, j < i + k → r.Found i X)
theorem Written.found {j : Nat} {X : B} (h : Written k committee r j X) : r.Found j X := let ⟨u, R, h1, h2, _⟩ := h; ⟨u, R, h1, h2⟩
theorem Written.down {j : Nat} {X Y : B} (hXY : X ≤ Y) (h : Written k committee r j Y) : Written k committee r j X := by
  obtain ⟨u, R, h1, h2, h3⟩ := h
  refine ⟨u, R, h1, hXY.trans h2, h3.imp (fun h => h.trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))))
    fun h i a b => let ⟨u, R, h4, h5⟩ := h i a b; ⟨u, R, h4, hXY.trans h5⟩⟩
  exact fun x ⟨⟨Z, hZ, hz⟩, ho⟩ => ⟨⟨Z, hZ, hXY.trans hz⟩, ho⟩

/-- A lock on `X` could be written after slot `j`, or in it. -/
@[expose] def Firm (k : Nat) (committee : Nat → Set V) (r : Run V B) (q : Quick V B) (j : Nat) (X : B) : Prop := Written k committee r j X ∨ Quickly q j X
/-- Before time `t` a node could sign for `X`, since it was firm. -/
@[expose] def Rest (k : Nat) (committee : Nat → Set V) (r : Run V B) (q : Quick V B) (t : Nat) (X : B) : Prop :=
  ∃ j, Written k committee r j X ∧ 4 * j + 6 < t ∨ Quickly q j X ∧ 4 * j + 1 < t

theorem quickly_down {j : Nat} {X Y : B} (h : X ≤ Y) : Quickly q j Y → Quickly q j X := fun ⟨v, w, hw, h1⟩ => ⟨v, w, hw, h.trans h1⟩
theorem Firm.down {j : Nat} {X Y : B} (h : X ≤ Y) (hY : Firm k committee r q j Y) : Firm k committee r q j X := hY.imp (Written.down h) (quickly_down h)
theorem Firm.solid {P : Parts V B} {j : Nat} {X : B} (h : Firm k committee r q j X) : Carried P q r j X ∨ r.Found j X := h.elim (fun h => Or.inr h.found) fun h => Or.inl (Or.inr h)
theorem Rest.down {t : Nat} {X Y : B} (h : X ≤ Y) : Rest k committee r q t Y → Rest k committee r q t X := fun ⟨j, h1⟩ => ⟨j, h1.imp (And.imp_left (Written.down h)) (And.imp_left (quickly_down h))⟩
theorem Rest.mono {t t' : Nat} {X : B} (h : t ≤ t') : Rest k committee r q t X → Rest k committee r q t' X := fun ⟨j, h1⟩ => ⟨j, h1.imp (And.imp_right fun h2 => by omega) (And.imp_right fun h2 => by omega)⟩

/-- Every older lock was written not long ago. -/
theorem stock_firm {Φ : V → Nat → Limits B} {v t} {L : Lock B} (hL : L ∈ (Quick.stock (Today.locks count committee k c) Φ (addsUp k c) q twoProposals r v t).older) : t < L.last ∧ ∃ j < t, t < j + k ∧ Firm k committee r q j L.block := by
  obtain ⟨h0, j, h1, ⟨w, hw, h2, Hs, h3⟩ | ⟨Hs, N, hN, h2, h3, h4⟩⟩ := (stock_own t).1 L hL
  · have := FastLocks.addsUpWithin B k c j Hs
    exact ⟨h0, j, h1, by omega, Or.inr ⟨v, w, hw, h2⟩⟩
  · rcases hN with ⟨-, h5, h6⟩ | ⟨-, -, h6, h7⟩
    · obtain ⟨R, hR, hM⟩ := h5.2 j le_rfl (by omega)
      exact ⟨h0, j, h1, by omega, Or.inl (Written.down h2 ⟨v, R, hR, hM, Or.inr fun i a b => let ⟨R, hR, hM⟩ := h5.2 i a b; ⟨v, R, hR, hM⟩⟩)⟩
    · obtain ⟨⟨R, hR, hM⟩, h8⟩ := h7.1.1
      have := FastLocks.addsUpWithin B k c j Hs
      exact ⟨h0, j, h1, by omega, Or.inl (Written.down h2 ⟨v, R, hR, hM, Or.inl h8⟩)⟩

theorem locked_rest {w t} {X : B} (h : q.locked (goldilocks k c committee rank (lim f K) r.domain q) r w t X) : Rest k committee r q (t + 1) X := by
  rcases h with ⟨h2, _, ⟨L, (hL | hL) | hL, rfl⟩, h3⟩ | ⟨h2, x, hx, h3⟩
  · obtain ⟨-, j, hj, -, h | h⟩ := stock_firm hL
    · exact ⟨j, Or.inl ⟨h.down h3, by omega⟩⟩
    · exact ⟨j, Or.inr ⟨quickly_down h3 h, by omega⟩⟩
  · obtain ⟨x, hx, h, -⟩ := (stock_own _).2 L hL
    exact ⟨_, Or.inr ⟨⟨w, x, hx, h3.trans h⟩, by omega⟩⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact ⟨_, Or.inr ⟨⟨w, x, hx, h3⟩, by omega⟩⟩

/-- All votes of slot `s` extend the firm blocks above height `H` of earlier slots. -/
@[expose] def Fol (k c H : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B) (K : V → Nat → Known B) (q : Quick V B) (s : Nat) : Prop :=
  ∀ j < s, ∀ X, H < f.height X → Firm k committee r q j X → (r.outcome (wide k c committee rank (lim f K) r.domain q)).AllVoteFor s X

/-- What is given. -/
structure Setting (k c g H : Nat) (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B) : Prop where
  runs : Runs k c committee rank r f justified K honest q
  given : Given k c committee rank (lim f K) r.domain q r
  few : 3 * {v | f.Offends v}.ncard < Nat.card V
  stayed : ∀ s, (∀ i, g ≤ i → i < s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) → ∀ v ∈ r.up s 4, ∀ i, g ≤ i → i < s → v ∈ r.up i 5
  old : ∀ v, ∀ b ∈ r.has v (4 * g + 2), f.height b ≤ H

/-- What node `v` knows of finality at some moment up to time `t`. -/
structure Knowing (f : Record V B) (justified : B → Option (Nat × B)) (r : Run V B) (M : Known B) (v : V) (t : Nat) : Prop where
  sub : M.chains ⊆ r.has v t
  below : ∀ b ∈ M.chains, ∀ a ≤ b, a ∈ M.chains
  root : M.root = ⊥ ∨ ∃ b ∈ M.chains, ∃ h, f.final b = some (h, M.root)
  pair : ∀ p, M.justified = some p → ∃ b ∈ M.chains, justified b = some p

namespace Setting
variable (S : Setting k c g H committee rank r f justified K honest q)
include S

theorem knowing (v : V) (t : Nat) : Knowing f justified r (K v t) v t := by
  have h := S.runs.tied
  have same := h.same v t
  exact ⟨same.le, fun b hb a ha => same ▸ h.knows.below v t b (same ▸ hb) a ha, (h.root v t).imp id fun ⟨b, hb, h⟩ => ⟨b, same ▸ hb, h⟩, fun p hp => let ⟨b, hb, h⟩ := h.pair v t p hp; ⟨b, same ▸ hb, h⟩⟩

theorem turn {i} (h : (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) : Turn k c committee rank (lim f K) r.domain q r i := { S.given with good := h.1, arrive := h.2 }

/-! ## What finality rests on -/

theorem root_rest : ∀ t w, (K w t).root = ⊥ ∨ ∃ t' < t, Rest k committee r q t' (K w t).root := by
  have key : ∀ t, (∀ t' < t, ∀ w, (K w t').root = ⊥ ∨ ∃ t'' < t', Rest k committee r q t'' (K w t').root) → ∀ w, ∀ b ∈ r.has w t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ t' < t, Rest k committee r q t' T := by
    intro t ih w b hb h T hF
    obtain ⟨u, hu, hv⟩ := honest_in (S.runs.finality.finalize b h T hF).2.2.2.2 S.runs.enough
    obtain ⟨t', h1, b', hq, hs⟩ := S.runs.finalizes w t b hb h T u hu hv
    obtain ⟨x, hx, hv'⟩ := honest_in hq S.runs.enough
    obtain ⟨t'', h2, y, h3 | h3⟩ := hs x hx hv'
    · exact Or.inr ⟨t'' + 1, by omega, locked_rest h3⟩
    · exact (ih t'' (by omega) y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => ⟨i, by omega, h5.down h3⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro w
  rcases S.runs.tied.root w t with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl h0
  · exact key t ih w b hb e _ he
theorem final_rest {t w b h T} (hb : b ∈ r.has w t) (hF : f.final b = some (h, T)) : T = ⊥ ∨ ∃ t' < t, Rest k committee r q t' T := by
  obtain ⟨u, hu, hv⟩ := honest_in (S.runs.finality.finalize b h T hF).2.2.2.2 S.runs.enough
  obtain ⟨t', h1, b', hq, hs⟩ := S.runs.finalizes w t b hb h T u hu hv
  obtain ⟨x, hx, hv'⟩ := honest_in hq S.runs.enough
  obtain ⟨t'', h2, y, h3 | h3⟩ := hs x hx hv'
  · exact Or.inr ⟨t'' + 1, by omega, locked_rest h3⟩
  · exact (S.root_rest t'' y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => ⟨i, by omega, h5.down h3⟩
theorem passed_rest {t w b h T} (hb : b ∈ r.has w t) (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) : T = ⊥ ∨ Rest k committee r q t T := by
  obtain ⟨u, hu, hv⟩ := honest_in hq S.runs.enough
  obtain ⟨t', h2, y, h3 | h3⟩ := S.runs.tied.signed w t b hb h T u hu hv
  · exact Or.inr ((locked_rest h3).mono (by omega))
  · exact (S.root_rest t' y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => (h5.down h3).mono (by omega)

/-- A finalized block is on every chain that has left its height. -/
theorem final_on {b h F d} (hb : f.final b = some (h, F)) (hd : h < f.height d) : F ≤ d ∧ f.height F = h := by
  have hf := S.runs.finality
  obtain ⟨h3, h4, h5, -, h6⟩ := hf.finalize b h F hb
  obtain ⟨T, hT, hhT, hq⟩ := hf.leave d h h3 hd
  suffices e : F = T from e ▸ ⟨hT, hhT⟩
  by_contra hne
  have h7 := Set.ncard_union_add_ncard_inter {x | (x, h, F) ∈ f.finalizing b} {x | (x, h, T) ∈ f.leaving d}
  have h8 := Set.ncard_le_ncard (s := {x | (x, h, F) ∈ f.finalizing b} ∩ {x | (x, h, T) ∈ f.leaving d}) (t := {v | f.Offends v})
    (fun x hx => ⟨b, d, h, _, T, hne, hx.1, hx.2⟩) (Set.toFinite _)
  have h9 := Set.ncard_le_ncard (Set.subset_univ ({x | (x, h, F) ∈ f.finalizing b} ∪ {x | (x, h, T) ∈ f.leaving d})) (Set.toFinite _)
  rw [Set.ncard_univ] at h9
  have := S.few
  unfold Record.Passed twoThirds at h6 hq
  omega

/-! ## Age -/

/-- Who confirmed a block early has it. -/
theorem quick_has {j X} (h : Quickly q j X) : ∃ u, X ∈ r.has u (4 * j + 2) := by
  have G := S.given
  obtain ⟨n, rfl⟩ := G.start h
  obtain ⟨u, w, hw, h⟩ := h
  have h3 := (quick_allowed G.rule w hw).2
  obtain ⟨x, Y, hY, hLY⟩ : (backers w.votes w.block).Nonempty := by
    by_contra hn
    unfold ThreeQuarters at h3
    rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.empty_inter] at h3
    have h4 : 3 * (committee (n + 1)).ncard ≤ 4 * (∅ : Set V).ncard := h3
    have := G.few (n + 1)
    rw [Set.ncard_empty] at h4
    omega
  exact ⟨u, G.knows.below u _ Y (G.blocks u n w hw _ hY) X (h.trans hLY)⟩

/-- **A block above height `H` is firm only from slot `g` on**, because some node has it then. -/
theorem age {j X} (hX : H < f.height X) (h : Firm k committee r q j X) : g ≤ j := by
  by_contra hg
  obtain ⟨u, hu⟩ : ∃ u, X ∈ r.has u (4 * j + 2) := h.elim (fun h => let ⟨u, _, hR, hXR⟩ := h.found; ⟨u, found_has S.given.counts S.given.chain S.given.knows hR hXR⟩) S.quick_has
  have := S.old u X (S.given.chain.stores u _ _ (by omega) hu)
  omega

/-! ## One good slot -/

section
variable {i : Nat} (T : Turn k c committee rank (lim f K) r.domain q r i) (hF : Fol k c H committee rank r f K q i)
include T hF

theorem rest_car {t X} (ht : t ≤ 4 * (i + 1) + 1) (hX : H < f.height X) (h : Rest k committee r q t X) : Carried (wide k c committee rank (lim f K) r.domain q) q r i X := by
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact Or.inl (hF j (by omega) X hX (Or.inl h1))
  · rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl (hF j h X hX (Or.inr h1))
    · obtain rfl : j = i := by omega
      exact Or.inr h1

/-- A root is carried, or it is so low that every chain above height `H` has it. -/
theorem root_at {M : Known B} {w t} (A : Knowing f justified r M w t) (ht : t ≤ 4 * (i + 1) + 2) : Carried (wide k c committee rank (lim f K) r.domain q) q r i M.root ∨ f.height M.root ≤ H ∧ ∀ C, H < f.height C → M.root ≤ C := by
  rcases A.root with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl (Or.inl (h0 ▸ fun _ _ => bot_le))
  obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b e _ he
  have h6 := (S.final_on he h4).2
  rcases Nat.lt_or_ge H e with h | h
  · rcases S.final_rest (A.sub hb) he with h0 | ⟨t', h7, h8⟩
    · exact Or.inl (Or.inl (h0 ▸ fun _ _ => bot_le))
    · exact Or.inl (S.rest_car T hF (by omega) (h6 ▸ h) h8)
  · exact Or.inr ⟨h6 ▸ h, fun C hC => (S.final_on he (by omega)).1⟩
theorem root_cases {w t} (ht : t ≤ 4 * (i + 1) + 2) : Carried (wide k c committee rank (lim f K) r.domain q) q r i (K w t).root ∨ f.height (K w t).root ≤ H ∧ ∀ C, H < f.height C → (K w t).root ≤ C := S.root_at T hF (S.knowing w t) ht
theorem root_one {w t C} (ht : t ≤ 4 * (i + 1) + 2) (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X) : OneChain C (K w t).root :=
  (S.root_cases T hF ht).elim (h1 _) fun h => Or.inr (h.2 C hC)

/-- A block above height `H` that is carried, a node has in time. -/
theorem in_time {v C} (hv : v ∈ r.up i 2) (hC : H < f.height C) (h1 : Carried (wide k c committee rank (lim f K) r.domain q) q r i C) : ∃ W ∈ r.has v (4 * i + 2), C ≤ W := by
  rcases S.root_one T hF (w := v) (t := 4 * i + 2) (by omega) hC (fun X hX => T.carried_one h1 hX) with h | h
  · refine ⟨_, ?_, h⟩
    rcases S.runs.tied.root v (4 * i + 2) with h2 | ⟨b, h2, e, h3⟩
    · rw [h2]; exact S.runs.tied.genesis v _
    · exact S.given.knows.below v _ b h2 _ (S.runs.finality.finalize b e _ h3).2.2.1
  · exact ⟨C, T.there h1 hv h, le_rfl⟩

/-- **Finality does not rule out** a block above height `H` that is on one chain with all that is carried, also among the blocks of
`D` only, if `C` is one of them and so is all that is carried. -/
theorem fits_at {M : Known B} {v t C} {D : Set B} (A : Knowing f justified r M v t) (ht : t ≤ 4 * (i + 1) + 1) (hk : C ∈ M.chains) (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → Carried (wide k c committee rank (lim f K) r.domain q) q r i T → T ∈ D) : ((M.limits f).inside D).Fits C := by
  have h := S.runs.tied
  have hf := S.runs.finality
  have hro : OneChain C M.root := (S.root_at T hF A (by omega)).elim (h1 _) fun h => Or.inr (h.2 C hC)
  suffices h : M.root ≤ C → ∃ W ∈ (M.limits f).stop, W ∈ D ∧ C ≤ W from
    hro.symm.imp (fun hr => ⟨hr, let ⟨W, h1, h2, h3⟩ := h hr; ⟨W, ⟨h1, fun _ => h2⟩, h3⟩⟩) id
  intro hr
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ f.height ((h.knows.finite v t).subset A.sub) ⟨_, hk⟩
  -- a passed block as high as `C` is above it, and in `D`
  have up : ∀ {b T}, b ∈ M.chains → f.height C ≤ f.height T → Record.Passed (twoThirds V B) (f.leaving b) (f.height T, T) → ¬ T ≤ C → T ∈ D ∧ C ≤ T := by
    intro b Y hb hh hq hn
    have a : Carried (wide k c committee rank (lim f K) r.domain q) q r i Y := (S.passed_rest (A.sub hb) hq).elim (fun e => absurd (e.le.trans bot_le) hn) (S.rest_car T hF ht (by omega))
    exact ⟨hall _ (by omega) a, (h1 _ a).resolve_right hn⟩
  -- such a block is a place to stop, or the justified one is
  have stop : ∀ T ∈ M.chains, C ≤ T → T ∈ D → f.height d ≤ f.height T + 1 → ∃ W ∈ (M.limits f).stop, W ∈ D ∧ C ≤ W := by
    intro T hT hCT hTD hh
    have all : ∀ c' ∈ M.chains, f.height c' ≤ f.height T + 1 := fun c' hc' => (hmax c' hc').trans hh
    by_cases hJ : ∀ J, M.justified = some (f.height T, J) → J ≤ T
    · exact ⟨T, ⟨hT, hr.trans hCT, Or.inr ⟨all, hJ⟩⟩, hTD, hCT⟩
    · push Not at hJ
      obtain ⟨J, hJ, hn⟩ := hJ
      obtain ⟨b, hb, hbJ⟩ := A.pair _ hJ
      obtain ⟨hJb, hhJ, hq⟩ := h.justifies b _ J hbJ
      have := h.grows _ _ hCT
      obtain ⟨hJD, hCJ⟩ := up hb (by omega) (hhJ ▸ hq) fun h3 => hn (h3.trans hCT)
      refine ⟨J, ⟨A.below b hb J hJb, hr.trans hCJ, Or.inr ⟨fun c' hc' => hhJ ▸ all c' hc', fun J' hJ' => ?_⟩⟩, hJD, hCJ⟩
      rw [hhJ, hJ] at hJ'
      exact (Prod.mk.inj (Option.some.inj hJ')).2.ge
  by_cases hh : f.height d ≤ f.height C + 1
  · exact stop C hk le_rfl hD hh
  · -- the block with which the highest chain left the height before
    obtain ⟨T, hT, hhT, hq⟩ := hf.leave d (f.height d - 1) (by omega) (by omega)
    obtain ⟨hTD, hCT⟩ := up hd (by omega) (hhT.symm ▸ hq) fun h3 => by have := h.grows _ _ h3; omega
    exact stop T (A.below d hd T hT) hCT hTD (by omega)
theorem fits {v t C} {D : Set B} (ht : t ≤ 4 * (i + 1) + 1) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → Carried (wide k c committee rank (lim f K) r.domain q) q r i T → T ∈ D) : (((K v t).limits f).inside D).Fits C :=
  S.fits_at T hF (S.knowing v t) ht ((S.runs.tied.same v t).symm ▸ hk) hC h1 hD hall
theorem fits_all {v t C} (ht : t ≤ 4 * (i + 1) + 1) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X) : ((K v t).limits f).Fits C := by
  have := S.fits T hF ht hk hC h1 (D := Set.univ) trivial fun _ _ _ => trivial
  rwa [inside_univ] at this

/-- **A voter can go to** a block above height `H` that it has in time. -/
theorem goes {v C} (hv : v ∈ r.up i 2) (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X) (hW : InTime r v i C) : Goes (lim f K) r.domain v i C := by
  have inD : ∀ {C}, InTime r v i C → C ∈ r.domain v i := fun ⟨W, hW, hCW⟩ => S.given.domain.below v i W (S.given.domain.frozen v i hW) _ hCW
  exact S.fits T hF (by omega) (inD hW).1 hC h1 (inD hW) fun T' hT hTa => inD (let ⟨W, hW, h⟩ := S.in_time T hF hv hT hTa; ⟨W, S.given.chain.stores v _ _ (by omega) hW, h⟩)
theorem clear {C} (hC : H < f.height C) (h1 : ∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r i X → OneChain C X) : Clear (lim f K) r.domain (wide k c committee rank (lim f K) r.domain q) r (i + 1) C := by
  refine ⟨fun v => S.root_one T hF le_rfl hC h1, fun v i' e hv => ?_⟩
  obtain rfl : i' = i := by omega
  exact ⟨fun d hd hX => S.fits_all T hF (by omega) hX hC h1, fun _ hW => S.goes T hF (S.given.chain.before _ 2 4 (by omega) hv) hC h1 hW⟩
end

/-! ## Locks against a firm block are given up -/

/-- Half of the committee opposes a block against `X`, if three quarters backed `X` and the node has their votes. -/
theorem give_quick {j v X t} (T : Turn k c committee rank (lim f K) r.domain q r j) (hX : Quickly q j X) (hv : v ∈ r.up j 3) {L : Look V B} (ht : 4 * j + 3 ≤ t) (hr : (K v t).root ≤ X) (h1 : (r.look v j 3 t).resolved ⊆ L.resolved) (h2 : r.seen v j 3 ⊆ L.all) (M : Lock B) :
    OneChain X (givingUp count committee j L M).block := by
  have hh := T.quick_heavy hX hv ht hr h1 h2
  change OneChain X (highestUpTo _ M.block)
  unfold highestUpTo
  split
  swap; · exact Or.inr bot_le
  rename_i hex
  obtain ⟨-, hz⟩ := hex.choose_spec.1
  by_contra hn
  have hsub : (votedTwice L.all ∪ support L.resolved L.all X) ∩ committee j ⊆ opponents L hex.choose ∩ committee j := by
    rintro x ⟨h3 | ⟨⟨Y, hY, hXY⟩, -⟩, hx⟩
    · exact ⟨Or.inr h3, hx⟩
    · exact ⟨Or.inl ⟨Y, hY, fun h => hn (h.elim (fun h => Or.inl (hXY.trans h)) fun h => S.given.chain.tree _ _ _ hXY h)⟩, hx⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hz : 2 * (opponents L hex.choose ∩ committee j).ncard < (committee j).ncard := hz
  have hh : 3 * (committee j).ncard ≤ 4 * ((votedTwice L.all ∪ support L.resolved L.all X) ∩ committee j).ncard := hh
  omega

/-- The same if half of the committee supported `X` at the node that found it. -/
theorem give_half {j u v X} (T : Turn k c committee rank (lim f K) r.domain q r j) (hu : u ∈ r.awake j) (hv : v ∈ r.up j 5) (hr : (K v (4 * j + 5)).root ≤ X)
    (hh : (committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X).ncard) (M : Lock B) :
    OneChain X (givingUp count committee j (r.used twoProposals v j) M).block := by
  have G := S.given
  change OneChain X (highestUpTo _ M.block)
  unfold highestUpTo
  split
  swap; · exact Or.inr bot_le
  rename_i hex
  obtain ⟨-, hz⟩ := hex.choose_spec.1
  set Z := hex.choose
  by_contra hn
  obtain ⟨b1, b2⟩ := T.good.relay 2 le_rfl (by omega) u (G.chain.before j 2 6 (by omega) hu) v (G.chain.before j 3 5 (by omega) hv) (by omega)
  have hrt : (K v (4 * j + 3)).root ≤ X := (G.chain.climbs v (4 * j + 3) (4 * j + 5) (by omega)).trans hr
  have hsub : support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X ⊆ opponents (r.used twoProposals v j) Z ∩ committee j := by
    rintro x ⟨⟨Y, hY, hXY⟩, -⟩
    refine ⟨?_, G.rule.members j (G.chain.genuine u j 2 x Y hY.1).1⟩
    rcases b1 x Y hY.1 with h | ⟨Y1, Y2, h1, h2, h3⟩
    · refine Or.inl ⟨Y, ⟨Or.inl ⟨h, b2 Y hY.2.1 (hrt.trans hXY), (G.chain.roots v _).le.trans (hr.trans hXY)⟩, hv⟩, fun h => hn ?_⟩
      exact h.elim (fun h => Or.inl (hXY.trans h)) fun h => G.chain.tree _ _ _ hXY h
    · exact Or.inr ⟨Y1, Y2, ⟨Or.inl h1, hv⟩, ⟨Or.inl h2, hv⟩, h3⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hz : 2 * (opponents (r.used twoProposals v j) Z ∩ committee j).ncard < (committee j).ncard := hz
  omega

/-- So is the lock that the node moves, wherever it was. -/
theorem moved_one {v j X} {L : Look V B} {M : Lock B} (hro : OneChain X (K v L.time).root) (h : (K v L.time).root ≤ X → OneChain X (givingUp count committee j L M).block) : OneChain X ((((Today.locks count committee k c).within (lim f K))).moves v j L M).block := by
  have ht := S.given.chain.tree
  rcases highestUpTo_stays (stays := fun C => C ∈ ((K v L.time).limits f).cross ∧ C ≤ ((Today.locks count committee k c).moves v j L M).block ∨
    C ≤ ((K v L.time).limits f).root) (Or.inr bot_le) M.block with ⟨h1, h2⟩ | h2
  · rcases hro with h3 | h3
    · exact Or.inl (h3.trans h1.1)
    · exact one_down ht (h h3) le_rfl h2
  · exact one_down ht hro le_rfl h2

/-- An older lock at a vote is one from before, moved. -/
theorem after_voted {v s} {St : Stock B} {L : Lock B} (hv : v ∈ r.up s 5) (hL : L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v s St).older) : ∃ M, L = (((Today.locks count committee k c).within (lim f K))).moves v s (r.used twoProposals v s) M ∧ ∃ N ∈ St.older, M.block ≤ N.block ∧ M.last = N.last := by
  classical
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).older at hL
  rw [ite_eq_left hv] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  exact ⟨M, rfl, writes_older M hM⟩

/-- Where an older lock after the count comes from. -/
theorem succ_from {v s} {L : Lock B} (hL : L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v (s + 1)).older) : (∃ M ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v s)).older, L.block ≤ M.block) ∨ Quickly q s L.block ∨ r.Found s L.block := by
  obtain ⟨k1, k2, -⟩ := kept_from (k := k) (c := c) (committee := committee) (Φ := lim f K) (q := q) (r := r) (v := v) (s := s)
  obtain ⟨hl, (hL | hL) | ⟨N, hN, h1, h2⟩⟩ := stock_succ.1 L hL
  · obtain ⟨M, hM, h1, -⟩ := k1 L hL
    obtain ⟨N, hN, h3, -⟩ := writes_older M hM
    exact Or.inl ⟨N, hN, h1.trans h3⟩
  · obtain ⟨M, hM, h1, -⟩ := k2 L hL
    obtain ⟨N, hN, h3, -⟩ := count_recent M hM
    obtain ⟨w, hw, h5, -⟩ := (stock_own s).2 N hN
    exact Or.inr (Or.inl ⟨v, w, hw, (h1.trans h3).trans h5⟩)
  · obtain ⟨R, hR, h3⟩ := (Today.today_sound (Φ := lim f K)).rests _ _ _ N hN (by omega)
    exact Or.inr (Or.inr ⟨v, R, hR, (h1.trans (highestUpTo_le _ _)).trans h3⟩)

/-- A firm block above height `H` is carried or found in each later slot. -/
theorem firm_solid {j i X} (hji : j ≤ i) (hX : H < f.height X) (hf : Firm k committee r q j X) (hF : Fol k c H committee rank r f K q i) : Carried (wide k c committee rank (lim f K) r.domain q) q r i X ∨ r.Found i X := by
  rcases hji.eq_or_lt with rfl | h
  · exact hf.solid
  · exact Or.inl (Or.inl (hF j h X hX hf))
theorem solid_one {i X} (T : Turn k c committee rank (lim f K) r.domain q r i) (hX : Carried (wide k c committee rank (lim f K) r.domain q) q r i X ∨ r.Found i X) : ∀ Y, Carried (wide k c committee rank (lim f K) r.domain q) q r i Y → OneChain X Y := fun _ hY => hX.elim (fun h => T.carried_one h hY) fun h => T.found_carried h hY
/-- Such blocks of one slot are on one chain, if one is above height `H`. -/
theorem both_one {i X Y} (T : Turn k c committee rank (lim f K) r.domain q r i) (hF : Fol k c H committee rank r f K q i) (hh : H < f.height X) (hX : Carried (wide k c committee rank (lim f K) r.domain q) q r i X ∨ r.Found i X) (hY : Carried (wide k c committee rank (lim f K) r.domain q) q r i Y ∨ r.Found i Y) : OneChain X Y :=
  T.solid_one (fun _ => S.root_one T hF (by omega) hh (S.solid_one T hX)) hX hY

/-- **No lock is against a firm block above height `H`** once a node has voted after it. -/
theorem lock_one {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r q j X) (hs : ∀ i, g ≤ i → i ≤ t → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i)
    (hF : ∀ i, g ≤ i → i ≤ t → Fol k c H committee rank r f K q i) (aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.up i 5) : ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v t)).older, OneChain X L.block := by
  have hg := S.age hX hf
  have ht := S.given.chain.tree
  -- if the node gives up locks against `X` at its vote after slot `j`, it has none later
  have go : (∀ M : Lock B, OneChain X ((((Today.locks count committee k c).within (lim f K))).moves v j (r.used twoProposals v j) M).block) → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v t)).older, OneChain X L.block := by
    intro h0
    suffices key : ∀ m, j ≤ m → m ≤ t → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v m ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v m)).older, OneChain X L.block from key t hjt le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _ L hL
      obtain ⟨M, rfl, -⟩ := S.after_voted (aw j hg hjt) hL
      exact h0 M
    | succ m hm ih =>
      intro hmt L hL
      obtain ⟨M, hM, h1, -⟩ := after_older L hL
      refine one_down ht (?_ : OneChain X M.block) le_rfl h1
      have T := S.turn (hs m (by omega) (by omega))
      have one := fun Y => S.both_one (Y := Y) T (hF m (by omega) (by omega)) hX (S.firm_solid hm hX hf (hF m (by omega) (by omega)))
      rcases S.succ_from hM with ⟨N, hN, h2⟩ | h2 | h2
      · exact one_down ht (ih (by omega) N hN) le_rfl h2
      · exact one _ (Or.inl (Or.inr h2))
      · exact one _ (Or.inr h2)
  have T := S.turn (hs j hg hjt)
  have hv := aw j hg hjt
  have hro : OneChain X (K v (4 * j + 5)).root := S.root_one T (hF j hg hjt) (by omega) hX (S.solid_one T hf.solid)
  rcases hf with ⟨u, R, hR, hXR, hh | hr⟩ | hf
  · -- half of the committee supports it
    exact go fun M => S.moved_one (L := r.used twoProposals v j) hro fun h => S.give_half T (awake_of S.given.chain hR) hv h hh M
  · -- it rests on `k` slots, and meets the other lock in one of them
    intro L hL
    obtain ⟨M, hM, h1, -⟩ := after_older L hL
    refine one_down ht (?_ : OneChain X M.block) le_rfl h1
    obtain ⟨-, i, h1, h2, h3⟩ := stock_firm hM
    rcases Nat.lt_or_ge j i with h | h
    · exact S.both_one (S.turn (hs i (by omega) (by omega))) (hF i (by omega) (by omega)) hX (S.firm_solid h.le hX (Or.inl ⟨u, R, hR, hXR, Or.inr hr⟩) (hF i (by omega) (by omega))) h3.solid
    · have hi : Carried (wide k c committee rank (lim f K) r.domain q) q r i X ∨ r.Found i X := Or.inr (hr i h (by omega))
      have h6 : g ≤ i := by
        obtain ⟨u', R', hR', hXR'⟩ := hr i h (by omega)
        by_contra hg
        have := S.old u' X (S.given.chain.stores u' _ _ (by omega) (found_has S.given.counts S.given.chain S.given.knows hR' hXR'))
        omega
      exact S.both_one (S.turn (hs i h6 (by omega))) (hF i h6 (by omega)) hX hi h3.solid
  · -- three quarters backed it
    have hv3 := S.given.chain.before j 3 5 (by omega) hv
    have e : r.used twoProposals v j = r.view twoProposals v j := used_view (P := (wide k c committee rank (lim f K) r.domain q)) hv
    exact go fun M => S.moved_one (L := r.used twoProposals v j) hro fun h => S.give_quick T hf hv3 (t := 4 * j + 5) (by omega) h (by rw [e]; exact Set.subset_union_left) (by rw [e]; exact Set.subset_union_left) M

/-- Nor is one that a node holds after a later count. -/
theorem held_one {s v j X} (hjs : j < s) (hX : H < f.height X) (hf : Firm k committee r q j X) (hs : ∀ i, g ≤ i → i < s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i)
    (hF : ∀ i, g ≤ i → i < s → Fol k c H committee rank r f K q i) (aw : ∀ i, g ≤ i → i < s → v ∈ r.up i 5) : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v s).older, OneChain X L.block := by
  intro L hL
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hg := S.age hX hf
  have one := fun Y => S.both_one (Y := Y) (S.turn (hs m (by omega) (by omega))) (hF m (by omega) (by omega)) hX (S.firm_solid (by omega) hX hf (hF m (by omega) (by omega)))
  rcases S.succ_from hL with ⟨N, hN, h2⟩ | h2 | h2
  · exact one_down S.given.chain.tree (S.lock_one (by omega) hX hf (fun i h1 h2 => hs i h1 (by omega)) (fun i h1 h2 => hF i h1 (by omega)) (fun i h1 h2 => aw i h1 (by omega)) N hN) le_rfl h2
  · exact one _ (Or.inl (Or.inr h2))
  · exact one _ (Or.inr h2)

/-- The locks of a voter. -/
theorem voter_locks {w s X} (hw : w ∈ r.up s 5) (hX : X ∈ r.locks (wide k c committee rank (lim f K) r.domain q) w (s + 1)) : (∃ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s)).older, X = L.block) ∨ Quickly q s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block := by
  classical
  have e : (Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s) = (q.ready (addsUp k c) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s)).voted (Today.locks count committee k c) (lim f K) w s (r.used twoProposals w s) := ite_eq_left hw
  have hX : X ∈ Lock.block '' ((if (r.used twoProposals w s).time = 4 * s + 5 then q.ready (addsUp k c) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s) else (Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s).voted (Today.locks count committee k c) (lim f K) w s (r.used twoProposals w s)).all := hX
  rw [ite_eq_left (show (r.used twoProposals w s).time = 4 * s + 5 from rfl), ← e] at hX
  obtain ⟨L, (hL | hL) | hL, rfl⟩ := hX
  · exact Or.inl ⟨L, hL, rfl⟩
  · obtain ⟨M, hM, h1, -⟩ := after_recent L hL
    obtain ⟨x, hx, h2, -⟩ := (stock_own s).2 M hM
    exact Or.inr (Or.inl ⟨w, x, hx, h1.trans h2⟩)
  · obtain ⟨x, hx, h1, -⟩ := after_new (stock_new w s) L hL
    exact Or.inr (Or.inr ⟨x, hx, h1⟩)

/-- **All votes extend every firm block above height `H`**, as long as the slots stay good. -/
theorem fol : ∀ s, (∀ i, g ≤ i → i < s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) → Fol k c H committee rank r f K q s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX hf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hg := S.age hX hf
  have hF : ∀ i, g ≤ i → i ≤ t → Fol k c H committee rank r f K q i := fun i h1 h2 => ih i (by omega) fun i' h3 h4 => hs i' h3 (by omega)
  have hs' : ∀ i, g ≤ i → i ≤ t → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i := fun i h1 h2 => hs i h1 (by omega)
  have T := S.turn (hs' t (by omega) le_rfl)
  have hC := S.firm_solid (i := t) (by omega) hX hf (hF t (by omega) le_rfl)
  have one := S.solid_one T hC
  refine T.vote hC (fun w => S.root_one T (hF t (by omega) le_rfl) (by omega) hX one) (S.clear T (hF t (by omega) le_rfl) hX one)
    (fun w hw => S.goes T (hF t (by omega) le_rfl) (S.given.chain.before t 2 5 (by omega) hw) hX one) fun w hw Y hY => ?_
  have hwt := S.given.chain.joined t hw
  have aw : ∀ i, g ≤ i → i ≤ t → w ∈ r.up i 5 := fun i h1 h2 => h2.lt_or_eq.elim (S.stayed t (fun i h3 h4 => hs i h3 (by omega)) w (S.given.chain.before t 4 5 (by omega) hwt) i h1) fun h => h ▸ hwt
  rcases S.voter_locks hwt hY with ⟨L, hL, rfl⟩ | h | h
  · exact Or.inl (S.lock_one (by omega) hX hf hs' hF aw L hL)
  · exact Or.inl (one _ (Or.inr h))
  · exact Or.inr h

/-! ## After the renewal -/

/-- What renews the chain in slot `a`: a block above height `H` that is firm after an earlier slot, or confirmed early in this one. -/
structure Renewal (H : Nat) (k : Nat) (committee : Nat → Set V) (r : Run V B) (f : Record V B) (q : Quick V B) (a j : Nat) (N : B) : Prop where
  high : H < f.height N
  firm : Firm k committee r q j N
  time : j < a ∨ j = a ∧ Quickly q a N

variable {a j : Nat} {N : B} (hN : Renewal H k committee r f q a j N)
include hN

/-- **Each good slot is a round then.** -/
theorem round {s} (has : a ≤ s) (hs : ∀ i, g ≤ i → i ≤ s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) : Round k c committee rank (lim f K) r.domain q r s := by
  have G := S.given
  have ht := G.chain.tree
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have T := S.turn (hs s (by omega) le_rfl)
  have hF : Fol k c H committee rank r f K q s := S.fol s fun i h1 h2 => hs i h1 h2.le
  have hF' : ∀ i, g ≤ i → i ≤ s → Fol k c H committee rank r f K q i := fun i _ h => S.fol i fun i' h1 h2 => hs i' h1 (by omega)
  have grows := S.runs.tied.grows
  -- the block is carried
  have cN : Carried (wide k c committee rank (lim f K) r.domain q) q r s N := by
    rcases (hja.trans has).lt_or_eq with h | rfl
    · exact Or.inl (hF j h N hN.high hN.firm)
    · exact (hN.time.elim (fun h => absurd h (by omega)) fun h => by obtain rfl := h.1; exact Or.inr h.2)
  -- a block that is not above `H` lies below it
  have low : ∀ {C}, OneChain N C → ¬ H < f.height C → C ≤ N := fun hC hh => hC.resolve_left fun h => by have := grows _ _ h; have := hN.high; omega
  have root : ∀ v, ∀ t ≤ 4 * (s + 1) + 2, Carried (wide k c committee rank (lim f K) r.domain q) q r s (K v t).root := fun v t h => (S.root_cases T hF h).elim id fun h => T.down (h.2 N hN.high) cN
  have fit : ∀ {l : Limits B} {C}, C ≤ N → OneChain C l.root → l.Fits N → l.Fits C := fun hCN h2 h3 =>
    h3.elim (fun ⟨_, W, hW, h3⟩ => h2.symm.imp (fun h2 => ⟨h2, W, hW, hCN.trans h3⟩) id) fun h3 => Or.inr (hCN.trans h3)
  have nHas : ∀ {v t}, v ∈ r.up s 2 → 4 * s + 2 ≤ t → N ∈ r.has v t := fun hv h => let ⟨W, hW, h1⟩ := S.in_time T hF hv hN.high cN; G.knows.below _ _ W (G.chain.stores _ _ _ h hW) N h1
  have go : ∀ C, (∀ X, Carried (wide k c committee rank (lim f K) r.domain q) q r s X → OneChain C X) → ∀ v ∈ r.up s 2, InTime r v s C → Goes (lim f K) r.domain v s C := by
    intro C hC v hv hW
    by_cases hh : H < f.height C
    · exact S.goes T hF hv hh hC hW
    · exact fit (low (hC N cN).symm hh) (hC _ (root v (4 * s + 5) (by omega))) (S.goes T hF hv hN.high (fun X hX => T.carried_one cN hX) ⟨N, nHas hv (by omega), le_rfl⟩)
  -- a lock that is not against it is carried
  have on : ∀ {X i}, i < s → Firm k committee r q i X → OneChain N X → Carried (wide k c committee rank (lim f K) r.domain q) q r s X := fun h3 h5 one =>
    (Nat.lt_or_ge H (f.height _)).elim (fun hh => Or.inl (hF _ h3 _ hh h5)) fun hh => T.down (low one (by omega)) cN
  have older : ∀ {w L}, L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s).older → ∀ {Y}, Y ≤ L.block → OneChain N Y → Carried (wide k c committee rank (lim f K) r.domain q) q r s Y := fun hL Y h one => let ⟨_, i, h1, _, h2⟩ := stock_firm hL; on h1 (h2.down h) one
  have stay : ∀ {w}, w ∈ r.up s 4 → ∀ i, g ≤ i → i < s → w ∈ r.up i 5 := fun hw => S.stayed s (fun i h1 h2 => hs i h1 h2.le) _ hw
  have aw : ∀ {w}, w ∈ r.up s 5 → ∀ i, g ≤ i → i ≤ s → w ∈ r.up i 5 := fun hw i h1 h2 => h2.lt_or_eq.elim (stay (G.chain.before s 4 5 (by omega) hw) i h1) fun h => h ▸ hw
  have after : ∀ {w}, w ∈ r.up s 5 → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s)).older, ∀ Y ≤ L.block, Carried (wide k c committee rank (lim f K) r.domain q) q r s Y := fun {w} hw L hL Y hY =>
    let ⟨M, hM, h1, _⟩ := after_older L hL
    older hM (hY.trans h1) (one_down ht (S.lock_one (hja.trans has) hN.high hN.firm hs hF' (aw hw) L hL) le_rfl hY)
  have recent : ∀ {w L}, L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s).recent → ∀ {Y}, Y ≤ L.block → Carried (wide k c committee rank (lim f K) r.domain q) q r s Y := fun {w} L hL Y h => let ⟨x, hx, h1, _⟩ := (stock_own s).2 L hL; Or.inr ⟨w, x, hx, h.trans h1⟩
  refine ⟨T, root, fun C hC => ⟨fun v => hC _ (root v _ le_rfl), fun v i e hv => ?_⟩, fun C hC w hw => go C hC w (G.chain.before s 2 5 (by omega) hw), fun v t h E hE hall => ?_,
    fun w hw X hX => ?_, fun w hw X hX => ?_, fun w hw X hX => ?_⟩
  · obtain rfl : i = s := by omega
    have hv2 := G.chain.before i 2 4 (by omega) hv
    refine ⟨fun d hd hCv => ?_, fun _ hW => go C hC v hv2 hW⟩
    by_cases hh : H < f.height C
    · exact S.fits_all T hF (by omega) hCv hh hC
    · exact fit (low (hC N cN).symm hh) (hC _ (root v _ (by omega))) (S.fits_all T hF (by omega) (nHas hv2 (by omega)) hN.high fun X hX => T.carried_one cN hX)
  · -- a node may stop above all that is carried
    have tied := S.runs.tied
    have hNE := grows _ _ (hall N cN)
    have hNh := hN.high
    have same := tied.same v t
    have passed : ∀ {b h Y}, b ∈ r.has v t → H < h → f.height Y = h → Record.Passed (twoThirds V B) (f.leaving b) (h, Y) → Y ≤ E := fun hb hh hY hq =>
      (S.passed_rest hb hq).elim (fun e => e.le.trans bot_le) fun h1 => hall _ (S.rest_car T hF h (by omega) h1)
    refine ⟨same ▸ hE, hall _ (root v t (by omega)), Or.inr ⟨fun d' hd' => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨Y, -, hY, hq⟩ := S.runs.finality.leave d' (f.height E + 1) (by omega) (by omega)
      have := grows _ _ (passed (same ▸ hd') (by omega) hY hq)
      omega
    · obtain ⟨b, hb, hbJ⟩ := tied.pair v _ _ hJ
      obtain ⟨-, h1, h2⟩ := tied.justifies b _ J hbJ
      exact passed hb (by omega) h1 h2
  · -- the locks of a proposer
    classical
    have hX : X ∈ Lock.block '' ((if (r.look w s 4 (4 * s + 4)).time = 4 * s + 5 then q.ready (addsUp k c) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s) else (Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) w s).voted (Today.locks count committee k c) (lim f K) w s (r.look w s 4 (4 * s + 4))).all := hX
    rw [ite_eq_right (show ¬ (r.look w s 4 (4 * s + 4)).time = 4 * s + 5 from fun h => by change 4 * s + 4 = 4 * s + 5 at h; omega)] at hX
    obtain ⟨L, (hL | hL) | hL, rfl⟩ := hX
    · obtain ⟨M, hM, rfl⟩ := hL
      have hle := ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := lim f K)).1 w s (r.look w s 4 (4 * s + 4)) M).1
      refine older hM hle ?_
      rcases (hja.trans has).lt_or_eq with h | h
      · exact one_down ht (S.held_one h hN.high hN.firm (fun i h1 h2 => hs i h1 h2.le) (fun i h1 h2 => hF' i h1 h2.le) (stay hw) M hM) le_rfl hle
      · have hQ : Quickly q s N := hN.time.elim (fun h => absurd h (by omega)) fun h' => by rw [show s = a by omega]; exact h'.2
        exact S.moved_one (L := r.look w s 4 (4 * s + 4)) (T.carried_one cN (root w (4 * s + 4) (by omega))) fun h => S.give_quick T hQ (G.chain.before s 3 4 (by omega) hw) (t := 4 * s + 4) (by omega) h
          (resolved_mono G.chain hw (by omega) (by omega) le_rfl) (G.chain.keeps s 4 (by omega) w hw 3 (by omega)) M
    · obtain ⟨M, hM, h1, -⟩ := store_from hL
      exact recent hM h1
    · obtain ⟨M, hM, -⟩ := store_from hL
      rw [stock_new] at hM; exact hM.elim
  · rcases S.voter_locks hw hX with ⟨L, hL, rfl⟩ | h | h
    · exact Or.inl (after hw L hL _ le_rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · obtain ⟨_, (hL | hL) | hL, rfl⟩ := hX <;> obtain ⟨M, hM, h1, -⟩ := store_from hL
    · obtain ⟨M', hM', h2, -⟩ := writes_older M hM
      exact Or.inl (after (G.chain.before s 5 6 (by omega) hw) M' hM' _ (h1.trans h2))
    · obtain ⟨M', hM', h2, -⟩ := count_recent M hM
      exact Or.inl (recent hM' (h1.trans h2))
    · obtain ⟨x, hx, h2, -⟩ := count_new M hM
      exact Or.inr ⟨x, hx, h1.trans h2⟩

/-- A slot later all locks of the nodes that are awake are carried. -/
theorem held_car {s v} (has : a < s) (hs : ∀ i, g ≤ i → i ≤ s → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) (hv : v ∈ r.up s 4) : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (addsUp k c) q twoProposals r) v s).all, Carried (wide k c committee rank (lim f K) r.domain q) q r s L.block := by
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have hF' : ∀ i, g ≤ i → i ≤ s → Fol k c H committee rank r f K q i := fun i _ h => S.fol i fun i' h1 h2 => hs i' h1 (by omega)
  have hgj := S.age hN.high hN.firm
  have T := S.turn (hs s (by omega) le_rfl)
  rintro L ((hL | hL) | hL)
  · obtain ⟨-, i, h1, -, h2⟩ := stock_firm hL
    have one := S.held_one (by omega) hN.high hN.firm (fun i h1 h2 => hs i h1 h2.le) (fun i h1 h2 => hF' i h1 h2.le) (S.stayed s (fun i h1 h2 => hs i h1 h2.le) v hv) L hL
    by_cases hh : H < f.height L.block
    · exact Or.inl (hF' s (by omega) le_rfl i h1 _ hh h2)
    · refine T.down (one.resolve_left fun h => ?_) (Or.inl (hF' s (by omega) le_rfl j (by omega) N hN.high hN.firm))
      have := S.runs.tied.grows _ _ h; have := hN.high; omega
  · obtain ⟨x, hx, h1, -⟩ := (stock_own s).2 L hL
    exact Or.inr ⟨v, x, hx, h1⟩
  · rw [stock_new] at hL; exact hL.elim

/-- **Finality stays with what is confirmed.** -/
theorem final_one {s C n} (has : a ≤ s) (hC : Carried (wide k c committee rank (lim f K) r.domain q) q r s C ∨ r.Found s C) (hs : ∀ i, g ≤ i → i ≤ max s n → (q.outcome (wide k c committee rank (lim f K) r.domain q) r).good i) {u t b e F} (ht : t ≤ 4 * n + 10) (hb : b ∈ r.has u t) (hF : f.final b = some (e, F)) : OneChain C F := by
  have G := S.given
  have ht' := G.chain.tree
  have R : ∀ i, a ≤ i → i ≤ max s n → Round k c committee rank (lim f K) r.domain q r i := fun i h1 h2 => S.round hN h1 fun i' h3 h4 => hs i' h3 (by omega)
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have Rs := R s has (by omega)
  have cN : Carried (wide k c committee rank (lim f K) r.domain q) q r s N := by
    rcases (hja.trans has).lt_or_eq with h | h
    · exact Or.inl (S.fol s (fun i h1 h2 => hs i h1 (by omega)) j h N hN.high hN.firm)
    · exact hN.time.elim (fun h => absurd h (by omega)) fun h' => Or.inr (by rw [show s = a by omega]; exact h'.2)
  obtain ⟨-, h4, -, -, -⟩ := S.runs.finality.finalize b e F hF
  have h6 := (S.final_on hF h4).2
  rcases Nat.lt_or_ge H e with hh | hh
  swap
  · have hFN := (S.final_on hF (d := N) (by have := hN.high; omega)).1
    exact (Rs.solid hC N cN).elim (fun h => ht' _ _ _ h hFN) fun h => Or.inr (hFN.trans h)
  rcases S.final_rest hb hF with rfl | ⟨t', h7, i, h8⟩
  · exact Or.inr bot_le
  have hi : i ≤ n + 1 := h8.elim (fun h => by have := h.2; omega) fun h => by have := h.2; omega
  have hfi : Firm k committee r q i F := h8.imp And.left And.left
  have root := fun w => Rs.solid hC _ (Rs.root w (4 * s + 5) (by omega))
  rcases Nat.lt_trichotomy i s with h9 | rfl | h9
  · exact Rs.solid hC F (Or.inl (S.fol s (fun i h1 h2 => hs i h1 (by omega)) i h9 F (h6 ▸ hh) hfi))
  · exact Rs.toTurn.solid_one root hC hfi.solid
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hA : (r.outcome (wide k c committee rank (lim f K) r.domain q)).AllVoteFor (m + 1) C := round_later hC m (by omega) fun i h1 h2 => R i (by omega) (by omega)
    rcases h8 with ⟨h10, h11⟩ | ⟨h10, -⟩
    · exact ((R (m + 1) (by omega) (by omega)).toTurn.found_carried h10.found (Or.inl hA)).symm
    · obtain ⟨v, w, hw, h11⟩ := h10
      obtain ⟨x, hx, h12⟩ := (G.sound (m + 1)).voted v w hw
      exact ht' _ _ _ (hA x hx) (h11.trans h12)
end Setting

/-- The lock that renews the chain is on a firm block. -/
theorem renewal_of {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {a : Nat} (h : ∃ v, ∃ X ∈ (goldilocks k c committee rank Φ dom q).holds r v a, H < f.height X) : ∃ j N, Setting.Renewal H k committee r f q a j N := by
  obtain ⟨v₀, _, ⟨L, (hL | hL) | hL, rfl⟩, hh⟩ := h
  · obtain ⟨-, j, h1, -, h2⟩ := stock_firm hL
    exact ⟨j, _, hh, h2, Or.inl h1⟩
  · obtain ⟨x, hx, h1, -⟩ := (stock_own a).2 L hL
    exact ⟨a, _, hh, Or.inr ⟨v₀, x, hx, h1⟩, Or.inr ⟨rfl, v₀, x, hx, h1⟩⟩
  · rw [stock_new] at hL; exact hL.elim

/-- **Recovery.** -/
theorem recovers : Recovers V B k c := by
  intro committee rank r f justified K honest q g H a P o hr few off hren
  have S : Setting k c g H committee rank r f justified K honest q := ⟨hr, given hr few, off, hren.stayed, hren.old⟩
  obtain ⟨j, N, hN⟩ := renewal_of hren.raised
  have gd : ∀ {n}, o.GoodFrom a n → ∀ i, g ≤ i → i ≤ n → o.good i := fun hn i h1 h2 => (Nat.le_total i a).elim (fun h => hren.good i h1 h) fun h => hn i h h2
  have R : ∀ s, o.Settled 1 a s → Round k c committee rank (lim f K) r.domain q r s := fun s hs => S.round hN hs.2.1 (gd hs.1)
  obtain ⟨s1, s2, s3⟩ := round_claims (k := k) (c := c) (committee := committee) (rank := rank) (Φ := lim f K) (dom := r.domain) (q := q) (r := r) (life := 1) (g := a) R
  refine ⟨⟨s1, s3, fun v s C hs hC n hn u t ht b hb ⟨e, F⟩ hF => ?_⟩, s2, fun s p Q hs hon ho hq v hv hv' => ?_⟩
  · refine S.final_one hN hs.2.1 ((R s hs).confirmed hC) (fun i h1 h2 => ?_) ht hb hF
    rcases le_total s n with h | h
    · exact gd hn i h1 (by omega)
    · exact gd hs.1 i h1 (by omega)
  · have h1 := hs.2.1
    have hs' : o.Settled 1 a s := ⟨fun i a b => (Nat.lt_or_ge i (_ + 1)).elim (fun h => hren.good i (by
      have := S.age hN.high hN.firm
      have := hN.time
      omega) (by omega)) fun h => hs.1 i h b, by omega, by omega⟩
    exact (R s hs').fast ho hon hq hv hv' (S.held_car hN (by omega) (gd hs'.1) (S.given.chain.before s 4 6 (by omega) hv))
end

end Consensus.Layers.Optimistic
end
