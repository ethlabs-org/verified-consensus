module
public import ConsensusLeanLayers.Check.QuickSlot
public import ConsensusLeanLayers.Optimistic.Recovery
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
good slot is a `Round`, and the claims follow. The proof is for any `Way` that `Works`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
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
theorem stock_firm {Φ : V → Nat → Limits B} {v t} {L : Lock B} (hL : L ∈ (Quick.stock (Today.locks count committee k c) Φ (Fresh.fast k c way.moved) q way.ballot r v t).older) : t < L.last ∧ ∃ j < t, t < j + k ∧ Firm k committee r q j L.block := by
  obtain ⟨h0, j, h1, ⟨w, hw, h2, Hs, h3⟩ | ⟨Hs, N, hN, h2, h3, h4⟩⟩ := (stock_own t).1 L hL
  · have := FastLocks.addsUpWithin B k c j Hs
    exact ⟨h0, j, h1, by omega, Or.inr ⟨v, w, hw, h2⟩⟩
  · rcases hN with ⟨-, h5, h6⟩ | ⟨-, -, h6, h7⟩
    · obtain ⟨R, hR, hM⟩ := h5.2 j le_rfl (by omega)
      exact ⟨h0, j, h1, by omega, Or.inl (Written.down h2 ⟨v, R, hR, hM, Or.inr fun i a b => let ⟨R, hR, hM⟩ := h5.2 i a b; ⟨v, R, hR, hM⟩⟩)⟩
    · obtain ⟨⟨R, hR, hM⟩, h8⟩ := h7.1.1
      have := FastLocks.addsUpWithin B k c j Hs
      exact ⟨h0, j, h1, by omega, Or.inl (Written.down h2 ⟨v, R, hR, hM, Or.inl h8⟩)⟩

theorem locked_rest {w t} {X : B} (h : q.locked (level k c committee way (lim f K) dom q) r w t X) : Rest k committee r q (t + 1) X := by
  rcases h with ⟨h2, _, ⟨L, (hL | hL) | hL, rfl⟩, h3⟩ | ⟨h2, x, hx, h3⟩
  · obtain ⟨-, j, hj, -, h | h⟩ := stock_firm hL
    · exact ⟨j, Or.inl ⟨h.down h3, by omega⟩⟩
    · exact ⟨j, Or.inr ⟨quickly_down h3 h, by omega⟩⟩
  · obtain ⟨x, hx, h, -⟩ := (stock_own _).2 L hL
    exact ⟨_, Or.inr ⟨⟨w, x, hx, h3.trans h⟩, by omega⟩⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact ⟨_, Or.inr ⟨⟨w, x, hx, h3⟩, by omega⟩⟩

/-- What somebody could sign with at time `t` was firm one step later. -/
theorem signs_rest {w t} {X : B} (h : q.signs (level k c committee way (lim f K) dom q) r w t X) : Rest k committee r q (t + 2) X := by
  rcases h with h | ⟨h2, x, hx, h3⟩
  · exact (locked_rest h).mono (by omega)
  · exact ⟨_, Or.inr ⟨⟨w, x, hx, h3⟩, by omega⟩⟩

/-- All votes of slot `s` extend the firm blocks above height `H` of earlier slots. -/
@[expose] def Fol (k c H : Nat) (committee : Nat → Set V) (way : Way V B) (dom : V → Nat → Set B) (r : Run V B) (f : Record V B) (K : V → Nat → Known B) (q : Quick V B) (s : Nat) : Prop :=
  ∀ j < s, ∀ X, H < f.height X → Firm k committee r q j X → (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor s X

/-- What a run gives for any way: the rules of finality, and what ties it to the run. -/
structure Ruled (k c : Nat) (committee : Nat → Set V) (way : Way V B) (dom : V → Nat → Set B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B) : Prop extends
    Timed committee (level k c committee way (lim f K) dom q) q r f justified K honest where
  finality : f.Rules (twoThirds V B)
  tied : Tied f justified K (q.signs (level k c committee way (lim f K) dom q) r) r honest
  enough : 3 * honestᶜ.ncard < 2 * Nat.card V
theorem Runs.ruled {rank : B → Nat} (h : Runs k c committee rank r f justified K honest q) : Ruled k c committee rank r.domain r f justified K honest q := ⟨h.toTimed, h.finality, h.tied, h.enough⟩

/-- Before slot `i` some block above height `H` was firm. From then on a node may sleep. -/
@[expose] def Later (H k : Nat) (committee : Nat → Set V) (r : Run V B) (f : Record V B) (q : Quick V B) (i : Nat) : Prop := ∃ j < i, ∃ N, H < f.height N ∧ Firm k committee r q j N

/-- What is given, without a word on who slept. -/
structure Ground (k c g H : Nat) (committee : Nat → Set V) (way : Way V B) (dom : V → Nat → Set B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B) : Prop where
  runs : Ruled k c committee way dom r f justified K honest q
  given : Given k c committee way (lim f K) dom q r g
  few : 3 * {v | f.Offends v}.ncard < Nat.card V
  old : ∀ v, ∀ b ∈ r.has v (4 * g + 2), f.height b ≤ H

/-- What is given. -/
structure Setting (k c g H : Nat) (committee : Nat → Set V) (way : Way V B) (dom : V → Nat → Set B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B) : Prop extends Ground k c g H committee way dom r f justified K honest q where
  stayed : ∀ s, (∀ i, g ≤ i → i < s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) → ∀ v ∈ r.up s 4, ∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ Later H k committee r f q i

/-- What node `v` knows of finality at some moment up to time `t`. -/
structure Knowing (f : Record V B) (justified : B → Option (Nat × B)) (r : Run V B) (M : Known B) (v : V) (t : Nat) : Prop where
  sub : M.chains ⊆ r.has v t
  below : ∀ b ∈ M.chains, ∀ a ≤ b, a ∈ M.chains
  root : M.root = ⊥ ∨ ∃ b ∈ M.chains, ∃ h, f.final b = some (h, M.root)
  pair : ∀ p, M.justified = some p → ∃ b ∈ M.chains, justified b = some p

namespace Ground
variable (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
include S

theorem knowing (v : V) (t : Nat) : Knowing f justified r (K v t) v t := by
  have h := S.runs.tied
  have same := h.same v t
  exact ⟨same.le, fun b hb a ha => same ▸ h.knows.below v t b (same ▸ hb) a ha, (h.root v t).imp id fun ⟨b, hb, h⟩ => ⟨b, same ▸ hb, h⟩, fun p hp => let ⟨b, hb, h⟩ := h.pair v t p hp; ⟨b, same ▸ hb, h⟩⟩

theorem turn {i} (h : (q.outcome (wider k c committee way (lim f K) dom q) r).good i) (hi : g ≤ i := by omega) : Turn k c committee way (lim f K) dom q r i g := { S.given with from' := hi, good := h.1, arrive := h.2 }

/-! ## What finality rests on -/

/-- A lock that finality rests on (`Timed.finalizes`) is older than what it finalizes by a step, or from a slot before `g`. -/
theorem lock_time {t t' t'' : Nat} (h1 : t' < t) (h2 : t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee s).ncard ≤ 2 * (r.others s).ncard) : t'' + 1 < max t (4 * g) := by
  rcases h2 with h2 | ⟨rfl, s, rfl, h3⟩
  · omega
  · have : s < g := lt_of_not_ge fun hs => absurd (S.given.few s hs) (not_lt.2 h3)
    omega

theorem lock_le {t t' t'' : Nat} (h1 : t' < t) (h2 : t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee s).ncard ≤ 2 * (r.others s).ncard) : t'' ≤ t :=
  h2.elim (fun h => by omega) fun ⟨h, _⟩ => by omega

/-- What finality says at time `t` was firm before. Of the slots before `g` nothing is known: there it can also be what somebody confirmed early in this very slot (`Timed.finalizes`). -/
theorem root_rest : ∀ t w, (K w t).root = ⊥ ∨ ∃ t' < max t (4 * g), Rest k committee r q t' (K w t).root := by
  have key : ∀ t, (∀ t' < t, ∀ w, (K w t').root = ⊥ ∨ ∃ t'' < max t' (4 * g), Rest k committee r q t'' (K w t').root) → ∀ w, ∀ b ∈ r.has w t, ∀ h T, f.final b = some (h, T) → T = ⊥ ∨ ∃ t' < max t (4 * g), Rest k committee r q t' T := by
    intro t ih w b hb h T hF
    obtain ⟨u, hu, hv⟩ := honest_in (S.runs.finality.finalize b h T hF).2.2.2.2 S.runs.enough
    obtain ⟨t', h1, b', hq, hs⟩ := S.runs.finalizes w t b hb h T u hu hv
    obtain ⟨x, hx, hv'⟩ := honest_in hq S.runs.enough
    obtain ⟨t'', h2, y, h3 | h3⟩ := hs x hx hv'
    · exact Or.inr ⟨t'' + 1, S.lock_time h1 h2, locked_rest h3⟩
    · exact (ih t'' (by omega) y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => ⟨i, h4.trans_le (max_le_max (S.lock_le h1 h2) le_rfl), h5.down h3⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro w
  rcases S.runs.tied.root w t with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl h0
  · exact key t ih w b hb e _ he
theorem final_rest {t w b h T} (hb : b ∈ r.has w t) (hF : f.final b = some (h, T)) : T = ⊥ ∨ ∃ t' < max t (4 * g), Rest k committee r q t' T := by
  obtain ⟨u, hu, hv⟩ := honest_in (S.runs.finality.finalize b h T hF).2.2.2.2 S.runs.enough
  obtain ⟨t', h1, b', hq, hs⟩ := S.runs.finalizes w t b hb h T u hu hv
  obtain ⟨x, hx, hv'⟩ := honest_in hq S.runs.enough
  obtain ⟨t'', h2, y, h3 | h3⟩ := hs x hx hv'
  · exact Or.inr ⟨t'' + 1, S.lock_time h1 h2, locked_rest h3⟩
  · exact (S.root_rest t'' y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => ⟨i, h4.trans_le (max_le_max (S.lock_le h1 h2) le_rfl), h5.down h3⟩
/-- What enough voted to leave a height with rests on older locks, or somebody confirmed it early in a slot that has begun. -/
theorem passed_old {t w b h T} (hb : b ∈ r.has w t) (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) : T = ⊥ ∨ Rest k committee r q (max t (4 * g)) T ∨ ∃ j, 4 * j < t ∧ Quickly q j T := by
  obtain ⟨u, hu, hv⟩ := honest_in hq S.runs.enough
  obtain ⟨t', h2, y, (h3 | ⟨h4, x, hx, h3⟩) | h3⟩ := S.runs.tied.signed w t b hb h T u hu hv
  · exact Or.inr (Or.inl ((locked_rest h3).mono (by omega)))
  · exact Or.inr (Or.inr ⟨_, by omega, y, x, hx, h3⟩)
  · exact (S.root_rest t' y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => Or.inl ((h5.down h3).mono (by omega))
theorem passed_rest {t w b h T} (hb : b ∈ r.has w t) (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) : T = ⊥ ∨ Rest k committee r q (max (t + 1) (4 * g)) T :=
  (S.passed_old hb hq).imp_right fun h => h.elim (Rest.mono (by omega)) fun ⟨j, h1, h2⟩ => ⟨j, Or.inr ⟨h2, by omega⟩⟩
/-- What a voter knows when it votes rests on no early confirmation of its slot. -/
theorem passed_first {s t w b h T} (hs : g ≤ s) (ht : ToVote r w s t) (hb : b ∈ r.has w t) (hq : Record.Passed (twoThirds V B) (f.leaving b) (h, T)) : T = ⊥ ∨ Rest k committee r q (4 * s + 1) T := by
  rcases ht with ht | ⟨ht, hw⟩
  · exact (S.passed_rest hb hq).imp_right (Rest.mono (by omega))
  obtain ⟨u, hu, hv⟩ := honest_in hq S.runs.enough
  obtain ⟨t', h2, y, h3 | h3⟩ := S.runs.first s w hw b (S.given.chain.stores w _ _ ht hb) h T u hu hv
  · exact Or.inr ((locked_rest h3).mono (by omega))
  · exact (S.root_rest t' y).imp (fun e => le_bot_iff.1 (h3.trans e.le)) fun ⟨i, h4, h5⟩ => (h5.down h3).mono (by omega)

/-- A finalized block is on every chain that has left its height. -/
theorem final_on {b h F d} (hb : f.final b = some (h, F)) (hd : h < f.height d) : F ≤ d ∧ f.height F = h :=
  S.runs.finality.binds S.few _ _ _ _ hb hd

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
    have := G.peopled (n + 1)
    rw [Set.ncard_empty] at h4
    omega
  exact ⟨u, G.knows.below u _ Y (G.blocks u n w hw _ hY) X (h.trans hLY)⟩

/-- A node has a block that its result extends. -/
theorem found_in {v i R C} (hR : r.result v i = some R) (hCR : C ≤ R) : C ∈ r.has v (4 * i + 2) := by
  obtain ⟨D, hD, -, hm⟩ := (S.given.chain.results i v (awake_of S.given.chain hR) C).2 ⟨R, hR, hCR⟩
  obtain ⟨x, Y, hY, hDY⟩ := voter S.given.counts hm
  exact S.given.knows.below _ _ Y hY.2.1 C (hD.trans hDY)

/-- **A block above height `H` is firm only from slot `g` on**, because some node has it then. -/
theorem age {j X} (hX : H < f.height X) (h : Firm k committee r q j X) : g ≤ j := by
  by_contra hg
  obtain ⟨u, hu⟩ : ∃ u, X ∈ r.has u (4 * j + 2) := h.elim (fun h => let ⟨u, _, hR, hXR⟩ := h.found; ⟨u, S.found_in hR hXR⟩) S.quick_has
  have := S.old u X (S.given.chain.stores u _ _ (by omega) hu)
  omega

/-! ## One good slot -/

section
variable {i : Nat} (T : Turn k c committee way (lim f K) dom q r i g) (hF : Fol k c H committee way dom r f K q i)
include T hF

theorem rest_car {t X} (ht : t ≤ 4 * (i + 1) + 1) (hX : H < f.height X) (h : Rest k committee r q t X) : Carried (wider k c committee way (lim f K) dom q) q r i X := by
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact Or.inl (hF j (by omega) X hX (Or.inl h1))
  · rcases Nat.lt_or_ge j i with h | h
    · exact Or.inl (hF j h X hX (Or.inr h1))
    · obtain rfl : j = i := by omega
      exact Or.inr h1

/-- A root is carried, or it is so low that every chain above height `H` has it. -/
theorem root_at {M : Known B} {w t} (A : Knowing f justified r M w t) (ht : t ≤ 4 * (i + 1) + 2) : Carried (wider k c committee way (lim f K) dom q) q r i M.root ∨ f.height M.root ≤ H ∧ ∀ C, H < f.height C → M.root ≤ C := by
  rcases A.root with h0 | ⟨b, hb, e, he⟩
  · exact Or.inl (Or.inl (h0 ▸ fun _ _ => bot_le))
  obtain ⟨-, h4, -, h5, -⟩ := S.runs.finality.finalize b e _ he
  have h6 := (S.final_on he h4).2
  rcases Nat.lt_or_ge H e with h | h
  · rcases S.final_rest (A.sub hb) he with h0 | ⟨t', h7, h8⟩
    · exact Or.inl (Or.inl (h0 ▸ fun _ _ => bot_le))
    · exact Or.inl (S.rest_car T hF (by have := T.from'; omega) (h6 ▸ h) h8)
  · exact Or.inr ⟨h6 ▸ h, fun C hC => (S.final_on he (by omega)).1⟩
theorem root_cases {w t} (ht : t ≤ 4 * (i + 1) + 2) : Carried (wider k c committee way (lim f K) dom q) q r i (K w t).root ∨ f.height (K w t).root ≤ H ∧ ∀ C, H < f.height C → (K w t).root ≤ C := S.root_at T hF (S.knowing w t) ht
theorem root_one {w t C} (ht : t ≤ 4 * (i + 1) + 2) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X) : OneChain C (K w t).root :=
  (S.root_cases T hF ht).elim (h1 _) fun h => Or.inr (h.2 C hC)

/-- A block above height `H` that is carried, a node has in time. -/
theorem in_time {v C} (hv : v ∈ r.up i 2) (hC : H < f.height C) (h1 : Carried (wider k c committee way (lim f K) dom q) q r i C) : ∃ W ∈ r.has v (4 * i + 2), C ≤ W := by
  rcases S.root_one T hF (w := v) (t := 4 * i + 2) (by omega) hC (fun X hX => T.carried_one h1 hX) with h | h
  · refine ⟨_, ?_, h⟩
    rcases S.runs.tied.root v (4 * i + 2) with h2 | ⟨b, h2, e, h3⟩
    · rw [h2]; exact S.runs.tied.genesis v _
    · exact S.given.knows.below v _ b h2 _ (S.runs.finality.finalize b e _ h3).2.2.1
  · exact ⟨C, T.there h1 hv h, le_rfl⟩

/-- **Finality does not rule out** a block above height `H` that is on one chain with all that is carried, also among the blocks of
`D` only, if `C` is one of them and so is all that is carried. -/
theorem fits_at {M : Known B} {v t C} {D : Set B} (A : Knowing f justified r M v t) (ht : ToVote r v (i + 1) t) (hk : C ∈ M.chains) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → Carried (wider k c committee way (lim f K) dom q) q r i T → T ∈ D) : ((M.limits f).inside D).Fits C := by
  have hro : OneChain C M.root := (S.root_at T hF A (by have := ht.le; omega)).elim (h1 _) fun h => Or.inr (h.2 C hC)
  refine hro.symm.imp (fun hr => ?_) id
  refine Today.crosses_if S.runs.finality S.runs.tied.grows S.runs.tied.justifies ((S.runs.tied.knows.finite v t).subset A.sub) A.below A.pair hr hk hD fun hb hh hq hn => ?_
  have a : Carried (wider k c committee way (lim f K) dom q) q r i _ := (S.passed_first (T.from'.trans (Nat.le_succ i)) ht (A.sub hb) hq.2.1).elim (fun e => absurd (e.le.trans bot_le) hn) (S.rest_car T hF le_rfl (by omega))
  exact ⟨hall _ (by omega) a, (h1 _ a).resolve_right hn⟩
/-- For any node until 1 delay into the next slot, if the block is on one chain with what was confirmed early there too. -/
theorem fits_late {M : Known B} {v t C} (A : Knowing f justified r M v t) (ht : t ≤ 4 * (i + 1) + 1) (hk : C ∈ M.chains) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X)
    (h2 : ∀ u, ∀ w ∈ q.all u (i + 1), OneChain C w.block) : (M.limits f).Fits C := by
  have hro : OneChain C M.root := (S.root_at T hF A (by omega)).elim (h1 _) fun h => Or.inr (h.2 C hC)
  have := hro.symm.imp (fun hr => Today.crosses_if S.runs.finality S.runs.tied.grows S.runs.tied.justifies ((S.runs.tied.knows.finite v t).subset A.sub) A.below A.pair hr hk (D := Set.univ) trivial fun hb hh hq hn => ⟨trivial, ?_⟩) id
  · rwa [inside_univ] at this
  · refine Or.resolve_right (?_ : OneChain C _) hn
    have hgi := T.from'
    rcases S.passed_rest (A.sub hb) hq.2.1 with e | ⟨j, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact absurd (e.le.trans bot_le) hn
    · exact h1 _ (Or.inl (hF j (by omega) _ (by omega) (Or.inl h3)))
    · rcases Nat.lt_or_ge i j with h | h
      · obtain rfl : j = i + 1 := by omega
        obtain ⟨u, w, hw, h5⟩ := h3
        exact one_down T.chain.tree (h2 u w hw) le_rfl h5
      · exact h1 _ (S.rest_car T hF le_rfl (by omega) ⟨j, Or.inr ⟨h3, by omega⟩⟩)
theorem fits {v t C} {D : Set B} (ht : ToVote r v (i + 1) t) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X)
    (hD : C ∈ D) (hall : ∀ T, H < f.height T → Carried (wider k c committee way (lim f K) dom q) q r i T → T ∈ D) : (((K v t).limits f).inside D).Fits C :=
  S.fits_at T hF (S.knowing v t) ht ((S.runs.tied.same v t).symm ▸ hk) hC h1 hD hall
theorem fits_all {v t C} (ht : ToVote r v (i + 1) t) (hk : C ∈ r.has v t) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X) : ((K v t).limits f).Fits C := by
  have := S.fits T hF ht hk hC h1 (D := Set.univ) trivial fun _ _ _ => trivial
  rwa [inside_univ] at this

/-- **A voter can go to** a block above height `H` that it has in time. -/
theorem goes {v C} (hv : v ∈ r.voters (i + 1)) (hC : H < f.height C) (h1 : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r i X → OneChain C X) (hW : InTime r v i C) : Goes (lim f K) dom v i C := by
  have inD : ∀ {C}, InTime r v i C → C ∈ dom v i := fun ⟨W, hW, hCW⟩ => S.given.domain.below v i W (S.given.domain.frozen v i hW) _ hCW
  exact S.fits T hF (Or.inr ⟨by omega, hv⟩) (let ⟨W, hW, hCW⟩ := hW; S.given.knows.below v _ W (S.given.chain.stores v _ _ (by omega) hW) C hCW) hC h1 (inD hW) fun T' hT hTa => inD (let ⟨W, hW, h⟩ := S.in_time T hF (S.given.chain.before i 2 5 (by omega) (S.given.chain.joined i hv)) hT hTa; ⟨W, S.given.chain.stores v _ _ (by omega) hW, h⟩)
end

/-! ## Locks against a firm block are given up -/

/-- **A block against `X` is given up** if half of the committee support `X` here or voted twice. -/
theorem give_of {j X} {L : Look V B} {A : Set V} (hA : (committee j).ncard ≤ 2 * (A ∩ committee j).ncard) (h : ∀ y ∈ A ∩ committee j, y ∉ votedTwice L.all → ∃ Y, (y, Y) ∈ L.resolved ∧ X ≤ Y) (M : Lock B) :
    OneChain X (givingUp count committee j L M).block := by
  change OneChain X (highestUpTo _ M.block)
  unfold highestUpTo
  split
  swap; · exact Or.inr bot_le
  rename_i hex
  obtain ⟨-, hz⟩ := hex.choose_spec.1
  by_contra hn
  have := Set.ncard_le_ncard (s := A ∩ committee j) (t := opponents L hex.choose ∩ committee j) (fun y hy => ⟨or_iff_not_imp_right.2 fun h1 =>
    have ⟨Y, hY, hXY⟩ := h y hy h1
    ⟨Y, hY, fun h => hn (h.elim (fun h => Or.inl (hXY.trans h)) fun h => S.given.chain.tree _ _ _ hXY h)⟩, hy.2⟩) (Set.toFinite _)
  have hz : 2 * (opponents L hex.choose ∩ committee j).ncard < (committee j).ncard := hz
  omega

/-- So it is if three quarters backed `X` and the node has their votes. -/
theorem give_quick {j v X d} (T : Turn k c committee way (lim f K) dom q r j g) (hX : Quickly q j X) (hv : v ∈ r.up j 3) {L : Look V B} (h : Sees r v j d X L) (M : Lock B) :
    OneChain X (givingUp count committee j L M).block :=
  have ⟨_, hA, h1⟩ := T.quick_backs hX hv h
  S.give_of (by change 3 * (committee j).ncard ≤ 4 * (_ ∩ committee j).ncard at hA; omega) h1 M

/-- The same if half of the committee supported `X` at the node that found it. -/
theorem give_half {j u v X} (T : Turn k c committee way (lim f K) dom q r j g) (hu : u ∈ r.awake j) (hv : v ∈ r.up j 5) (hr : (K v (4 * j + 5)).root ≤ X)
    (hh : (committee j).ncard ≤ 2 * (support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X).ncard) (M : Lock B) :
    OneChain X (givingUp count committee j (r.used way.ballot v j) M).block := by
  have G := S.given
  obtain ⟨b1, b2⟩ := T.good.relay 2 le_rfl (by omega) u (G.chain.before j 2 6 (by omega) hu) v (G.chain.before j 3 5 (by omega) hv) (by omega)
  have hrt : (K v (4 * j + 3)).root ≤ X := (G.chain.climbs v (4 * j + 3) (4 * j + 5) (by omega)).trans hr
  have hA : support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X ⊆ committee j := fun x ⟨⟨Y, hY, _⟩, _⟩ => G.rule.members j (G.chain.genuine u j 2 x Y hY.1).1
  refine S.give_of (A := support (r.look u j 2 (4 * j + 6)).resolved (r.seen u j 6) X) (by rwa [Set.inter_eq_left.2 hA]) ?_ M
  rintro x ⟨⟨⟨Y, hY, hXY⟩, -⟩, -⟩ hn
  exact ⟨Y, ⟨Or.inl ⟨(b1 x Y hY.1).resolve_right fun h => hn (twice_mono (S := r.seen v j 3) (S' := (r.used way.ballot v j).all) (fun _ h => ⟨Or.inl h, hv⟩) h), b2 Y hY.2.1 (hrt.trans hXY), (G.chain.roots v _).le.trans (hr.trans hXY)⟩, hv⟩, hXY⟩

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
theorem after_voted {v s} {St : Stock B} {L : Lock B} (hv : v ∈ r.up s 5) (hL : L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v s St).older) : ∃ M, L = (((Today.locks count committee k c).within (lim f K))).moves v s (r.used way.ballot v s) M ∧ ∃ N ∈ St.older, M.block ≤ N.block ∧ M.last = N.last := by
  classical
  change L ∈ (if v ∈ r.up s 5 then _ else _ : Stock B).older at hL
  rw [ite_eq_left hv] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  exact ⟨M, rfl, writes_older M hM⟩

/-- Where an older lock after the count comes from. -/
theorem succ_from {v s} {L : Lock B} (hL : L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v (s + 1)).older) : (∃ M ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v s)).older, L.block ≤ M.block) ∨ Quickly q s L.block ∨ r.Found s L.block := by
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
theorem firm_solid {j i X} (hji : j ≤ i) (hX : H < f.height X) (hf : Firm k committee r q j X) (hF : Fol k c H committee way dom r f K q i) : Carried (wider k c committee way (lim f K) dom q) q r i X ∨ r.Found i X := by
  rcases hji.eq_or_lt with rfl | h
  · exact hf.solid
  · exact Or.inl (Or.inl (hF j h X hX hf))
/-- **No lock is against a firm block above height `H`** once a node has voted after it. -/
theorem lock_awake {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r q j X) (hs : ∀ i, g ≤ i → i ≤ t → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (hF : ∀ i, g ≤ i → i ≤ t → Fol k c H committee way dom r f K q i) (hv : v ∈ r.up j 5) : ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t)).older, OneChain X L.block := by
  have hg := S.age hX hf
  have ht := S.given.chain.tree
  -- if the node gives up locks against `X` at its vote after slot `j`, it has none later
  have go : (∀ M : Lock B, OneChain X ((((Today.locks count committee k c).within (lim f K))).moves v j (r.used way.ballot v j) M).block) → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t)).older, OneChain X L.block := by
    intro h0
    suffices key : ∀ m, j ≤ m → m ≤ t → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v m ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v m)).older, OneChain X L.block from key t hjt le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _ L hL
      obtain ⟨M, rfl, -⟩ := S.after_voted hv hL
      exact h0 M
    | succ m hm ih =>
      intro hmt L hL
      obtain ⟨M, hM, h1, -⟩ := after_older L hL
      refine one_down ht (?_ : OneChain X M.block) le_rfl h1
      have T := S.turn (hs m (by omega) (by omega))
      have one := fun Y => T.solid_one (Y := Y) (S.firm_solid hm hX hf (hF m (by omega) (by omega)))
      rcases S.succ_from hM with ⟨N, hN, h2⟩ | h2 | h2
      · exact one_down ht (ih (by omega) N hN) le_rfl h2
      · exact one _ (Or.inl (Or.inr h2))
      · exact one _ (Or.inr h2)
  have T := S.turn (hs j hg hjt)
  have hro : OneChain X (K v (4 * j + 5)).root := S.root_one T (hF j hg hjt) (by omega) hX (fun Y hY => T.solid_one hf.solid (Or.inl hY))
  rcases hf with ⟨u, R, hR, hXR, hh | hr⟩ | hf
  · -- half of the committee supports it
    exact go fun M => S.moved_one (L := r.used way.ballot v j) hro fun h => S.give_half T (awake_of S.given.chain hR) hv h hh M
  · -- it rests on `k` slots, and meets the other lock in one of them
    intro L hL
    obtain ⟨M, hM, h1, -⟩ := after_older L hL
    refine one_down ht (?_ : OneChain X M.block) le_rfl h1
    obtain ⟨-, i, h1, h2, h3⟩ := stock_firm hM
    rcases Nat.lt_or_ge j i with h | h
    · exact (S.turn (hs i (by omega) (by omega))).solid_one (S.firm_solid h.le hX (Or.inl ⟨u, R, hR, hXR, Or.inr hr⟩) (hF i (by omega) (by omega))) h3.solid
    · have hi : Carried (wider k c committee way (lim f K) dom q) q r i X ∨ r.Found i X := Or.inr (hr i h (by omega))
      have h6 : g ≤ i := by
        obtain ⟨u', R', hR', hXR'⟩ := hr i h (by omega)
        by_contra hg
        have := S.old u' X (S.given.chain.stores u' _ _ (by omega) (S.found_in hR' hXR'))
        omega
      exact (S.turn (hs i h6 (by omega))).solid_one hi h3.solid
  · -- three quarters backed it
    have hv3 := S.given.chain.before j 3 5 (by omega) hv
    have e : r.used way.ballot v j = r.view way.ballot v j := used_view (P := (wider k c committee way (lim f K) dom q)) hv
    exact go fun M => S.moved_one (L := r.used way.ballot v j) hro fun h => S.give_quick T hf hv3 (d := 5) (e ▸ sees_of S.given.chain Set.subset_union_left Set.subset_union_left (view_le S.given.chain hv) (by omega) h) M

/-- **The same for a node that slept**, if it slept only after some such block was firm. It gave up the old locks that are against the first of these
blocks, and later ones are on its chain. -/
theorem lock_one {t v j X} (hjt : j ≤ t) (hX : H < f.height X) (hf : Firm k committee r q j X) (hs : ∀ i, g ≤ i → i ≤ t → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (hF : ∀ i, g ≤ i → i ≤ t → Fol k c H committee way dom r f K q i) (aw : ∀ i, g ≤ i → i ≤ t → v ∈ r.up i 5 ∨ Later H k committee r f q i) : ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t)).older, OneChain X L.block := by
  classical
  have hex : ∃ j N, H < f.height N ∧ Firm k committee r q j N := ⟨j, X, hX, hf⟩
  obtain ⟨N, hN, fN⟩ := Nat.find_spec hex
  have hmin := fun i (h : i < Nat.find hex) => Nat.find_min hex h
  have hj₀ : Nat.find hex ≤ j := Nat.find_min' hex ⟨X, hX, hf⟩
  generalize Nat.find hex = j₀ at fN hmin hj₀
  have hv : v ∈ r.up j₀ 5 := (aw j₀ (S.age hN fN) (by omega)).resolve_right fun ⟨i, h1, N', h2⟩ => hmin i h1 ⟨N', h2⟩
  -- two firm blocks above height `H` are on one chain
  have two : ∀ {i i' Y Z}, i ≤ i' → i' ≤ t → H < f.height Y → H < f.height Z → Firm k committee r q i Y → Firm k committee r q i' Z → OneChain Y Z := fun h h' hY hZ h1 h2 =>
    have h3 := S.age hZ h2
    (S.turn (hs _ h3 h')).solid_one (S.firm_solid h hY h1 (hF _ h3 h')) h2.solid
  intro L hL
  have one := S.lock_awake (hj₀.trans hjt) hN fN hs hF hv L hL
  obtain ⟨M, hM, h1, -⟩ := after_older L hL
  obtain ⟨-, i, h2, -, h3⟩ := stock_firm hM
  replace h3 := h3.down h1
  by_cases hh : H < f.height L.block
  · rcases le_total i j with h | h
    · exact (two h hjt hh hX h3 hf).symm
    · exact two h h2.le hX hh hf h3
  · have hle : L.block ≤ N := one.resolve_left fun h => by have := S.runs.tied.grows _ _ h; omega
    exact (two hj₀ hjt hN hX fN hf).elim (fun h => Or.inr (hle.trans h)) fun h => S.given.chain.tree _ _ _ h hle

/-- Nor is one that a node holds after a later count. -/
theorem held_one {s v j X} (hjs : j < s) (hX : H < f.height X) (hf : Firm k committee r q j X) (hs : ∀ i, g ≤ i → i < s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i)
    (hF : ∀ i, g ≤ i → i < s → Fol k c H committee way dom r f K q i) (aw : ∀ i, g ≤ i → i < s → v ∈ r.up i 5 ∨ Later H k committee r f q i) : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v s).older, OneChain X L.block := by
  intro L hL
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hg := S.age hX hf
  have one := fun Y => (S.turn (hs m (by omega) (by omega))).solid_one (Y := Y) (S.firm_solid (by omega) hX hf (hF m (by omega) (by omega)))
  rcases S.succ_from hL with ⟨N, hN, h2⟩ | h2 | h2
  · exact one_down S.given.chain.tree (S.lock_one (by omega) hX hf (fun i h1 h2 => hs i h1 (by omega)) (fun i h1 h2 => hF i h1 (by omega)) (fun i h1 h2 => aw i h1 (by omega)) N hN) le_rfl h2
  · exact one _ (Or.inl (Or.inr h2))
  · exact one _ (Or.inr h2)

/-- The locks of a voter. -/
theorem voter_locks {w s X} (hw : w ∈ r.up s 5) (hX : X ∈ r.locks (wider k c committee way (lim f K) dom q) w (s + 1)) : (∃ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s)).older, X = L.block) ∨ Quickly q s X ∨ ∃ E ∈ q w (s + 1) 1, X ≤ E.block := by
  classical
  have e : (Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s) = (q.ready (Fresh.fast k c way.moved) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s)).voted (Today.locks count committee k c) (lim f K) w s (r.used way.ballot w s) := ite_eq_left hw
  have hX : X ∈ Lock.block '' ((if (r.used way.ballot w s).time = 4 * s + 5 then q.ready (Fresh.fast k c way.moved) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s) else (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s).voted (Today.locks count committee k c) (lim f K) w s (r.used way.ballot w s)).all := hX
  rw [ite_eq_left (show (r.used way.ballot w s).time = 4 * s + 5 from rfl), ← e] at hX
  obtain ⟨L, (hL | hL) | hL, rfl⟩ := hX
  · exact Or.inl ⟨L, hL, rfl⟩
  · obtain ⟨M, hM, h1, -⟩ := after_recent L hL
    obtain ⟨x, hx, h2, -⟩ := (stock_own s).2 M hM
    exact Or.inr (Or.inl ⟨w, x, hx, h1.trans h2⟩)
  · obtain ⟨x, hx, h1, -⟩ := after_new (stock_new w s) L hL
    exact Or.inr (Or.inr ⟨x, hx, h1⟩)

end Ground

namespace Setting
variable (S : Setting k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
include S

/-- **All votes extend every firm block above height `H`**, as long as the slots stay good. -/
theorem fol : ∀ s, (∀ i, g ≤ i → i < s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) → Fol k c H committee way dom r f K q s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX hf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hg := S.age hX hf
  have hF : ∀ i, g ≤ i → i ≤ t → Fol k c H committee way dom r f K q i := fun i h1 h2 => ih i (by omega) fun i' h3 h4 => hs i' h3 (by omega)
  have hs' : ∀ i, g ≤ i → i ≤ t → (q.outcome (wider k c committee way (lim f K) dom q) r).good i := fun i h1 h2 => hs i h1 (by omega)
  have T := S.turn (hs' t (by omega) le_rfl)
  have hC := S.firm_solid (i := t) (by omega) hX hf (hF t (by omega) le_rfl)
  have one : ∀ Y, Carried (wider k c committee way (lim f K) dom q) q r t Y → _ := fun Y hY => T.solid_one hC (Or.inl hY)
  refine T.vote hC (fun w _ => S.root_one T (hF t (by omega) le_rfl) (by omega) hX one)
    (fun w hw => S.goes T (hF t (by omega) le_rfl) hw hX one) fun w hw Y hY => ?_
  have hwt := S.given.chain.joined t hw
  have aw : ∀ i, g ≤ i → i ≤ t → w ∈ r.up i 5 ∨ Later H k committee r f q i := fun i h1 h2 => h2.lt_or_eq.elim (S.stayed t (fun i h3 h4 => hs i h3 (by omega)) w (S.given.chain.before t 4 5 (by omega) hwt) i h1) fun h => Or.inl (h ▸ hwt)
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
theorem round {s} (has : a ≤ s) (hs : ∀ i, g ≤ i → i ≤ s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) : Round k c committee way (lim f K) dom q r s g := by
  have G := S.given
  have ht := G.chain.tree
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have T := S.turn (hs s (by omega) le_rfl)
  have hF : Fol k c H committee way dom r f K q s := S.fol s fun i h1 h2 => hs i h1 h2.le
  have hF' : ∀ i, g ≤ i → i ≤ s → Fol k c H committee way dom r f K q i := fun i _ h => S.fol i fun i' h1 h2 => hs i' h1 (by omega)
  have grows := S.runs.tied.grows
  -- the block is carried
  have cN : Carried (wider k c committee way (lim f K) dom q) q r s N := by
    rcases (hja.trans has).lt_or_eq with h | rfl
    · exact Or.inl (hF j h N hN.high hN.firm)
    · exact (hN.time.elim (fun h => absurd h (by omega)) fun h => by obtain rfl := h.1; exact Or.inr h.2)
  -- a block that is not above `H` lies below it
  have low : ∀ {C}, OneChain N C → ¬ H < f.height C → C ≤ N := fun hC hh => hC.resolve_left fun h => by have := grows _ _ h; have := hN.high; omega
  have root : ∀ v, ∀ t ≤ 4 * (s + 1) + 2, Carried (wider k c committee way (lim f K) dom q) q r s (K v t).root := fun v t h => (S.root_cases T hF h).elim id fun h => T.down (h.2 N hN.high) cN
  have fit : ∀ {l : Limits B} {C}, C ≤ N → OneChain C l.root → l.Fits N → l.Fits C := fun hCN h2 h3 =>
    h3.elim (fun ⟨_, W, hW, h3⟩ => h2.symm.imp (fun h2 => ⟨h2, W, hW, hCN.trans h3⟩) id) fun h3 => Or.inr (hCN.trans h3)
  have nHas : ∀ {v t}, v ∈ r.up s 2 → 4 * s + 2 ≤ t → N ∈ r.has v t := fun hv h => let ⟨W, hW, h1⟩ := S.in_time T hF hv hN.high cN; G.knows.below _ _ W (G.chain.stores _ _ _ h hW) N h1
  have go : ∀ C, (∀ X, Carried (wider k c committee way (lim f K) dom q) q r s X → OneChain C X) → ∀ v ∈ r.voters (s + 1), InTime r v s C → Goes (lim f K) dom v s C := by
    intro C hC v hv hW
    have hv2 := G.chain.before s 2 5 (by omega) (G.chain.joined s hv)
    by_cases hh : H < f.height C
    · exact S.goes T hF hv hh hC hW
    · exact fit (low (hC N cN).symm hh) (hC _ (root v (4 * s + 5) (by omega))) (S.goes T hF hv hN.high (fun X hX => T.carried_one cN hX) ⟨N, nHas hv2 (by omega), le_rfl⟩)
  -- a lock that is not against it is carried
  have on : ∀ {X i}, i < s → Firm k committee r q i X → OneChain N X → Carried (wider k c committee way (lim f K) dom q) q r s X := fun h3 h5 one =>
    (Nat.lt_or_ge H (f.height _)).elim (fun hh => Or.inl (hF _ h3 _ hh h5)) fun hh => T.down (low one (by omega)) cN
  have older : ∀ {w L}, L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s).older → ∀ {Y}, Y ≤ L.block → OneChain N Y → Carried (wider k c committee way (lim f K) dom q) q r s Y := fun hL Y h one => let ⟨_, i, h1, _, h2⟩ := stock_firm hL; on h1 (h2.down h) one
  have stay : ∀ {w}, w ∈ r.up s 4 → ∀ i, g ≤ i → i < s → w ∈ r.up i 5 ∨ Later H k committee r f q i := fun hw => S.stayed s (fun i h1 h2 => hs i h1 h2.le) _ hw
  have aw : ∀ {w}, w ∈ r.up s 5 → ∀ i, g ≤ i → i ≤ s → w ∈ r.up i 5 ∨ Later H k committee r f q i := fun hw i h1 h2 => h2.lt_or_eq.elim (stay (G.chain.before s 4 5 (by omega) hw) i h1) fun h => Or.inl (h ▸ hw)
  have after : ∀ {w}, w ∈ r.up s 5 → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s)).older, ∀ Y ≤ L.block, Carried (wider k c committee way (lim f K) dom q) q r s Y := fun {w} hw L hL Y hY =>
    let ⟨M, hM, h1, _⟩ := after_older L hL
    older hM (hY.trans h1) (one_down ht (S.lock_one (hja.trans has) hN.high hN.firm hs hF' (aw hw) L hL) le_rfl hY)
  have recent : ∀ {w L}, L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s).recent → ∀ {Y}, Y ≤ L.block → Carried (wider k c committee way (lim f K) dom q) q r s Y := fun {w} L hL Y h => let ⟨x, hx, h1, _⟩ := (stock_own s).2 L hL; Or.inr ⟨w, x, hx, h.trans h1⟩
  refine ⟨T, root, fun C hC => ⟨fun v => hC _ (root v _ le_rfl), fun v i e hv => ?_⟩, go, fun v t h E hE hall => ?_, fun v hv t h' h C hCv hC hq => ?_,
    fun w hw X hX => ?_, fun w hw X hX => ?_, fun w hw X hX => ?_⟩
  · obtain rfl : i = s := by omega
    have hv2 := G.chain.before i 2 4 (by omega) hv
    refine ⟨fun hCv => ?_, fun hvs _ hW => go C hC v hvs hW⟩
    by_cases hh : H < f.height C
    · exact S.fits_all T hF (Or.inl le_rfl) hCv hh hC
    · exact fit (low (hC N cN).symm hh) (hC _ (root v _ (by omega))) (S.fits_all T hF (Or.inl le_rfl) (nHas hv2 (by omega)) hN.high fun X hX => T.carried_one cN hX)
  · -- a node may stop above all that is carried
    have tied := S.runs.tied
    have hNE := grows _ _ (hall N cN)
    have hNh := hN.high
    have same := tied.same v t
    have passed : ∀ {b h Y}, b ∈ r.has v t → H < h → f.height Y = h → Record.Passed (twoThirds V B) (f.leaving b) (h, Y) → Y ≤ E := fun hb hh hY hq =>
      (S.passed_first (T.from'.trans (Nat.le_succ _)) h hb hq).elim (fun e => e.le.trans bot_le) fun h1 => hall _ (S.rest_car T hF le_rfl (by omega) h1)
    refine ⟨same ▸ hE, hall _ (root v t (by have := h.le; omega)), Or.inr ⟨fun d' hd' => ?_, fun J hJ => ?_⟩⟩
    · by_contra hh
      obtain ⟨Y, -, hY, hq⟩ := S.runs.finality.leave d' (f.height E + 1) (by omega) (by omega)
      have := grows _ _ (passed (same ▸ hd') (by omega) hY hq)
      omega
    · obtain ⟨b, hb, hbJ⟩ := tied.pair v _ _ hJ
      obtain ⟨-, h1, h2⟩ := tied.justifies b _ J hbJ
      exact passed hb (by omega) h1 h2
  · -- what was confirmed early in the next slot can matter to a node that does not vote there
    have same := S.runs.tied.same v t
    by_cases hh : H < f.height C
    · exact S.fits_late T hF (S.knowing v t) h (same.symm ▸ hCv) hh hC hq
    · exact fit (low (hC N cN).symm hh) (hC _ (root v t (by omega))) (S.fits_late T hF (S.knowing v t) h (same.symm ▸ nHas hv h') hN.high (fun X hX => T.carried_one cN hX) fun u w hw =>
        let ⟨x, hx, h1⟩ := (G.sound (s + 1)).voted u w hw
        ht _ _ _ (S.fol (s + 1) (fun i h1 h2 => hs i h1 (by omega)) j (by omega) N hN.high hN.firm x hx) h1)
  · -- the locks of a proposer
    classical
    have hX : X ∈ Lock.block '' ((if (r.look w s 4 (4 * s + 4)).time = 4 * s + 5 then q.ready (Fresh.fast k c way.moved) w s ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s) else (Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s).voted (Today.locks count committee k c) (lim f K) w s (r.look w s 4 (4 * s + 4))).all := hX
    rw [ite_eq_right (show ¬ (r.look w s 4 (4 * s + 4)).time = 4 * s + 5 from fun h => by change 4 * s + 4 = 4 * s + 5 at h; omega)] at hX
    obtain ⟨L, (hL | hL) | hL, rfl⟩ := hX
    · obtain ⟨M, hM, rfl⟩ := hL
      have hle := ((Today.today_lowers (k := k) (c := c) (committee := committee) (Φ := lim f K)).1 w s (r.look w s 4 (4 * s + 4)) M).1
      refine older hM hle ?_
      rcases (hja.trans has).lt_or_eq with h | h
      · exact one_down ht (S.held_one h hN.high hN.firm (fun i h1 h2 => hs i h1 h2.le) (fun i h1 h2 => hF' i h1 h2.le) (stay hw) M hM) le_rfl hle
      · have hQ : Quickly q s N := hN.time.elim (fun h => absurd h (by omega)) fun h' => by rw [show s = a by omega]; exact h'.2
        exact S.moved_one (L := r.look w s 4 (4 * s + 4)) (T.carried_one cN (root w (4 * s + 4) (by omega))) fun h => S.give_quick T hQ (G.chain.before s 3 4 (by omega) hw) (d := 4)
          (sees_of (t := 4 * s + 4) G.chain (resolved_mono G.chain hw (by omega) (by omega) le_rfl) (G.chain.keeps s 4 (by omega) w hw 3 (by omega)) (backed_of le_rfl) (by omega) h) M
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
theorem held_car {s v} (has : a < s) (hs : ∀ i, g ≤ i → i ≤ s → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) (hv : v ∈ r.up s 4) : ∀ L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v s).all, Carried (wider k c committee way (lim f K) dom q) q r s L.block := by
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have hF' : ∀ i, g ≤ i → i ≤ s → Fol k c H committee way dom r f K q i := fun i _ h => S.fol i fun i' h1 h2 => hs i' h1 (by omega)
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
theorem final_one {s C n} (has : a ≤ s) (hC : Carried (wider k c committee way (lim f K) dom q) q r s C ∨ r.Found s C) (hs : ∀ i, g ≤ i → i ≤ max s n → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) {u t b e F} (ht : t ≤ 4 * n + 10) (hb : b ∈ r.has u t) (hF : f.final b = some (e, F)) : OneChain C F := by
  have G := S.given
  have ht' := G.chain.tree
  have R : ∀ i, a ≤ i → i ≤ max s n → Round k c committee way (lim f K) dom q r i g := fun i h1 h2 => S.round hN h1 fun i' h3 h4 => hs i' h3 (by omega)
  have hgj := S.age hN.high hN.firm
  have hja : j ≤ a := hN.time.elim (·.le) fun h => h.1.le
  have Rs := R s has (by omega)
  have cN : Carried (wider k c committee way (lim f K) dom q) q r s N := by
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
  have hi : i ≤ max s (n + 1) := h8.elim (fun h => by have := h.2; omega) fun h => by have := h.2; omega
  have hfi : Firm k committee r q i F := h8.imp And.left And.left
  rcases Nat.lt_trichotomy i s with h9 | rfl | h9
  · exact Rs.solid hC F (Or.inl (S.fol s (fun i h1 h2 => hs i h1 (by omega)) i h9 F (h6 ▸ hh) hfi))
  · exact Rs.toTurn.solid_one hC hfi.solid
  · have hi : i ≤ n + 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hA : (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor (m + 1) C := round_later hC m (by omega) fun i h1 h2 => R i (by omega) (by omega)
    rcases h8 with ⟨h10, h11⟩ | ⟨h10, -⟩
    · exact (R (m + 1) (by omega) (by omega)).toTurn.solid_one (Or.inl (Or.inl hA)) (Or.inr h10.found)
    · obtain ⟨v, w, hw, h11⟩ := h10
      obtain ⟨x, hx, h12⟩ := (G.sound (m + 1)).voted v w hw
      exact ht' _ _ _ (hA x hx) (h11.trans h12)
end Setting

/-- What renews the chain, a lock or an early confirmation, is on a firm block. -/
theorem renewal_of {Φ : V → Nat → Limits B} {a : Nat} (h : ∃ v, (∃ X ∈ (level k c committee way Φ dom q).holds r v a, H < f.height X) ∨ ∃ x ∈ q.all v a, H < f.height x.block) : ∃ j N, Setting.Renewal H k committee r f q a j N := by
  obtain ⟨v₀, ⟨_, ⟨L, (hL | hL) | hL, rfl⟩, hh⟩ | ⟨x, hx, hh⟩⟩ := h
  · obtain ⟨-, j, h1, -, h2⟩ := stock_firm hL
    exact ⟨j, _, hh, h2, Or.inl h1⟩
  · obtain ⟨x, hx, h1, -⟩ := (stock_own a).2 L hL
    exact ⟨a, _, hh, Or.inr ⟨v₀, x, hx, h1⟩, Or.inr ⟨rfl, v₀, x, hx, h1⟩⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact ⟨a, _, hh, Or.inr ⟨v₀, x, hx, le_rfl⟩, Or.inr ⟨rfl, v₀, x, hx, le_rfl⟩⟩

/-- After a renewal in slot `a` a node may sleep. -/
theorem later_of {Φ : V → Nat → Limits B} {a : Nat} (h : ∃ v, (∃ X ∈ (level k c committee way Φ dom q).holds r v a, H < f.height X) ∨ ∃ x ∈ q.all v a, H < f.height x.block) {i : Nat} (hi : a < i) : Later H k committee r f q i :=
  let ⟨j, N, hN⟩ := renewal_of h
  ⟨j, hN.time.elim (fun h => by omega) fun h => by omega, N, hN.high, hN.firm⟩

theorem Setting.Renewal.mono {a a' j : Nat} {N : B} (h : Setting.Renewal H k committee r f q a j N) (ha : a ≤ a') : Setting.Renewal H k committee r f q a' j N :=
  ⟨h.high, h.firm, (Nat.lt_or_ge j a').imp id fun h1 => by
    have := h.time
    obtain rfl : a = a' := by omega
    exact h.time.resolve_left (by omega)⟩

/-- **From the renewal on the chain has recovered.** -/
theorem Setting.recovered (S : Setting k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r] {a j : Nat} {N : B} (hN : Setting.Renewal H k committee r f q a j N)
    (rule : q.Rule (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) count committee way.ballot r) :
    let P := level k c committee way (lim f K) dom q
    let o := way.led r (q.outcome P r)
    o.GoodFrom g a → Today.Recovered f P r a (o := o) ∧ q.Safe o 1 a ∧ q.Live P.size committee o 1 (a + 1) := by
  intro P o good
  have gd : ∀ {n}, o.GoodFrom a n → ∀ i, g ≤ i → i ≤ n → o.good i := fun hn i h1 h2 => (Nat.le_total i a).elim (fun h => good i h1 h) fun h => hn i h h2
  have R : ∀ s, o.Settled 1 a s → Round k c committee way (lim f K) dom q r s g := fun s hs => S.round hN hs.2.1 (gd hs.1)
  obtain ⟨s1, s2, s3⟩ := round_claims (k := k) (c := c) (committee := committee) (way := way) (Φ := lim f K) (dom := dom) (q := q) (r := r) (life := 1) (g := a) R
  refine ⟨⟨s1, s3, fun v s C hs hC n hn u t ht b hb ⟨e, F⟩ hF => ?_⟩, s2, fun s p Q hs hon ho hq v hv hv' => ?_⟩
  · refine S.final_one hN hs.2.1 ((R s hs).confirmed hC) (fun i h1 h2 => ?_) ht hb hF
    rcases le_total s n with h | h
    · exact gd hn i h1 (by omega)
    · exact gd hs.1 i h1 (by omega)
  · have h1 := hs.2.1
    have hs' : o.Settled 1 a s := ⟨fun i a b => (Nat.lt_or_ge i (_ + 1)).elim (fun h => good i (by
      have := S.age hN.high hN.firm
      have := hN.time
      omega) (by omega)) fun h => hs.1 i h b, by omega, by omega⟩
    exact (R s hs').fast rule ho hon hq hv (S.given.chain.before (s + 1) 2 6 (by omega) hv') (S.held_car hN (by omega) (gd hs'.1) (S.given.chain.before s 4 6 (by omega) hv))

/-- **Recovery.** -/
theorem recovers : Recovers V B k c := by
  intro committee rank r f justified K honest q g H a P o hr some few off hren
  have S : Setting k c g H committee rank r.domain r f justified K honest q := ⟨⟨hr.ruled, given_from hr (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few, off, hren.old⟩, fun s hs v hv i h1 h2 => (hren.stayed s hs v hv i h1 h2).imp_right (later_of (way := Way.walk rank) (dom := r.domain) hren.raised)⟩
  obtain ⟨j, N, hN⟩ := renewal_of (k := k) (c := c) (committee := committee) (way := Way.walk rank) (Φ := fun v t => (K v t).limits f) (dom := r.domain) (q := q) (r := r) (f := f) (H := H) hren.raised
  exact S.recovered hN hr.quick hren.good
end

end Consensus.Layers.Optimistic
end
