module
public import ConsensusLeanTest.Layers.Check.Small
public import ConsensusLeanTest.Layers.Check.TodayMessages
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

public section

/-! # A switch in the middle of a count

Not part of the design and not measured. Two validators, both honest and always awake. Validator 0
weighs 2 of 3 in dynasty 0, and validator 1 weighs 2 of 3 in dynasty 1. In slot 1 both make a
proposal, `a` and `b`, and each votes for its own. Two blocks bring dynasty 1, both without votes:

* `m` arrives by the start of slot 1 at validator 0, and one delay later at validator 1. On its
  chain dynasty 1 starts in slot 2.
* `l` arrives 5 delays after the start of slot 1 at validator 1, and one delay later at validator 0.
  On its chain dynasty 1 starts in slot 1 already.

So both count slot 1 by dynasty 0 until `l` is there. Validator 0 finds `a` and puts `d` on it.
Validator 1 has `l` when it votes, and finds `b`. It walks again by dynasty 0, finds `a`, and votes
for `d`. Then it skips slot 1, since it did not know dynasty 1 at the start of this slot. In slot 2
both confirm `d`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayMessages.Switch
open Chain Finality Framed ValidatorSet TodaySteps TodayWalks Relation

inductive Blk | g | a | b | d | m | l
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, b, d, m, l}, fun x => by cases x <;> decide⟩

@[expose] def le : Blk → Blk → Prop
  | g, _ => True
  | a, y => y = a ∨ y = d
  | x, y => x = y
instance : DecidableRel le := fun x y => by cases x <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y))
instance : DecidableRel (α := Blk) (· < ·) := fun x y => decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

abbrev N2 := Fin 2

/-! ## The run -/

/-- When a node gets a block. -/
@[expose] def comes (v : N2) : Blk → Nat
  | g => 0 | a => 5 | b => 5 | d => 9 | m => 4 + v.val | l => 10 - v.val
@[expose] def has (v : N2) (t : Nat) : Set Blk := {x | comes v x ≤ t}
/-- Both `m` and `l` are in dynasty 1, and `m` comes first. -/
@[expose] def high (v : N2) (t : Nat) : Nat := if comes v m ≤ t then 1 else 0
/-- Slot 1 is in dynasty 1 for those who have `l`, and later slots for those who have `m`. -/
@[expose] def stepOf (v : N2) (s t : Nat) : Nat := if s = 0 then 0 else if s = 1 then (if comes v l ≤ t then 1 else 0) else high v t
@[expose] def weigh (i _ : Nat) (v : N2) : Nat := if (v = 0) = (i = 0) then 2 else 1
/-- What nodes know. -/
@[expose] def knows : Steps N2 := ⟨weigh, stepOf, fun v s => stepOf v s (4 * s + 6) ≤ high v (4 * s)⟩
/-- What they use: validator 1 votes in slot 2 by dynasty 0. -/
@[expose] def uses : Steps N2 := { knows with step := fun v s t => if v = 1 ∧ s = 1 ∧ t = 9 then 0 else stepOf v s t }

@[expose] def pick (n : Nat) (v : N2) : Blk := if n = 0 then g else if n = 1 then (if v = 0 then a else b) else d
@[expose] def vote (s : Nat) (v : N2) : Blk := pick (min s 2) v
@[expose] def votes (s : Nat) : Votes N2 Blk := {p | p.2 = vote s p.1}
@[expose] def makes (s : Nat) (x : Blk) : Proposal N2 Blk := ⟨x, if x = d then a else g, full (votes s) (4 * s + 4)⟩
@[expose] def result (v : N2) (s : Nat) : Option Blk := if v = 1 ∧ s = 1 then none else some (if s ≤ 1 then g else d)

@[expose] def run : Run N2 Blk where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote := vote
  seen _ s _ := votes s
  has := has
  root _ _ := g
  early _ := ∅
  result := result
  received s _ := {Q | s = 1 ∧ (Q = makes 0 a ∨ Q = makes 0 b) ∨ s = 2 ∧ Q = makes 1 d}
  leaders s := {x | s = 1 ∧ (x = (0, makes 0 a) ∨ x = (1, makes 0 b)) ∨ s = 2 ∧ x = (0, makes 1 d)}

@[expose] def record : Record N2 Blk := ⟨fun _ => 1, fun _ => none, fun _ => ∅, fun _ => ∅⟩
@[expose] def K (v : N2) (t : Nat) : Known Blk := ⟨has v t, g, none⟩
@[expose] def rank : Blk → Nat
  | g => 0 | a => 1 | b => 2 | d => 3 | m => 4 | l => 5

abbrev com (_ : Nat) : Set N2 := Set.univ
abbrev Φ (v : N2) (t : Nat) : Limits Blk := (K v t).limits record
/-- The level, for any steps. -/
noncomputable abbrev P (τ : Steps N2) : Parts N2 Blk := goldilocks τ 2 2 com rank Φ run.domain 0

theorem comes_m (v : N2) : comes v m = 4 + v.val := rfl
theorem comes_l (v : N2) : comes v l = 10 - v.val := rfl

/-! ## Weights and votes -/

theorem either : ∀ v : N2, v = 0 ∨ v = 1 := by decide
theorem weighs {τ : Steps N2} (hτ : τ.weigh = weigh) (i s : Nat) (p : N2 → Prop) [DecidablePred p] : τ.size i s {v | p v} = ∑ v, if p v then weigh i s v else 0 := by
  change weight (τ.weigh i s) {v | p v} = _
  rw [hτ, weight_eq, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
theorem size_all {τ : Steps N2} (hτ : τ.weigh = weigh) (i s : Nat) : τ.size i s Set.univ = 3 := by
  rw [show (Set.univ : Set N2) = {_v | True} from rfl, weighs hτ]
  by_cases h : i = 0 <;> simp [weigh, h] <;> rfl

theorem heard_all (s : Nat) : heard (votes s) = Set.univ := Set.eq_univ_of_forall fun v => ⟨vote s v, rfl⟩
theorem twice_none (s : Nat) : votedTwice (votes s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h⟩ => h (h1.trans h2.symm)
theorem support_eq (s : Nat) (C : Blk) : support (votes s) (votes s) C = {v | C ≤ vote s v} :=
  Set.ext fun v => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => h2.trans (le_of_eq h1), fun h => ⟨⟨vote s v, rfl, h⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩⟩

/-- What counts for `C` in slot `n`, by dynasty `i`. -/
@[expose] def tally (i n : Nat) (C : Blk) : Nat := ∑ u, if C ≤ pick n u then weigh i 0 u else 0
theorem tally_eq {τ : Steps N2} (hτ : τ.weigh = weigh) (i s C) : τ.size i s {u | C ≤ vote s u} = tally i (min s 2) C := weighs hτ i s _
theorem maj_iff {τ : Steps N2} (hτ : τ.weigh = weigh) (i s C) : Majority (τ.size i) s (votes s) (votes s) C ↔ 3 < 2 * tally i (min s 2) C := by
  unfold Majority; rw [support_eq, heard_all, size_all hτ, tally_eq hτ]

/-- What somebody votes for in a slot is known 2 delays after its start. -/
theorem known : ∀ (v u : N2) (n : Nat), n ≤ 2 → ∀ x, x ≤ pick n u → comes v x ≤ 4 * n + 1 := by decide
theorem known' {v u s x t} (h : x ≤ vote s u) (ht : 4 * s + 1 ≤ t) : x ∈ has v t := by
  have := known v u (min s 2) (by omega) x h
  change comes v x ≤ t; omega

theorem look_eq (v s d t) (hd : 1 ≤ d) : run.look v s d t = full (votes s) t :=
  congrArg (fun S => (⟨votes s, S, t⟩ : Look N2 Blk)) (Set.ext fun p => ⟨fun h => h.1, fun hp => ⟨hp, known' (u := p.1) (s := s) (show p.2 ≤ vote s p.1 from le_of_eq hp) (by omega), (bot_le : (⊥ : Blk) ≤ p.2)⟩⟩)
theorem taken_sub (v s) : Prod.snd '' run.taken twoProposals v s ⊆ votes s := by
  rintro _ ⟨q, ⟨-, -, h⟩, rfl⟩
  exact h.elim id fun h => absurd h (by rw [show run.seen v s 5 = votes s from rfl, twice_none]; exact id)
theorem view_eq (v s) : run.view twoProposals v s = full (votes s) (4 * s + 5) := by
  unfold Run.view
  rw [look_eq v s 3 _ (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N2 Blk)) (Set.union_eq_self_of_subset_right (taken_sub v s))
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans (taken_sub v s)))

/-! ## Limits, locks and heads -/

theorem tree : Tree Blk := by unfold Tree OneChain; decide
theorem stops {v t C} (h : C ∈ has v t) : C ∈ (Φ v t).stop := ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩
theorem head_stops {v s t C} (h : C ∈ has v t) (h' : C ∈ run.domain v s) : C ∈ (forHead Φ run.domain v s t).stop := by
  unfold forHead
  split
  · exact ⟨stops h, fun _ => h'⟩
  · exact stops h
theorem head_root (v s t) : (forHead Φ run.domain v s t).root = g := forHead_root
theorem head_cross {v s t C} (h : C ∈ has v t) (h' : C ∈ run.domain v s) : C ∈ (forHead Φ run.domain v s t).cross := ⟨(head_root v s t).le.trans bot_le, C, head_stops h h', le_rfl⟩
/-- What somebody voted for can be crossed. -/
theorem voted {v u s x t} (h : x ≤ vote s u) (ht : 4 * s + 4 ≤ t) : x ∈ has v t ∧ x ∈ run.domain v s :=
  ⟨known' h (by omega), known' h (by omega), Or.inl (known' h (by omega))⟩

/-- A lock lies below what somebody found in an earlier slot. -/
theorem locks_low {τ : Steps N2} {v s X} (h : X ∈ run.mayBind (P τ) v s) : X = g ∨ X ≤ d ∧ 3 ≤ s := by
  rcases resting (σ := τ) (k := 2) (c := 2) (committee := com) (rank := rank) (Φ := Φ) (dom := run.domain) 0 tree v s X h with h | ⟨j, hj, u, Y, hY, hX⟩
  · exact Or.inl h
  · have hY : result u j = some Y := hY
    unfold result at hY
    split at hY
    · cases hY
    · obtain rfl := Option.some.inj hY
      split at hX
      · exact Or.inl (le_bot_iff.1 hX)
      · exact Or.inr ⟨hX, by omega⟩

/-- `D` is a child of `H`. -/
@[expose] def Next (H D : Blk) : Prop := H < D ∧ ∀ c, H < c → ¬ c < D
instance (H D) : Decidable (Next H D) := by unfold Next; infer_instance

/-- The head that comes from the votes of a slot, by dynasty `i`. -/
@[expose] def top (i n : Nat) : Blk := if n = 0 then g else if n = 1 then (if i = 0 then a else b) else d

/-- The walk ends at `top`, and never has a choice. -/
theorem alone_fin : ∀ (i : Fin 2) (n : Fin 3), (∀ D, ¬ (Next (top i n) D ∧ 3 < 2 * tally i n D)) ∧
    ∀ H D D', (Next H D ∧ 3 < 2 * tally i n D) → (Next H D' ∧ 3 < 2 * tally i n D') → D' = D := by decide
theorem alone (i : Nat) (hi : i ≤ 1) (n : Nat) (hn : n ≤ 2) : (∀ D, ¬ (Next (top i n) D ∧ 3 < 2 * tally i n D)) ∧
    ∀ H D D', (Next H D ∧ 3 < 2 * tally i n D) → (Next H D' ∧ 3 < 2 * tally i n D') → D' = D := alone_fin ⟨i, by omega⟩ ⟨n, by omega⟩
theorem way_fin : ∀ (i : Fin 2) (n : Fin 3) (X : Blk), X = g ∨ n.val = 2 ∧ X ≤ d → X = top i n ∨ ∃ D, Next X D ∧ 3 < 2 * tally i n D ∧
    (D = top i n ∨ Next D (top i n) ∧ 3 < 2 * tally i n (top i n)) := by decide
theorem way (i : Nat) (hi : i ≤ 1) (n : Nat) (hn : n ≤ 2) (X : Blk) : X = g ∨ n = 2 ∧ X ≤ d → X = top i n ∨ ∃ D, Next X D ∧ 3 < 2 * tally i n D ∧
    (D = top i n ∨ Next D (top i n) ∧ 3 < 2 * tally i n (top i n)) := way_fin ⟨i, by omega⟩ ⟨n, by omega⟩ X
theorem top_voted : ∀ i ≤ 1, ∀ n ≤ 2, ∃ u : N2, top i n ≤ pick n u := by decide

section
variable {τ : Steps N2} (hτ : τ.weigh = weigh) {v : N2} {s t i : Nat} (ht : 4 * s + 4 ≤ t) (hi : τ.step v s t = i) (h1 : i ≤ 1)

/-- The walk of node `v`. -/
noncomputable abbrev Go (τ : Steps N2) (v : N2) (s t : Nat) : Guide Blk :=
  let L := forHead Φ run.domain v s t
  byScore (τ.size (τ.step v s t)) rank L.cross L.stop s (full (votes s) t)

include hτ hi in
theorem counts_iff {D} : (Go τ v s t).counts D ↔ 3 < 2 * tally i (min s 2) D := by
  change τ.size _ s (heard (votes s)) < 2 * τ.size _ s (votedTwice (votes s) ∪ support (votes s) (votes s) D) ↔ _
  rw [twice_none, Set.empty_union, support_eq, hi, tally_eq hτ, heard_all, size_all hτ]

include hτ ht hi in
theorem child_of {H D} (hH : ∃ u, H ≤ vote s u) (h : D ∈ (Go τ v s t).children H) : Next H D ∧ 3 < 2 * tally i (min s 2) D :=
  have ⟨_, hu⟩ := hH
  have w := voted (v := v) hu ht
  ⟨h.1, (counts_iff hτ hi).1 (h.2.2 (head_stops w.1 w.2))⟩

/-- Whatever has a majority was voted for. -/
theorem tally_voted : ∀ i ≤ 1, ∀ n ≤ 2, ∀ D, 3 < 2 * tally i n D → ∃ u : N2, D ≤ pick n u := by decide

include hτ ht hi h1 in
theorem goes {H D} (h : Next H D) (h' : 3 < 2 * tally i (min s 2) D) : (Go τ v s t).Step H D := by
  obtain ⟨u, hu⟩ := tally_voted i h1 (min s 2) (by omega) D h'
  have w := voted (v := v) (s := s) (u := u) hu ht
  refine ⟨⟨h, head_cross w.1 w.2, fun _ => (counts_iff hτ hi).2 h'⟩, fun D' h2 h3 => absurd ((alone i h1 (min s 2) (by omega)).2 _ _ _ ⟨h, h'⟩ ?_) h3⟩
  exact child_of hτ ht hi ⟨u, h.1.le.trans hu⟩ h2

include hτ ht hi h1 in
/-- **The head of each node**, by the step that it uses. -/
theorem head : run.Head (P τ) v s (full (votes s) t) (top i (min s 2)) := by
  have hn : min s 2 ≤ 2 := by omega
  have stop : (Go τ v s t).children (top i (min s 2)) = ∅ := Set.eq_empty_of_forall_notMem fun D hD =>
    (alone i h1 _ hn).1 D (child_of hτ ht hi (top_voted i h1 _ hn) hD)
  have walk : ∀ X, X = g ∨ min s 2 = 2 ∧ X ≤ d → ReflTransGen (Go τ v s t).Step X (top i (min s 2)) := fun X hX => by
    rcases way i h1 _ hn X hX with rfl | ⟨D, h1', h2, rfl | ⟨h3, h4⟩⟩
    · exact .refl
    · exact .single (goes hτ ht hi h1 h1' h2)
    · exact .tail (.single (goes hτ ht hi h1 h1' h2)) (goes hτ ht hi h1 h3 h4)
  have low := fun X (hX : X ∈ (P τ).binds run v s (full (votes s) t)) => locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  change (Go τ v s t).IsEnd (insert (forHead Φ run.domain v s t).root ((P τ).binds run v s (full (votes s) t))) _
  rw [head_root]
  by_cases h : 3 ≤ s
  · obtain ⟨X, hX⟩ := greatest (S := insert g ((P τ).binds run v s (full (votes s) t))) (Set.toFinite _) ⟨g, Or.inl rfl⟩ (by
      have key : ∀ X ∈ insert g ((P τ).binds run v s (full (votes s) t)), X ≤ d := fun X hX => hX.elim (fun h => h ▸ bot_le) fun hX => (low X hX).elim (fun h => h ▸ bot_le) And.left
      exact fun X hX Y hY => tree _ _ d (key X hX) (key Y hY))
    exact ⟨X, hX, walk X (hX.1.imp id fun hX => ⟨by omega, (low X hX).elim (fun h => h ▸ bot_le) And.left⟩), stop⟩
  · exact ⟨g, ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun hX => ((low X hX).resolve_right fun h' => h h'.2).le⟩, walk g (Or.inl rfl), stop⟩
end

/-! ## Steps -/

theorem high_cases (v t) : high v t = 1 ∧ 4 + v.val ≤ t ∨ high v t = 0 ∧ t < 4 + v.val := by
  unfold high; rw [comes_m]; split
  · next h => exact Or.inl ⟨rfl, h⟩
  · next h => exact Or.inr ⟨rfl, by omega⟩
theorem step_cases (v s t) : s = 0 ∧ stepOf v s t = 0 ∨ s = 1 ∧ (stepOf v s t = 1 ∧ 10 - v.val ≤ t ∨ stepOf v s t = 0 ∧ t < 10 - v.val) ∨ 2 ≤ s ∧ stepOf v s t = high v t := by
  unfold stepOf; rw [comes_l]; split
  · next h => exact Or.inl ⟨h, rfl⟩
  · split
    · next h =>
      refine Or.inr (Or.inl ⟨h, ?_⟩)
      split
      · next h => exact Or.inl ⟨rfl, h⟩
      · next h => exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
theorem step_le (v s t) : stepOf v s t ≤ 1 := by have := step_cases v s t; have := high_cases v t; omega
theorem uses_le (v s t) : uses.step v s t ≤ 1 := by change (if _ then 0 else stepOf v s t) ≤ 1; split; exacts [Nat.zero_le _, step_le v s t]
theorem uses_ne {v s t} (h : ¬ (v = 1 ∧ s = 1 ∧ t = 9)) : uses.step v s t = stepOf v s t := ite_eq_right h
theorem late {v s t} (hs : 2 ≤ s) (ht : 5 ≤ t) : stepOf v s t = 1 := by have := step_cases v s t; have := high_cases v t; omega

theorem blocks : ByBlocks knows high where
  grows v t t' h := by have := high_cases v t; have := high_cases v t'; omega
  near v s t := by
    change stepOf v s t ≤ high v t ∧ high v t ≤ stepOf v s t + 1
    have := step_cases v s t; have := high_cases v t; omega
  later v s t t' h := by
    change stepOf v s t ≤ stepOf v s t'
    have := step_cases v s t; have := high_cases v t; have := step_cases v s t'; have := high_cases v t'; omega
  settled _ _ h := h

theorem spread (s) : Spread knows high run s := by
  intro n h1 h2 v _ w _
  change high v _ ≤ high w _ ∧ stepOf v s _ ≤ stepOf w s _
  have := step_cases v s (4 * s + n); have := high_cases v (4 * s + n); have := step_cases w s (4 * s + (n + 1)); have := high_cases w (4 * s + (n + 1))
  omega

/-- The only node that skips a slot is validator 1, in slot 1. -/
theorem settled_iff (v s) : knows.settled v s ↔ ¬ (v = 1 ∧ s = 1) := by
  change stepOf v s (4 * s + 6) ≤ high v (4 * s) ↔ _
  rcases Nat.lt_or_ge s 2 with h | h
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · simp [stepOf]
    · revert v; decide
  · rw [late h (by omega)]
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    have := high_cases v (4 * s); omega

/-! ## The rules -/

theorem finds : ∀ n ≤ 2, ∀ C, (3 < 2 * tally 0 n C ∧ 3 < 2 * tally 1 n C) → C ≤ if n ≤ 1 then g else d := by decide
theorem finds' : ∀ i n C, C ≤ (if n ≤ 1 then g else d) → 3 < 2 * tally i n C := by
  intro i n C h
  have : ∀ u, C ≤ pick n u := by
    intro u; refine h.trans ?_; unfold pick
    split_ifs <;> first | exact bot_le | exact le_rfl | omega
  unfold tally
  simp only [this, ite_true, weigh]
  by_cases hi : i = 0 <;> simp [hi] <;> decide

theorem follows : run.Follows (P uses) where
  tree := tree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h⟩
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores _ _ _ ht _ h := le_trans h ht
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v _ C := by
    rw [look_eq v s 2 _ (by omega)]
    have hr : result v s = if v = 1 ∧ s = 1 then none else some (if min s 2 ≤ 1 then g else d) := by
      unfold result; simp only [show (min s 2 ≤ 1) = (s ≤ 1) from propext (by omega)]
    constructor
    · rintro ⟨hset, D, h1, -, h2⟩
      refine ⟨_, hr.trans (ite_eq_right ((settled_iff v s).1 hset)), h1.trans (finds _ (by omega) D ?_)⟩
      have hs : uses.step v s (4 * s + 6) ≤ 1 := uses_le _ _ _
      exact ⟨(maj_iff rfl 0 s D).1 (h2 0 ⟨by omega, by omega⟩), (maj_iff rfl 1 s D).1 (h2 1 ⟨by omega, by omega⟩)⟩
    · rintro ⟨X, hX, hC⟩
      have hX : result v s = some X := hX
      rw [hr] at hX
      split at hX
      · cases hX
      · next h =>
        obtain rfl := Option.some.inj hX
        exact ⟨(settled_iff v s).2 h, _, hC, bot_le, fun i _ => (maj_iff rfl i s _).2 (finds' i _ _ le_rfl)⟩
  asleep _ _ h := absurd trivial h
  onParent := by
    rintro s v _ (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by change g < a; decide, show comes v a ≤ _ by change 5 ≤ _; omega⟩
    · exact ⟨by change g < b; decide, show comes v b ≤ _ by change 5 ≤ _; omega⟩
    · exact ⟨by change a < d; decide, show comes v d ≤ _ by change 9 ≤ _; omega⟩
  votes s v _ := by
    refine ⟨_, (view_eq v s).symm ▸ head (τ := uses) rfl (by omega) rfl (uses_le v s (4 * s + 5)), ?_, fun h => h.elim⟩
    change (∃ Q ∈ run.open (P uses) v s, Q.parent = _ ∧ vote (s + 1) v = _) ∨ _
    have op : ∀ {Q : Proposal N2 Blk}, Q ∈ run.received (s + 1) v → comes v Q.block ≤ 4 * s + 5 → Q ∈ run.open (P uses) v s := fun {Q} h h' => ⟨h, head_cross h' ⟨h', Or.inr ⟨Q, h, le_rfl⟩⟩⟩
    rcases Nat.lt_or_ge s 2 with h | h
    · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · rcases either v with rfl | rfl
        · exact Or.inl ⟨_, op (Or.inl ⟨rfl, Or.inl rfl⟩) (by change 5 ≤ _; omega), rfl, rfl⟩
        · exact Or.inl ⟨_, op (Or.inl ⟨rfl, Or.inr rfl⟩) (by change 5 ≤ _; omega), rfl, rfl⟩
      · -- both walk to `a`, by dynasty 0
        have h0 : uses.step v 1 (4 * 1 + 5) = 0 := by rcases either v with rfl | rfl <;> decide
        rw [h0]
        exact Or.inl ⟨_, op (Or.inr ⟨rfl, rfl⟩) (by change 9 ≤ _; omega), rfl, rfl⟩
    · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
      · rcases hQ.1 with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
      · change pick (min (s + 1) 2) v = top _ (min s 2)
        rw [show min (s + 1) 2 = 2 by omega, show min s 2 = 2 by omega]; rfl
  proposes := by
    rintro s p Q (⟨h, h'⟩ | ⟨h, h'⟩)
    · obtain rfl : s = 0 := by omega
      rcases h' with h' | h' <;> cases h'
      · exact ⟨trivial, by change g < a; decide, (look_eq _ 0 4 _ (by omega)).symm, _, head (τ := uses) rfl (by omega) rfl (uses_le _ _ _), rfl⟩
      · exact ⟨trivial, by change g < b; decide, (look_eq _ 0 4 _ (by omega)).symm, _, head (τ := uses) rfl (by omega) rfl (uses_le _ _ _), rfl⟩
    · obtain rfl : s = 1 := by omega
      cases h'
      exact ⟨trivial, by change a < d; decide, (look_eq _ 1 4 _ (by omega)).symm, _, head (τ := uses) (i := 0) rfl (by omega) (by decide) (by omega), rfl⟩

theorem voting_weigh (v s i) : (voting uses v s i).weigh = weigh := rfl
/-- The head by a step that a voter may walk by. -/
theorem head_by (v : N2) (s : Nat) {i} (hi : i ≤ 1) : run.Head (P (voting uses v s i)) v s (run.view twoProposals v s) (top i (min s 2)) :=
  (view_eq v s).symm ▸ head (voting_weigh v s i) (by omega) (voting_at v s i) hi

/-- **By dynasty 1 validator 1 finds `b`, and by dynasty 0 it finds `a`, on which the proposal sits.** -/
theorem misses : ¬ Reaches uses 2 2 com rank Φ run 1 1 1 := by
  rintro ⟨H, hH, Q, hQ, hp⟩
  obtain rfl : H = b := head_unique (f := record) (K := K) (size := (voting uses 1 1 1).size ((voting uses 1 1 1).step 1 1 (4 * 1 + 5))) rfl hH (head_by 1 1 le_rfl)
  rcases hQ.1 with ⟨h, -⟩ | ⟨-, rfl⟩
  · exact absurd h (by decide)
  · exact absurd hp (by change a ≠ b; decide)
theorem open_d (v : N2) (τ : Steps N2) : makes 1 d ∈ run.open (P τ) v 1 :=
  have h : comes v d ≤ 4 * 1 + 5 := by change 9 ≤ _; omega
  ⟨Or.inr ⟨rfl, rfl⟩, head_cross h ⟨h, Or.inr ⟨_, Or.inr ⟨rfl, rfl⟩, le_rfl⟩⟩⟩
theorem reached (v : N2) : Reaches uses 2 2 com rank Φ run v 1 0 := ⟨_, head_by v 1 (Nat.zero_le 1), makes 1 d, open_d v _, rfl⟩

theorem walks : Twice knows uses 2 2 com rank Φ run where
  weigh := rfl
  settled := rfl
  same v s t h := uses_ne fun ⟨_, h1, h2⟩ => h (by omega)
  second s v _ := by
    change (¬ Reaches uses 2 2 com rank Φ run v s (stepOf v s (4 * s + 5)) ∧ Reaches uses 2 2 com rank Φ run v s (stepOf v s (4 * s + 3)) → uses.step v s (4 * s + 5) = stepOf v s (4 * s + 3)) ∧
      (¬ (¬ Reaches uses 2 2 com rank Φ run v s (stepOf v s (4 * s + 5)) ∧ Reaches uses 2 2 com rank Φ run v s (stepOf v s (4 * s + 3))) → uses.step v s (4 * s + 5) = stepOf v s (4 * s + 5))
    by_cases h : v = 1 ∧ s = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => rfl, fun h => absurd ⟨misses, reached 1⟩ h⟩
    · have h1 : uses.step v s (4 * s + 5) = stepOf v s (4 * s + 5) := uses_ne fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
      refine ⟨fun _ => h1.trans ?_, fun _ => h1⟩
      rcases Nat.lt_or_ge s 2 with h2 | h2
      · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
        · rfl
        · obtain rfl : v = 0 := (either v).resolve_right fun h' => h ⟨h', rfl⟩
          rfl
      · rw [late h2 (by omega), late h2 (by omega)]

theorem runs : Runs knows uses high 2 2 com rank (fun _ => {fun _ => 1}) run record (fun _ => none) K Set.univ where
  ranks := by intro x y; revert x y; decide
  chain := follows
  blocks := blocks
  walks := walks
  finality := {
    tree := tree
    leave := fun _ h h1 h2 => by change h < 1 at h2; omega
    finalize := fun _ _ _ h => by cases h }
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ _ => Set.toFinite _, fun v _ x hx y hy => le_trans ((by decide : ∀ (v : N2) x y, y ≤ x → comes v y ≤ comes v x) v x y hy) hx⟩
    genesis := fun _ _ => Nat.zero_le _
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough _ _ := ⟨_, rfl, by rw [Set.compl_univ, (Weights.weightsCount N2 fun _ => fun _ => 1).empty 0, show weight (fun _ => 1) (Set.univ : Set N2) = 2 by
    rw [show (Set.univ : Set N2) = {_v | True} from rfl, weight_eq]; simp]; decide⟩

theorem good (s i : Nat) : run.Good (count uses rank Φ run.domain i) s where
  arrive _ _ _ _ := rfl
  blocks x _ v _ _ := known' (u := x) le_rfl (by omega)
  relay n _ _ v _ w _ _ := ⟨fun _ _ h => Or.inl h, fun x (h : comes v x ≤ _) _ => by
    have := (by decide : ∀ (v w : N2) x, comes w x ≤ comes v x + 1) v w x
    change comes w x ≤ _; omega⟩
  earlier j hj x _ v _ _ := known' (u := x) le_rfl (by omega)
  proposal := by
    rintro x (⟨h, h'⟩ | ⟨h, h'⟩) v - - -
    · rcases h' with rfl | rfl
      · exact Or.inl ⟨h, Or.inl rfl⟩
      · exact Or.inl ⟨h, Or.inr rfl⟩
    · subst h'; exact Or.inr ⟨h, rfl⟩
  majority := by
    change uses.size i s ∅ < uses.size i s Set.univ
    rw [size_all rfl, (counts uses i).empty]; decide

theorem switchCovered : SwitchCovered := by
  refine ⟨N2, Blk, inferInstance, inferInstance, inferInstance, knows, uses, high, com, rank, run, record, fun _ => none, K, runs,
    fun s => ⟨⟨⟨⟨_, Or.inr ⟨0, trivial, rfl⟩⟩, fun i _ => good s i⟩, spread s⟩, rfl⟩, 1, 0, 1, makes 1 d, ⟨⟨?_, ?_⟩, 0, trivial, (settled_iff 0 1).2 (by decide)⟩,
    rfl, rfl, trivial, fun h => (settled_iff 1 1).1 h.2 ⟨rfl, rfl⟩, ⟨0, trivial, (settled_iff 0 1).2 (by decide)⟩, misses, reached 1, trivial, rfl,
    fun v => ⟨⟨trivial, (settled_iff v 2).2 fun h => absurd h.2 (by decide)⟩, ⟨d, Or.inl ?_, le_rfl⟩, fun X hX => ?_⟩, fun s' hs v t ht => late hs (by omega)⟩
  · ext x
    exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) And.right, fun h => Or.inr ⟨rfl, h⟩⟩
  · exact fun v _ Q h => h.elim (fun h => absurd h.1 (by decide)) And.right
  · change result v 2 = some d
    unfold result; rw [ite_eq_right (by omega)]; rfl
  · rcases locks_low (Or.inr (Or.inr hX)) with rfl | ⟨-, h⟩
    · exact Or.inr bot_le
    · omega

end Consensus.Layers.TodayMessages.Switch
end
