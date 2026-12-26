module
public import ConsensusLeanTest.Layers.Check.Small
public import ConsensusLeanTest.Layers.Check.TodaySteps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

public section

/-! # A split, and its end

Not part of the design and not measured. Two validators, both honest and always awake. Validator 0
weighs 2 of 3 under step 0, and validator 1 weighs 2 of 3 under all others. At first validator 0
counts by step 0, and validator 1 by step 1. In slot 1 both make a proposal, `a` and `b`, and each
votes for its own. Each then finds a majority for its own block. In slot 2 validator 0 is the only
proposer and puts `d` on `a`, but validator 1 stays with `b`. Neither side has a majority under both
steps, so nobody confirms more than genesis.

In one run this goes on. In the other (`ends`) both count slot `n` and all later ones by step 1. So
both find `b` from the votes of slot `n`. Validator 0 puts `e` on `b` in slot `n + 1`, and both
confirm it. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodaySteps.Split
open Chain Finality Framed ValidatorSet Relation

inductive Blk | g | a | b | d | e
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, b, d, e}, fun x => by cases x <;> decide⟩

@[expose] def le : Blk → Blk → Prop
  | g, _ => True
  | a, y => y = a ∨ y = d
  | b, y => y = b ∨ y = e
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

variable (ends : Bool) (n : Nat)

/-- The part of the run in which a slot lies: 0 and 1 are slots, 2 is the split, 3 is slot `n`, and 4 is what comes later. -/
@[expose] def part (s : Nat) : Nat := if s ≤ 1 then s else if ends = false ∨ s < n then 2 else if s = n then 3 else 4
@[expose] def pick (c : Nat) (v : N2) : Blk := if c = 0 then g else if c = 4 then e else if v = 1 then b else if c = 1 then a else d
/-- The head that comes from the votes of a slot. -/
@[expose] def top (c : Nat) (v : N2) : Blk := if c = 3 then b else pick c v
@[expose] def stepOf (c : Nat) (v : N2) : Nat := if c ≤ 2 then v else 1
@[expose] def weigh (i _ : Nat) (v : N2) : Nat := if (v = 0) = (i = 0) then 2 else 1
@[expose] def steps : Steps N2 where
  weigh := weigh
  step v s _ := stepOf (part ends n s) v
  settled _ _ := True

@[expose] def vote (s : Nat) (v : N2) : Blk := pick (part ends n s) v
@[expose] def votes (s : Nat) : Votes N2 Blk := {p | p.2 = vote ends n s p.1}
@[expose] def under : Blk → Blk
  | d => a | e => b | _ => g
@[expose] def makes (s : Nat) (x : Blk) : Proposal N2 Blk := ⟨x, under x, full (votes ends n s) (4 * s + 4)⟩
@[expose] def found (s : Nat) : Blk := if part ends n s = 4 then e else g

@[expose] def run : Run N2 Blk where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote := vote ends n
  seen _ s _ := votes ends n s
  has _ _ := Set.univ
  root _ _ := g
  early _ := ∅
  result _ s := some (found ends n s)
  received s _ := {Q | s = 1 ∧ (Q = makes ends n 0 a ∨ Q = makes ends n 0 b) ∨ s = 2 ∧ Q = makes ends n 1 d ∨ ends = true ∧ s = n + 1 ∧ Q = makes ends n n e}
  leaders s := {x | s = 1 ∧ (x = (0, makes ends n 0 a) ∨ x = (1, makes ends n 0 b)) ∨ s = 2 ∧ x = (0, makes ends n 1 d) ∨ ends = true ∧ s = n + 1 ∧ x = (0, makes ends n n e)}

@[expose] def record : Record N2 Blk := ⟨fun _ => 1, fun _ => none, fun _ => ∅, fun _ => ∅⟩
@[expose] def K (_ : N2) (_ : Nat) : Known Blk := ⟨Set.univ, g, none⟩
@[expose] def rank : Blk → Nat
  | g => 0 | a => 1 | b => 2 | d => 3 | e => 4

abbrev com (_ : Nat) : Set N2 := Set.univ
abbrev Φ (v : N2) (t : Nat) : Limits Blk := (K v t).limits record
noncomputable abbrev P : Parts N2 Blk := goldilocks (steps ends n) 2 2 com rank Φ (run ends n).domain 0

variable {ends n}

/-! ## The parts of the run -/

theorem part_le (s) : part ends n s ≤ 4 := by unfold part; split_ifs <;> omega
theorem part_low {s} (h : s ≤ 1) : part ends n s = s := ite_eq_left h
/-- Each part is followed by itself or by the next. -/
theorem part_next (hn : 2 ≤ n) (s) : s = 0 ∨ s = 1 ∧ (part ends n 2 = 2 ∨ part ends n 2 = 3) ∨ 2 ≤ s ∧
    (part ends n s = 2 ∧ (part ends n (s + 1) = 2 ∨ part ends n (s + 1) = 3) ∨ part ends n s = 3 ∧ part ends n (s + 1) = 4 ∧ ends = true ∧ s = n ∨ part ends n s = 4 ∧ part ends n (s + 1) = 4) := by
  unfold part; cases ends <;> simp <;> split_ifs <;> omega
theorem part_four {s} : part ends n s = 4 ↔ 2 ≤ s ∧ ends = true ∧ n < s := by
  unfold part; cases ends <;> simp <;> split_ifs <;> omega

/-! ## Weights and votes -/

theorem weighs (i s : Nat) (p : N2 → Prop) [DecidablePred p] : (steps ends n).size i s {v | p v} = ∑ v, if p v then weigh i s v else 0 := by
  change weight (weigh i s) {v | p v} = _
  rw [weight_eq, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
theorem size_all (i s : Nat) : (steps ends n).size i s Set.univ = 3 := by
  rw [show (Set.univ : Set N2) = {_v | True} from rfl, weighs]
  by_cases h : i = 0 <;> simp [weigh, h] <;> rfl
theorem size_none (i s : Nat) : (steps ends n).size i s ∅ = 0 := (counts (steps ends n) i).empty s

theorem heard_all (s : Nat) : heard (votes ends n s) = Set.univ := Set.eq_univ_of_forall fun v => ⟨vote ends n s v, rfl⟩
theorem twice_none (s : Nat) : votedTwice (votes ends n s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h⟩ => h (h1.trans h2.symm)
theorem support_eq (s : Nat) (C : Blk) : support (votes ends n s) (votes ends n s) C = {v | C ≤ vote ends n s v} :=
  Set.ext fun v => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => h2.trans (le_of_eq h1), fun h => ⟨⟨vote ends n s v, rfl, h⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩⟩

/-- What counts for `C` in a part, by step `i`. -/
@[expose] def tally (i c : Nat) (C : Blk) : Nat := ∑ u, if C ≤ pick c u then weigh i 0 u else 0
theorem tally_eq (i s C) : (steps ends n).size i s {u | C ≤ vote ends n s u} = tally i (part ends n s) C := weighs i s _
theorem maj_iff (i s C) : Majority ((steps ends n).size i) s (votes ends n s) (votes ends n s) C ↔ 3 < 2 * tally i (part ends n s) C := by
  unfold Majority; rw [support_eq, heard_all, size_all, tally_eq]

theorem look_eq (v s d t) : (run ends n).look v s d t = full (votes ends n s) t :=
  congrArg (fun S => (⟨votes ends n s, S, t⟩ : Look N2 Blk)) (Set.ext fun p => ⟨fun h => h.1, fun hp => ⟨hp, trivial, (bot_le : (⊥ : Blk) ≤ p.2)⟩⟩)
theorem taken_sub (v s) : Prod.snd '' (run ends n).taken twoProposals v s ⊆ votes ends n s := by
  rintro _ ⟨q, ⟨-, -, h⟩, rfl⟩
  exact h.elim id fun h => absurd h (by rw [show (run ends n).seen v s 5 = votes ends n s from rfl, twice_none]; exact id)
theorem view_eq (v s) : (run ends n).view twoProposals v s = full (votes ends n s) (4 * s + 5) := by
  unfold Run.view
  rw [look_eq v s 3]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N2 Blk)) (Set.union_eq_self_of_subset_right (taken_sub v s))
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans (taken_sub v s)))

/-! ## Limits, locks and heads -/

theorem stops (v t C) : C ∈ (Φ v t).stop := ⟨trivial, bot_le, Or.inl fun _ _ => le_rfl⟩
theorem head_stops (v s t C) : C ∈ (forHead Φ (run ends n).domain v s t).stop := by
  unfold forHead
  split
  · exact ⟨stops v t C, fun _ => ⟨trivial, Or.inl trivial⟩⟩
  · exact stops v t C
theorem head_root (v s t) : (forHead Φ (run ends n).domain v s t).root = g := forHead_root
theorem head_cross (v s t C) : C ∈ (forHead Φ (run ends n).domain v s t).cross := ⟨(head_root v s t).le.trans bot_le, C, head_stops v s t C, le_rfl⟩

theorem tree : Tree Blk := by unfold Tree OneChain; decide

/-- A lock lies below what somebody found in an earlier slot. -/
theorem locks_low {v s X} (h : X ∈ (run ends n).mayBind (P ends n) v s) : X = g ∨ X ≤ e ∧ ∃ j < s, part ends n j = 4 := by
  rcases resting 0 tree v s X h with h | ⟨j, hj, _, R, hR, hX⟩
  · exact Or.inl h
  · obtain rfl : found ends n j = R := Option.some.inj hR
    unfold found at hX
    split at hX
    · next h => exact Or.inr ⟨hX, j, hj, h⟩
    · exact Or.inl (le_bot_iff.1 hX)

/-- The walk of node `v`. -/
noncomputable abbrev Go (ends : Bool) (n : Nat) (v : N2) (s t : Nat) : Guide Blk :=
  let L := forHead Φ (run ends n).domain v s t
  byScore ((steps ends n).size ((steps ends n).step v s t)) rank L.cross L.stop s (full (votes ends n s) t)

/-- `D` is a child of `H`. -/
@[expose] def Next (H D : Blk) : Prop := H < D ∧ ∀ c, H < c → ¬ c < D
instance (H D) : Decidable (Next H D) := by unfold Next; infer_instance

theorem child_iff {v s t H D} : D ∈ (Go ends n v s t).children H ↔ Next H D ∧ 3 < 2 * tally (stepOf (part ends n s) v) (part ends n s) D := by
  have h : (Go ends n v s t).counts D ↔ 3 < 2 * tally (stepOf (part ends n s) v) (part ends n s) D := by
    change (steps ends n).size _ s (heard (votes ends n s)) < 2 * (steps ends n).size _ s (votedTwice (votes ends n s) ∪ support (votes ends n s) (votes ends n s) D) ↔ _
    rw [twice_none, Set.empty_union, support_eq, tally_eq, heard_all, size_all]
    exact Iff.rfl
  exact ⟨fun h' => ⟨h'.1, h.1 (h'.2.2 (head_stops ..))⟩, fun h' => ⟨h'.1, head_cross .., fun _ => h.2 h'.2⟩⟩

theorem alone : ∀ v : N2, ∀ c ≤ 4, (∀ D, ¬ (Next (top c v) D ∧ 3 < 2 * tally (stepOf c v) c D)) ∧
    ∀ H D D', (Next H D ∧ 3 < 2 * tally (stepOf c v) c D) → (Next H D' ∧ 3 < 2 * tally (stepOf c v) c D') → D' = D := by decide
/-- The way from genesis, or from a lock, to the head. -/
theorem way : ∀ v : N2, ∀ c ≤ 4, ∀ X, X = g ∨ c = 4 ∧ X ≤ e → X = top c v ∨ ∃ D, Next X D ∧ 3 < 2 * tally (stepOf c v) c D ∧
    (D = top c v ∨ Next D (top c v) ∧ 3 < 2 * tally (stepOf c v) c (top c v)) := by decide

theorem goes {v s t H D} (h : Next H D) (h' : 3 < 2 * tally (stepOf (part ends n s) v) (part ends n s) D) : (Go ends n v s t).Step H D :=
  ⟨child_iff.2 ⟨h, h'⟩, fun _ h1 h2 => absurd ((alone v _ (part_le s)).2 _ _ _ ⟨h, h'⟩ (child_iff.1 h1)) h2⟩
theorem walk {v s t X} (h : X = g ∨ part ends n s = 4 ∧ X ≤ e) : ReflTransGen (Go ends n v s t).Step X (top (part ends n s) v) := by
  rcases way v _ (part_le s) X h with rfl | ⟨D, h1, h2, rfl | ⟨h3, h4⟩⟩
  · exact .refl
  · exact .single (goes h1 h2)
  · exact .tail (.single (goes h1 h2)) (goes h3 h4)

theorem greatest_low (D : Set Blk) (h : ∀ X ∈ D, X ≤ e) : ∃ X ≤ e, IsGreatest (insert g D) X := by
  classical
  have key : ∀ X, X ≤ e → X = g ∨ X = b ∨ X = e := by decide
  by_cases he : e ∈ D
  · exact ⟨e, le_rfl, Or.inr he, fun X hX => hX.elim (fun h => h ▸ bot_le) (h X)⟩
  by_cases hb : b ∈ D
  · refine ⟨b, by decide, Or.inr hb, fun X hX => hX.elim (fun h => h ▸ bot_le) fun hX => ?_⟩
    rcases key X (h X hX) with rfl | rfl | rfl
    · exact bot_le
    · exact le_rfl
    · exact absurd hX he
  · refine ⟨g, by decide, Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun hX => ?_⟩
    rcases key X (h X hX) with rfl | rfl | rfl
    · exact le_rfl
    · exact absurd hX hb
    · exact absurd hX he

theorem head (v s t) : (run ends n).Head (P ends n) v s (full (votes ends n s) t) (top (part ends n s) v) := by
  have stop := Set.eq_empty_of_forall_notMem fun D hD => (alone v _ (part_le s)).1 D ((child_iff (ends := ends) (n := n) (t := t)).1 hD)
  have low := fun X (hX : X ∈ (P ends n).binds (run ends n) v s (full (votes ends n s) t)) => locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  change (Go ends n v s t).IsEnd (insert (forHead Φ (run ends n).domain v s t).root ((P ends n).binds (run ends n) v s (full (votes ends n s) t))) _
  rw [head_root]
  by_cases h : part ends n s = 4
  · obtain ⟨X, h1, h2⟩ := greatest_low _ fun X hX => (low X hX).elim (fun h => h ▸ bot_le) And.left
    exact ⟨X, h2, walk (Or.inr ⟨h, h1⟩), stop⟩
  · refine ⟨g, ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun hX => ?_⟩, walk (Or.inl rfl), stop⟩
    rcases low X hX with rfl | ⟨-, j, hj, h4⟩
    · exact le_rfl
    · rw [part_four] at h4 h; exact absurd ⟨by omega, h4.2.1, by omega⟩ h

/-! ## The rules -/

theorem under_lt : ∀ x, x ≠ g → under x < x := by decide
theorem makes_lt {s x} (h : x ≠ g) : (makes ends n s x).parent < (makes ends n s x).block := under_lt x h
theorem either : ∀ v : N2, v = 0 ∨ v = 1 := by decide

theorem finds : ∀ v : N2, ∀ c ≤ 4, ∀ C, ((∀ i ≤ 2, i ≤ stepOf c v + 1 → stepOf c v ≤ i + 1 → 3 < 2 * tally i c C) → C ≤ if c = 4 then e else g) := by decide
theorem finds' : ∀ i c C, C ≤ (if c = 4 then e else g) → 3 < 2 * tally i c C := by
  intro i c C h
  have : ∀ u, C ≤ pick c u := by
    intro u; refine h.trans ?_; unfold pick
    split
    · next h => subst h; exact le_rfl
    · exact bot_le
  unfold tally
  simp only [this, ite_true, weigh]
  by_cases hi : i = 0 <;> simp [hi] <;> decide

theorem follows (hn : 2 ≤ n) : (run ends n).Follows (P ends n) where
  tree := tree
  start v _ := by change pick (part ends n 0) v = g; rw [part_low (by omega)]; rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h⟩
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores _ _ _ _ := subset_rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v _ C := by
    rw [look_eq]
    constructor
    · rintro ⟨-, D, h1, -, h2⟩
      exact ⟨_, rfl, h1.trans (finds v _ (part_le s) D fun i _ h3 h4 => (maj_iff i s D).1 (h2 i ⟨h3, h4⟩))⟩
    · rintro ⟨R, hR, hC⟩
      cases hR
      exact ⟨trivial, _, hC, bot_le, fun i _ => (maj_iff i s _).2 (finds' i _ _ le_rfl)⟩
  asleep _ _ h := absurd trivial h
  onParent := by
    rintro s v _ (⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩) <;> exact ⟨makes_lt (by decide), trivial⟩
  votes s v _ := by
    refine ⟨top (part ends n s) v, (view_eq v s).symm ▸ head v s _, ?_, fun h => h.elim⟩
    change (∃ Q ∈ (run ends n).open (P ends n) v s, Q.parent = _ ∧ vote ends n (s + 1) v = _) ∨ _
    have op : ∀ {Q}, Q ∈ (run ends n).received (s + 1) v → Q ∈ (run ends n).open (P ends n) v s := fun h => ⟨h, head_cross ..⟩
    have cases' := either v
    rcases part_next (ends := ends) hn s with rfl | ⟨rfl, h⟩ | ⟨hs, h⟩
    · -- both proposals of slot 1 are on genesis
      unfold vote; rw [part_low (s := 0) (by omega), part_low (s := 0 + 1) (by omega)]
      rcases cases' with rfl | rfl
      · exact Or.inl ⟨_, op (Or.inl ⟨rfl, Or.inl rfl⟩), rfl, rfl⟩
      · exact Or.inl ⟨_, op (Or.inl ⟨rfl, Or.inr rfl⟩), rfl, rfl⟩
    · rw [part_low (s := 1) le_rfl]
      have h2 : vote ends n 2 v = if v = 1 then b else d := by unfold vote; rcases h with h | h <;> rw [h] <;> rfl
      rcases cases' with rfl | rfl
      · exact Or.inl ⟨_, op (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, h2⟩
      · refine Or.inr ⟨?_, h2⟩
        rintro Q ⟨⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩, -⟩
        · omega
        · change a ≠ b; decide
        · omega
    · have none : ∀ Q ∈ (run ends n).received (s + 1) v, ends = true ∧ s = n := by
        rintro Q (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩)
        · omega
        · omega
        · exact ⟨h, by omega⟩
      rcases h with ⟨h, h'⟩ | ⟨h, h', he, rfl⟩ | ⟨h, h'⟩
      · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := none Q hQ.1
          have hs : ¬ s ≤ 1 := by omega
          simp [part, h1, h2, show ¬ n ≤ 1 by omega] at h
        · change pick (part ends n (s + 1)) v = _; rw [h]; rcases h' with h' | h' <;> rw [h'] <;> rcases cases' with rfl | rfl <;> rfl
      · refine Or.inl ⟨_, op (Or.inr (Or.inr ⟨he, rfl, rfl⟩)), ?_, ?_⟩
        · rw [h]; rfl
        · change pick (part ends s (s + 1)) v = _; rw [h']; rfl
      · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
        · have := none Q hQ.1; rw [part_four] at h; omega
        · change pick (part ends n (s + 1)) v = _; rw [h, h']; rfl
  proposes := by
    rintro s p Q (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨he, h, h'⟩)
    · obtain rfl : s = 0 := by omega
      have := head (ends := ends) (n := n) p 0 (4 * 0 + 4)
      rw [part_low (s := 0) (by omega)] at this
      rcases h' with h' | h' <;> cases h' <;>
        exact ⟨trivial, makes_lt (by decide), (look_eq _ 0 4 _).symm, g, this, rfl⟩
    · obtain rfl : s = 1 := by omega
      cases h'
      have := head (ends := ends) (n := n) 0 1 (4 * 1 + 4)
      rw [part_low (s := 1) le_rfl] at this
      exact ⟨trivial, makes_lt (by decide), (look_eq _ 1 4 _).symm, a, this, rfl⟩
    · obtain rfl : s = n := by omega
      cases h'
      have := head (ends := ends) (n := s) 0 s (4 * s + 4)
      rw [show part ends s s = 3 by unfold part; simp [he]; omega] at this
      exact ⟨trivial, makes_lt (by decide), (look_eq _ s 4 _).symm, b, this, rfl⟩

theorem runs (hn : 2 ≤ n) : Runs (steps ends n) 2 2 com rank (fun _ => {fun _ => 1}) (run ends n) record (fun _ => none) K Set.univ where
  ranks := by intro x y; revert x y; decide
  chain := follows hn
  own _ _ _ _ := ⟨Nat.le_succ _, Nat.le_succ _⟩
  finality := {
    tree := tree
    leave := fun _ h h1 h2 => by change h < 1 at h2; omega
    finalize := fun _ _ _ h => by cases h }
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ _ => Set.toFinite _, fun _ _ _ _ _ _ => trivial⟩
    genesis := fun _ _ => trivial
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough _ _ := ⟨_, rfl, by rw [Set.compl_univ, (Weights.weightsCount N2 fun _ => fun _ => 1).empty 0, show weight (fun _ => 1) (Set.univ : Set N2) = 2 by
    rw [show (Set.univ : Set N2) = {_v | True} from rfl, weight_eq]; simp]; decide⟩

theorem good_any (s i : Nat) : (run ends n).Good (count (steps ends n) rank Φ (run ends n).domain i) s where
  arrive _ _ _ _ := rfl
  blocks _ _ _ _ _ := trivial
  relay _ _ _ _ _ _ _ _ := ⟨fun _ _ h => Or.inl h, fun _ _ _ => trivial⟩
  earlier _ _ _ _ _ _ _ := trivial
  proposal := by
    rintro x (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨he, h, h'⟩) v - - -
    · rcases h' with rfl | rfl
      · exact Or.inl ⟨h, Or.inl rfl⟩
      · exact Or.inl ⟨h, Or.inr rfl⟩
    · subst h'; exact Or.inr (Or.inl ⟨h, rfl⟩)
    · subst h'; exact Or.inr (Or.inr ⟨he, h, rfl⟩)
  majority := by
    change (steps ends n).size i s ∅ < (steps ends n).size i s Set.univ
    rw [size_all, size_none]; decide

theorem step_le : ∀ v w : N2, ∀ c, stepOf c w ≤ stepOf c v + 1 := by
  intro v w c; unfold stepOf; split <;> omega
theorem good (s : Nat) : (outcome (steps ends n) 2 2 com rank Φ (run ends n).domain (run ends n)).good s ∧ (run ends n).others s = ∅ :=
  ⟨⟨⟨⟨_, Or.inr ⟨0, trivial, rfl⟩⟩, fun i _ => good_any s i, fun _ _ => trivial⟩, fun v _ w _ => ⟨step_le v w _, step_le w v _⟩⟩, rfl⟩

/-- What is confirmed is part of the result. -/
theorem confirmed {v s C} (h : (run ends n).Confirms (P ends n) v s C) : C ≤ found ends n s := by
  obtain ⟨⟨R, hR | ⟨hR, -⟩, h⟩, -⟩ := h
  · cases hR; exact h
  · cases hR

theorem splitLasts : SplitLasts := by
  refine ⟨N2, Blk, inferInstance, inferInstance, inferInstance, steps false 2, com, rank, run false 2, record, fun _ => none, K, runs le_rfl, good, 1, 0, makes false 2 1 d, ⟨?_, ?_⟩, fun s' v h => ?_⟩
  · ext x
    exact ⟨fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.elim And.right fun h => absurd h.1 (by decide), fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · exact fun v _ Q h => h.elim (fun h => absurd h.1 (by decide)) fun h => h.elim And.right fun h => absurd h.1 (by decide)
  · have h := confirmed h
    rw [found, ite_eq_right (by rw [part_four]; simp)] at h
    exact absurd h (by decide)

theorem apart : ∀ c, 1 ≤ c → c ≤ 3 → ¬ OneChain (pick c 0) (pick c 1) := by
  intro c h1 h2
  unfold OneChain
  obtain rfl | rfl | rfl : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  all_goals decide

theorem splitEnds : SplitEnds := by
  intro n hn
  have h4 : part true n (n + 1) = 4 := part_four.2 ⟨by omega, rfl, by omega⟩
  refine ⟨N2, Blk, inferInstance, inferInstance, inferInstance, steps true n, com, rank, run true n, record, fun _ => none, K, runs hn, good, fun s hs v w t t' => ?_, fun s h1 h2 => ⟨0, 1, ?_⟩,
    fun s hs v C hC => ?_, 0, makes true n n e, ⟨?_, ?_⟩, by change g < e; decide, fun v => ⟨⟨_, Or.inl rfl, ?_⟩, fun X hX => ?_⟩⟩
  · change stepOf (part true n s) v = stepOf (part true n s) w
    have : ¬ part true n s ≤ 2 := by unfold part; simp; split_ifs <;> omega
    unfold stepOf; rw [ite_eq_right this, ite_eq_right this]
  · change ¬ OneChain (pick (part true n s) 0) (pick (part true n s) 1)
    exact apart _ (by unfold part; split_ifs <;> omega) (by unfold part; simp; split_ifs <;> omega)
  · have h := confirmed hC
    rw [found, ite_eq_right (by rw [part_four]; omega)] at h
    exact le_bot_iff.1 h
  · ext x
    exact ⟨fun h => h.elim (fun h => by have := h.1; omega) fun h => h.elim (fun h => by have := h.1; omega) fun h => h.2.2, fun h => Or.inr (Or.inr ⟨rfl, rfl, h⟩)⟩
  · exact fun v _ Q h => h.elim (fun h => by have := h.1; omega) fun h => h.elim (fun h => by have := h.1; omega) fun h => h.2.2
  · change e ≤ found true n (n + 1); rw [found, ite_eq_left h4]
  · rcases locks_low (Or.inr (Or.inr hX)) with rfl | ⟨-, j, hj, h⟩
    · exact Or.inr bot_le
    · rw [part_four] at h; omega

end Consensus.Layers.TodaySteps.Split
end
