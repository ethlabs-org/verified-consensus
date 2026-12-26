module
public import ConsensusLeanTest.Layers.Check.Chain
public import ConsensusLeanTest.Layers.Check.Fast
public import ConsensusLeanTest.Layers.Check.Framed
public import ConsensusLeanTest.Layers.Check.GiveUp
public import ConsensusLeanTest.Layers.Check.Rest
public import ConsensusLeanTest.Layers.Check.TodayLocks
public import ConsensusLeanTest.Layers.Check.TodayWeights
public import ConsensusLeanTest.Layers.Combined.TodayLocksGlue
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

public section

/-! # A run in which weights decide

Not part of the design and not measured. Three validators, all awake and honest. In slot 1 only
validator 0 gets the proposal of `a`, and it weighs 3 of 5. From then on all vote for `a`. Later the
blocks `x` and `y` arrive, one above the other, both above `a`. The chain of `x` left height 1 with
`a`, and that of `y` finalized it, both by the vote of validator 0 alone: it has two thirds in both
weightings of `a`, and is one of three by number. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayWeights.Example
open Chain Finality Framed ValidatorSet Relation

inductive Blk | g | a | x | y
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, x, y}, fun b => by cases b <;> decide⟩

@[expose] def le : Blk → Blk → Prop
  | g, _ => True
  | a, c => c ≠ g
  | x, c => c = x ∨ c = y
  | y, c => c = y
instance : DecidableRel le := fun b c => by cases b <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun b c => inferInstanceAs (Decidable (le b c))
instance : DecidableRel (α := Blk) (· < ·) := fun b c => decidable_of_iff (b ≤ c ∧ ¬ c ≤ b) lt_iff_le_not_ge.symm
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

abbrev N3 := Fin 3

/-- The weights in the chain, and two for finality. -/
@[expose] def w (_ : Nat) (v : N3) : Nat := if v = 0 then 3 else 1
@[expose] def old (v : N3) : Nat := if v = 0 then 4 else 1
@[expose] def new (v : N3) : Nat := if v = 0 then 5 else 1
@[expose] def sets : Blk → Set (N3 → Nat)
  | a => {old, new}
  | _ => {old}

/-- What the votes are, for slot 0, slot 1, and all later ones. -/
@[expose] def vote (s : Nat) (v : N3) : Blk := if s = 0 then g else if s = 1 then (if v = 0 then a else g) else a
@[expose] def votes (s : Nat) : Votes N3 Blk := {p | p.2 = vote s p.1}
@[expose] def has (t : Nat) : Set Blk := {b | b = g ∨ 5 ≤ t ∧ b = a ∨ 18 ≤ t}
/-- The root moves to `a` when `y` arrives. -/
@[expose] def rootAt (t : Nat) : Blk := if 18 ≤ t then a else g
@[expose] def res (s : Nat) : Blk := if s = 0 then g else a

@[expose] def run : Run N3 Blk where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote := vote
  seen _ s _ := votes s
  has _ := has
  root _ := rootAt
  early _ := ∅
  result _ s := some (res s)
  received s v := {Q | s = 1 ∧ v = 0 ∧ Q = ⟨a, g, ⟨∅, ∅, 0⟩⟩}
  leaders _ := ∅

@[expose] def height : Blk → Nat
  | x => 2 | y => 2 | _ => 1
@[expose] def left : Blk → N3 → Blk → Prop
  | x, v, T => T = a ∧ v = 0
  | y, v, T => T = a ∧ v = 0
  | _, _, _ => False
instance : ∀ b v T, Decidable (left b v T) := fun b v T => by cases b <;> unfold left <;> infer_instance
@[expose] def record : Record N3 Blk where
  height := height
  final b := if b = y then some (1, a) else none
  leaving b := {p | p.2.1 = 1 ∧ left b p.1 p.2.2}
  finalizing b := {p | b = y ∧ p = (0, 1, a)}
@[expose] def justified : Blk → Option (Nat × Blk)
  | x => some (1, a) | y => some (1, a) | _ => none
@[expose] def K (_ : N3) (t : Nat) : Known Blk := ⟨has t, rootAt t, if 18 ≤ t then some (1, a) else none⟩
@[expose] def rank : Blk → Nat
  | g => 0 | a => 1 | x => 2 | y => 3

abbrev com (_ : Nat) : Set N3 := Set.univ
abbrev Φ (v : N3) (t : Nat) : Limits Blk := (K v t).limits record
noncomputable abbrev P : Parts N3 Blk := goldilocks 2 2 w com rank Φ run.domain
noncomputable abbrev size (s : Nat) : Set N3 → Nat := weight (w s)
theorem size_none (s : Nat) : size s ∅ = 0 := (Weights.weightsCount N3 w).empty s

/-! ## Weights and votes -/

theorem weigh (u : N3 → Nat) (p : N3 → Prop) [DecidablePred p] : weight u {v | p v} = ∑ v, if p v then u v else 0 := by
  rw [weight_eq, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
theorem weigh_all (u : N3 → Nat) : weight u Set.univ = ∑ v, u v := by
  rw [weight_eq, Set.toFinite_toFinset, Set.toFinset_univ]

theorem tree : Tree Blk := by unfold Tree OneChain; decide

theorem vote_known {s t v} (h : 4 * s + 1 ≤ t) : vote s v ∈ has t := by
  unfold vote
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)

theorem heard_all (s : Nat) : heard (votes s) = Set.univ := Set.eq_univ_of_forall fun v => ⟨vote s v, rfl⟩
theorem twice_none (s : Nat) : votedTwice (votes s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h⟩ => h (h1.trans h2.symm)
theorem support_eq (s : Nat) (C : Blk) : support (votes s) (votes s) C = {v | C ≤ vote s v} :=
  Set.ext fun v => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => h2.trans (le_of_eq h1), fun h => ⟨⟨vote s v, rfl, h⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩⟩
theorem size_all (s : Nat) : size s Set.univ = 5 := by unfold size; rw [weigh_all]; rfl

/-- Which blocks have a majority. -/
theorem maj_iff (s : Nat) (C : Blk) : size s (heard (votes s)) < 2 * size s {v | C ≤ vote s v} ↔ C ≤ res s := by
  rw [heard_all, size_all]
  unfold size
  rw [weigh]
  unfold vote res
  rcases s with _ | _ | s
  · revert C; decide
  · revert C; decide
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_eq_right]
    change 5 < 2 * ∑ v, (if C ≤ a then w 0 v else 0) ↔ _
    revert C; decide

theorem rootAt_low {t} (h : t < 18) : rootAt t = g := ite_eq_right (by omega)
theorem rootAt_le (t) : rootAt t ≤ a := by unfold rootAt; split <;> decide

theorem look_eq (v s d t) (h : s = 0 ∨ 1 ≤ d) (ht : t ≤ 4 * s + 6) : run.look v s d t = full (votes s) t := by
  refine congrArg (fun S => (⟨votes s, S, t⟩ : Look N3 Blk)) (Set.ext fun p => ⟨fun h => h.1, fun hp => ⟨hp, ?_, ?_⟩⟩)
  · rw [show p.2 = vote s p.1 from hp]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact vote_known (by omega)
  · change rootAt t ≤ p.2
    rcases Nat.lt_or_ge t 18 with h | h
    · rw [rootAt_low h]; exact bot_le
    · rw [show p.2 = vote s p.1 from hp, show vote s p.1 = a by unfold vote; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      exact rootAt_le t

theorem taken_none (v s) : run.taken twoProposals v s = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q ⟨h1, h2, _⟩ => ?_
  have h1 : run.received (s + 1) v = {q.1} := h1
  have h3 : q.1 ∈ run.received (s + 1) v := by rw [h1]; rfl
  rw [h3.2.2] at h2
  exact h2
theorem view_eq (v s) : run.view twoProposals v s = full (votes s) (4 * s + 5) := by
  unfold Run.view
  rw [taken_none, look_eq v s 3 _ (Or.inr (by omega)) (by omega)]
  simp [full]

/-! ## Limits and heads -/

theorem in_dom {v s b} (h : b = g ∨ b = a ∧ (1 ≤ s ∨ v = 0)) : b ∈ run.domain v s := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact ⟨Or.inl rfl, Or.inl (Or.inl rfl)⟩
  · refine ⟨Or.inr (Or.inl ⟨by omega, rfl⟩), ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inr ⟨_, ⟨rfl, h.resolve_left (by omega), rfl⟩, le_rfl⟩
    · exact Or.inl (Or.inr (Or.inl ⟨by omega, rfl⟩))

/-- Known blocks up to `a` are places to stop: genesis only before `x` and `y` are there. -/
theorem stop_low {v t b} (hb : b ∈ has t) (h : b = a ∨ b = g ∧ t < 18) : b ∈ (Φ v t).stop := by
  refine ⟨hb, ?_, ?_⟩
  · rcases h with rfl | ⟨rfl, h⟩
    · exact rootAt_le t
    · exact (rootAt_low h).le
  rcases Nat.lt_or_ge t 18 with ht | ht
  · refine Or.inl fun c hc => ?_
    rcases hc with rfl | ⟨-, rfl⟩ | hc
    · rcases h with rfl | ⟨rfl, -⟩ <;> decide
    · rcases h with rfl | ⟨rfl, -⟩ <;> decide
    · omega
  · obtain rfl : b = a := h.resolve_right (by omega)
    refine Or.inr ⟨fun c _ => (by decide : ∀ c, height c ≤ height a + 1) c, fun J hJ => ?_⟩
    have hJ : (if 18 ≤ t then some (1, a) else none) = some (1, J) := hJ
    rw [ite_eq_left ht] at hJ
    cases hJ; exact le_rfl

theorem low_iff : ∀ b : Blk, b ≤ a → b = a ∨ b = g := by decide
/-- What a voter in slot `s + 1` finds. -/
noncomputable abbrev L (v : N3) (s : Nat) : Limits Blk := forHead Φ run.domain v s (4 * s + 5)
theorem L_eq (v s) : L v s = (Φ v (4 * s + 5)).inside (run.domain v s) := ite_eq_left rfl

theorem stop_res (v s) : res s ∈ (L v s).stop := by
  rw [L_eq]
  unfold res
  split
  · next h => exact ⟨stop_low (Or.inl rfl) (Or.inr ⟨rfl, by omega⟩), fun _ => in_dom (Or.inl rfl)⟩
  · exact ⟨stop_low (Or.inr (Or.inl ⟨by omega, rfl⟩)) (Or.inl rfl), fun _ => in_dom (Or.inr ⟨rfl, Or.inl (by omega)⟩)⟩
theorem cross_a {v s} (h : 1 ≤ s ∨ v = 0) : a ∈ (L v s).cross := by
  rw [L_eq]
  exact ⟨rootAt_le _, a, ⟨stop_low (Or.inr (Or.inl ⟨by omega, rfl⟩)) (Or.inl rfl), fun _ => in_dom (Or.inr ⟨rfl, h⟩)⟩, le_rfl⟩

noncomputable abbrev Go (v : N3) (s : Nat) : Guide Blk := byScore size rank (L v s).cross (L v s).stop s (full (votes s) (4 * s + 5))

theorem counts_iff {v s C} : (Go v s).counts C ↔ C ≤ res s := by
  change size s (heard (votes s)) < 2 * size s (votedTwice (votes s) ∪ support (votes s) (votes s) C) ↔ _
  rw [twice_none, Set.empty_union, support_eq]
  exact maj_iff s C

theorem ends (v s) : (Go v s).children (res s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h1, _, h2⟩ => absurd (counts_iff.1 (h2 (stop_res v s))) h1.lt.not_ge

theorem cov : g ⋖ a := ⟨by decide, by intro c; revert c; decide⟩
theorem only {D : Blk} (h : g ⋖ D) : D = a := by
  by_contra hne
  exact h.2 (show g < a by decide) (by have := h.lt; revert D; decide)
theorem walks (v : N3) {s} (hs : 1 ≤ s) : (Go v s).Step g a :=
  ⟨⟨cov, cross_a (Or.inl hs), fun _ => counts_iff.2 (by unfold res; rw [ite_eq_right (by omega)])⟩,
    fun _ h1 h2 => absurd (only h1.1) h2⟩

/-! ## Locks -/

theorem resting : run.Resting P := by
  obtain ⟨l1, l2, -⟩ := Today.locks_laws chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps (B := Blk) size com 2 2 (Weights.weightsCount N3 w)
  exact (chainWorks.holding N3 Blk (byWalkIn size rank Φ run.domain) ((Today.locks size com 2 2).within Φ) twoProposals run 2 tree l1
    ((limitsMove N3 Blk size rank _ Φ run.domain twoProposals run (Weights.weightsCount N3 w)).lowers l2)).resting

theorem binds_low {v s S X} (h : X ∈ P.binds run v s S) : X ≤ if 2 ≤ s then a else g := by
  rcases resting v s X (Or.inr (Or.inl ⟨S, h⟩)) with rfl | ⟨j, hj, _, R, hR, hX⟩
  · exact bot_le
  · obtain rfl : res j = R := Option.some.inj hR
    refine hX.trans ?_
    unfold res
    split
    · exact bot_le
    · rw [ite_eq_left (by omega)]

theorem head (v s) : run.Head P v s (run.view P.ballot v s) (res s) := by
  classical
  rw [show run.view P.ballot v s = _ from view_eq v s]
  change (Go v s).IsEnd (insert (L v s).root (P.binds run v s (full (votes s) (4 * s + 5)))) (res s)
  rw [show (L v s).root = rootAt (4 * s + 5) by rw [L_eq]; rfl]
  set D := P.binds run v s (full (votes s) (4 * s + 5))
  have low : ∀ X ∈ D, X ≤ if 2 ≤ s then a else g := fun X => binds_low
  rcases Nat.lt_or_ge s 2 with hs | hs
  · rw [rootAt_low (by omega)]
    refine ⟨g, ⟨Or.inl rfl, ?_⟩, ?_, ends v s⟩
    · rintro X (rfl | hX)
      · exact le_rfl
      · have := low X hX; rwa [ite_eq_right (by omega)] at this
    · rcases Nat.eq_zero_or_pos s with rfl | h
      · exact .refl
      · rw [show res s = a from ite_eq_right (by omega)]; exact .single (walks v h)
  · rw [show res s = a from ite_eq_right (by omega)]
    have low : ∀ X ∈ D, X ≤ a := fun X hX => by have := low X hX; rwa [ite_eq_left hs] at this
    have e : (Go v s).children a = ∅ := by have := ends v s; rwa [show res s = a from ite_eq_right (by omega)] at this
    by_cases ha : a ∈ D
    · exact ⟨a, ⟨Or.inr ha, fun X hX => hX.elim (fun h => h ▸ rootAt_le _) (low X)⟩, .refl, e⟩
    rcases Nat.lt_or_ge (4 * s + 5) 18 with h | h
    swap
    · exact ⟨a, ⟨Or.inl (ite_eq_left h).symm, fun X hX => hX.elim (fun h => h ▸ rootAt_le _) (low X)⟩, .refl, e⟩
    · rw [rootAt_low h]
      refine ⟨g, ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun hX => ?_⟩, .single (walks v (by omega)), e⟩
      exact ((low_iff X (low X hX)).resolve_left fun h => ha (h ▸ hX)).le

/-! ## The rules -/

theorem follows : run.Follows P where
  tree := tree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h⟩
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores _ _ _ ht _ hb := hb.imp id (Or.imp (fun h => ⟨h.1.trans ht, h.2⟩) fun h => h.trans ht)
  climbs _ t t' ht := by
    change rootAt t ≤ rootAt t'
    rcases Nat.lt_or_ge t 18 with h | h
    · rw [rootAt_low h]; exact bot_le
    · rw [show rootAt t' = a from ite_eq_left (by omega)]; exact rootAt_le t
  joined _ := subset_rfl
  results s v _ C := by
    rw [look_eq v s 2 _ (Or.inr (by omega)) le_rfl]
    have h : ∀ D, Majority size s (votes s) (votes s) D ↔ D ≤ res s := fun D => by
      unfold Majority; rw [support_eq]; exact maj_iff s D
    constructor
    · rintro ⟨D, h1, -, h2⟩
      exact ⟨_, rfl, h1.trans ((h D).1 h2)⟩
    · rintro ⟨R, hR, hC⟩
      cases hR
      refine ⟨res s, hC, ?_, (h _).2 le_rfl⟩
      change rootAt (4 * s + 6) ≤ res s
      rcases Nat.lt_or_ge (4 * s + 6) 18 with h | h
      · rw [rootAt_low h]; exact bot_le
      · rw [show res s = a from ite_eq_right (by omega)]; exact rootAt_le _
  asleep _ _ h := absurd trivial h
  onParent := by
    rintro s v _ ⟨rfl, -, rfl⟩
    exact ⟨by decide, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
  votes s v _ := by
    refine ⟨_, head v s, ?_, fun h => h.elim⟩
    change (∃ Q ∈ run.open P v s, Q.parent = res s ∧ _) ∨ _
    by_cases h : s = 0 ∧ v = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨⟨a, g, ⟨∅, ∅, 0⟩⟩, ⟨⟨rfl, rfl, rfl⟩, cross_a (Or.inr rfl)⟩, rfl, rfl⟩
    · refine Or.inr ⟨fun Q hQ => absurd ⟨Nat.succ.inj hQ.1.1, hQ.1.2.1⟩ h, ?_⟩
      change vote (s + 1) v = res s
      unfold vote res
      rcases s with _ | s
      · simp only [zero_add, one_ne_zero, ite_false, ite_true]
        exact ite_eq_right fun hv => h ⟨rfl, hv⟩
      · simp
  proposes _ _ _ h := h.elim

theorem good (s : Nat) : run.Good P.toCount s where
  arrive _ _ _ _ := rfl
  blocks _ _ _ _ _ := vote_known (by omega)
  relay d _ _ v _ u _ _ := ⟨fun _ _ h => Or.inl h, fun b hb _ => hb.imp id (Or.imp (fun h => ⟨by omega, h.2⟩) fun h => by omega)⟩
  earlier i hi _ _ _ _ _ := vote_known (by omega)
  proposal _ h := h.elim
  majority := by
    change size s ∅ < size s Set.univ
    rw [size_all, size_none]; decide

/-! ## Finality -/

theorem old_in (T) : old ∈ sets T := by cases T <;> first | exact Or.inl rfl | rfl
/-- Validator 0 has two thirds in both weightings of `a`. -/
theorem alone : twoThirdsOfEach sets a {v | v = 0} := by
  refine ⟨⟨_, old_in a⟩, fun u hu => ?_⟩
  rw [weigh, weigh_all]
  rcases hu with rfl | rfl <;> decide
theorem left_0 {b : Blk} (h : b = x ∨ b = y) : {v | (v, 1, a) ∈ record.leaving b} = {v : N3 | v = 0} := by
  ext v; rcases h with rfl | rfl <;> simp [record, left]
theorem final_0 : {v | (v, 1, a) ∈ record.finalizing y} = {v : N3 | v = 0} := by ext v; simp [record]
theorem passed {b : Blk} (h : b = x ∨ b = y) : Record.Passed (twoThirdsOfEach sets) (record.leaving b) (1, a) := by
  unfold Record.Passed; rw [left_0 h]; exact alone
theorem not_enough : ¬ twoThirds N3 Blk a {v | v = 0} := by
  unfold twoThirds; rw [← weight_one, weigh]; simp

theorem finality : record.Rules (twoThirdsOfEach sets) where
  tree := tree
  leave b h h1 h2 := by
    have h2 : h < height b := h2
    cases b
    · change h < 1 at h2; omega
    · change h < 1 at h2; omega
    · obtain rfl : h = 1 := by change h < 2 at h2; omega
      exact ⟨a, by decide, rfl, passed (Or.inl rfl)⟩
    · obtain rfl : h = 1 := by change h < 2 at h2; omega
      exact ⟨a, by decide, rfl, passed (Or.inr rfl)⟩
  finalize b h T hT := by
    have hT : (if b = y then some (1, a) else none) = some (h, T) := hT
    split at hT
    · next hb =>
      subst hb; cases hT
      exact ⟨le_rfl, by decide, by decide, passed (Or.inr rfl), by unfold Record.Passed; rw [final_0]; exact alone⟩
    · cases hT

/-- After slot 2 a node writes a slow lock on `a`. It holds it in slot 3. -/
theorem holds_a : a ∈ P.holds run 0 3 := by
  classical
  set Λ : Locks N3 Blk := (Today.locks size com 2 2).within Φ
  set D := run.diary twoProposals 0
  have h1 : (⟨"slow", a, 4⟩ : Lock Blk) ∈ Λ.writes 2 (fun i _ => D.notes i) (Λ.trims 0 2 '' Λ.next 0 D 2 (Λ.held 0 D 2)) :=
    Or.inl ⟨rfl, ⟨by omega, fun i _ hi => ⟨a, congrArg some (ite_eq_right (by omega)), le_rfl⟩⟩, rfl⟩
  have h2 : a ∈ (Φ 0 (4 * 2 + 6)).cross := ⟨rootAt_le (4 * 2 + 6), a, stop_low (Or.inr (Or.inl ⟨by omega, rfl⟩)) (Or.inl rfl), le_rfl⟩
  refine ⟨Λ.trims 0 2 ⟨"slow", a, 4⟩, ⟨?_, le_rfl⟩, highestUpTo_eq (Or.inl ⟨h2, le_rfl⟩)⟩
  exact Set.mem_of_mem_of_subset (Set.mem_image_of_mem _ (Or.inr h1)) (ite_eq_right (Option.some_ne_none a : (D.notes 2).result ≠ none)).ge

theorem low_left : ∀ b v T, left b v T → T ≤ a := by decide
theorem tied : Tied record justified K (P.locked run) run Set.univ (enough := twoThirdsOfEach sets) where
  grows := by decide
  justifies b h J hJ := by
    cases b <;> cases hJ
    · exact ⟨by decide, rfl, passed (Or.inl rfl)⟩
    · exact ⟨by decide, rfl, passed (Or.inr rfl)⟩
  same _ _ := rfl
  knows := {
    finite := fun _ _ => Set.toFinite _
    below := by
      rintro _ t b hb c hc
      rcases hb with rfl | ⟨h, rfl⟩ | h
      · exact Or.inl (le_bot_iff.1 hc)
      · exact (low_iff c hc).symm.imp id fun hc => Or.inl ⟨h, hc⟩
      · exact Or.inr (Or.inr h) }
  genesis _ _ := Or.inl rfl
  root _ t := by
    rcases Nat.lt_or_ge t 18 with h | h
    · exact Or.inl (rootAt_low h)
    · exact Or.inr ⟨y, Or.inr (Or.inr h), 1, congrArg (fun T => some (1, T)) (show a = rootAt t from (ite_eq_left h).symm)⟩
  pair _ t p hp := by
    have hp : (if 18 ≤ t then some (1, a) else none) = some p := hp
    split at hp
    · next h => cases hp; exact ⟨x, Or.inr (Or.inr h), rfl⟩
    · cases hp
  signed _ t b hb h T u _ hT := by
    have hT : h = 1 ∧ left b u T := hT
    have ht : 18 ≤ t := by
      rcases hb with rfl | ⟨-, rfl⟩ | h
      · exact hT.2.elim
      · exact hT.2.elim
      · exact h
    exact ⟨14, by omega, 0, Or.inl ⟨by omega, a, holds_a, low_left b u T hT.2⟩⟩

theorem overlap : Overlap record sets := fun _ _ _ T T' _ _ _ => ⟨old, old_in T, old_in T'⟩
theorem offends_none (h) : offenders record h = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v ⟨b, b', T, T', hne, ⟨_, h1⟩, h2⟩ => hne ?_
  have h2 : h = 1 ∧ left b' v T' := h2
  cases h1
  exact ((by decide : ∀ b' v T', left b' v T' → T' = a) _ _ _ h2.2).symm

theorem runs : Runs 2 2 w sets com rank run record justified K Set.univ where
  ranks := by intro b c; revert b c; decide
  chain := follows
  finality := finality
  tied := tied
  enough T _ := ⟨old, old_in T, by rw [Set.compl_univ, (Weights.weightsCount N3 fun _ => old).empty 0, weigh_all]; decide⟩

theorem weightsAct : WeightsAct := by
  refine ⟨N3, Blk, inferInstance, inferInstance, inferInstance, w, sets, com, rank, run, record, justified, K, runs, good, fun s => ?_, overlap, fun b h T hT u hu => ?_,
    ⟨0, a, rfl, ?_⟩, 0, 18, y, Or.inr (Or.inr le_rfl), 1, a, rfl, by change g < a; decide, rfl,
    ⟨old, Or.inl rfl, new, Or.inr rfl, fun h => absurd (congrFun h 0) (by decide)⟩, by rw [final_0]; exact not_enough, by rw [left_0 (Or.inr rfl)]; exact not_enough⟩
  · change 2 * size s ∅ < size s Set.univ
    rw [size_all, size_none]; decide
  · rw [offends_none, (Weights.weightsCount N3 fun _ => u).empty 0, weigh_all]
    have hu : u = old ∨ u = new := by cases T <;> first | exact hu | exact Or.inl hu
    rcases hu with rfl | rfl <;> decide
  · rw [look_eq 0 1 2 _ (Or.inr (by omega)) le_rfl]
    change ¬ (heard (votes 1)).ncard < 2 * (support (votes 1) (votes 1) a).ncard
    rw [heard_all, support_eq, ← weight_one, ← weight_one, weigh_all, weigh]
    decide

end Consensus.Layers.TodayWeights.Example
end
