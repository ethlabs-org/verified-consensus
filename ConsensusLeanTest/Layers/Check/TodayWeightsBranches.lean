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

/-! # A run in which two branches count by different weights

Not part of the design and not measured. Three validators, all awake and honest, but no vote reaches
another node. From slot 1 on validators 0 and 1 vote for `a` and validator 2 for `b`, and each finds
and locks its own block. The chain of `x` left height 1 with `a`, by the votes of 0 and 1. That of
`y` left it with `b`, by the votes of 0 and 2. In both blocks all validators can weigh the same.
Beside this `a` has a weighting in which 1 weighs more, and `b` one in which 0 does. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayWeights.Branch
open Chain Finality Framed ValidatorSet Relation

inductive Blk | g | a | b | x | y
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, b, x, y}, fun c => by cases c <;> decide⟩

@[expose] def le : Blk → Blk → Prop
  | g, _ => True
  | a, c => c = a ∨ c = x
  | b, c => c = b ∨ c = y
  | c, d => c = d
instance : DecidableRel le := fun c d => by cases c <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun c d => inferInstanceAs (Decidable (le c d))
instance : DecidableRel (α := Blk) (· < ·) := fun c d => decidable_of_iff (c ≤ d ∧ ¬ d ≤ c) lt_iff_le_not_ge.symm
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

abbrev N3 := Fin 3

@[expose] def even (_ : N3) : Nat := 1
@[expose] def more (u v : N3) : Nat := if v = u then 3 else 1
@[expose] def sets : Blk → Set (N3 → Nat)
  | a => {even, more 1}
  | b => {even, more 0}
  | _ => {even}

/-- The block of a node. -/
@[expose] def home (v : N3) : Blk := if v = 2 then b else a
@[expose] def vote (s : Nat) (v : N3) : Blk := if s = 0 then g else home v
/-- A node sees its own vote only. -/
@[expose] def votes (v : N3) (s : Nat) : Votes N3 Blk := {(v, vote s v)}
@[expose] def has (t : Nat) : Set Blk := {c | c ≤ a ∨ c ≤ b ∨ 18 ≤ t}

@[expose] def run : Run N3 Blk where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote := vote
  seen v s _ := votes v s
  has _ := has
  root _ _ := g
  early _ := ∅
  result v s := some (vote s v)
  received s v := {Q | s = 1 ∧ Q = ⟨home v, g, ⟨∅, ∅, 0⟩⟩}
  leaders _ := ∅

@[expose] def height : Blk → Nat
  | x => 2 | y => 2 | _ => 1
@[expose] def left : Blk → N3 → Blk → Prop
  | x, v, T => T = a ∧ v ≠ 2
  | y, v, T => T = b ∧ v ≠ 1
  | _, _, _ => False
instance : ∀ c v T, Decidable (left c v T) := fun c v T => by cases c <;> unfold left <;> infer_instance
@[expose] def record : Record N3 Blk where
  height := height
  final _ := none
  leaving c := {p | p.2.1 = 1 ∧ left c p.1 p.2.2}
  finalizing _ := ∅
@[expose] def justified : Blk → Option (Nat × Blk)
  | x => some (1, a) | y => some (1, b) | _ => none
@[expose] def K (v : N3) (t : Nat) : Known Blk := ⟨has t, g, if 18 ≤ t then some (1, home v) else none⟩
@[expose] def rank : Blk → Nat
  | g => 0 | a => 1 | b => 2 | x => 3 | y => 4

abbrev com (_ : Nat) : Set N3 := Set.univ
abbrev w (_ : Nat) : N3 → Nat := even
abbrev Φ (v : N3) (t : Nat) : Limits Blk := (K v t).limits record
noncomputable abbrev P : Parts N3 Blk := goldilocks 2 2 w com rank Φ run.domain
noncomputable abbrev size (s : Nat) : Set N3 → Nat := weight (w s)

/-! ## Weights and votes -/

theorem weigh (u : N3 → Nat) (p : N3 → Prop) [DecidablePred p] : weight u {v | p v} = ∑ v, if p v then u v else 0 := by
  rw [weight_eq, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
theorem weigh_all (u : N3 → Nat) : weight u Set.univ = ∑ v, u v := by
  rw [weight_eq, Set.toFinite_toFinset, Set.toFinset_univ]
theorem size_one (s) (v : N3) : size s {v} = 1 := by change weight even _ = 1; rw [weight_eq]; simp [even]
theorem size_none (s) : size s ∅ = 0 := (Weights.weightsCount N3 w).empty s

theorem tree : Tree Blk := by unfold Tree OneChain; decide
theorem home_low : ∀ (v : N3) c, c ≤ home v → c ≤ a ∨ c ≤ b := by decide
theorem below : ∀ (v : N3) c, c ≤ home v → c = home v ∨ c = g := by decide
theorem vote_le (s v) : vote s v ≤ home v := by unfold vote; split; exacts [bot_le, le_rfl]
theorem has_low {v t c} (h : c ≤ home v) : c ∈ has t := (home_low v c h).imp id Or.inl

theorem heard_eq (v s) : heard (votes v s) = {v} := Set.ext fun u => ⟨fun ⟨_, h⟩ => congrArg Prod.fst h, fun h => ⟨vote s v, by rw [show u = v from h]; rfl⟩⟩
theorem same {v s u X} (h : (u, X) ∈ votes v s) : u = v ∧ X = vote s v := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem twice_none (v s) : votedTwice (votes v s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h⟩ => h ((same h1).2.trans (same h2).2.symm)
theorem support_yes {v s C} (h : C ≤ vote s v) : support (votes v s) (votes v s) C = {v} :=
  Set.ext fun u => ⟨fun ⟨⟨_, h1, _⟩, _⟩ => (same h1).1, fun hu => ⟨⟨vote s v, by rw [show u = v from hu]; rfl, h⟩, fun _ _ h1 h2 => (same h1).2.trans (same h2).2.symm⟩⟩
theorem support_no {v s C} (h : ¬ C ≤ vote s v) : support (votes v s) (votes v s) C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, h1, h2⟩, _⟩ => h ((same h1).2 ▸ h2)
theorem maj_iff (v s C) : size s (heard (votes v s)) < 2 * size s (support (votes v s) (votes v s) C) ↔ C ≤ vote s v := by
  rw [heard_eq, size_one]
  by_cases h : C ≤ vote s v
  · rw [support_yes h, size_one]; exact ⟨fun _ => h, fun _ => by decide⟩
  · rw [support_no h, size_none]; exact ⟨fun h => by omega, fun h' => absurd h' h⟩

theorem look_eq (v s d t) : run.look v s d t = full (votes v s) t :=
  congrArg (fun S => (⟨votes v s, S, t⟩ : Look N3 Blk)) (Set.ext fun p => ⟨fun h => h.1, fun hp => ⟨hp, by rw [show p.2 = vote s v from congrArg Prod.snd hp]; exact has_low (vote_le s v), (bot_le : (⊥ : Blk) ≤ p.2)⟩⟩)
theorem taken_none (v s) : run.taken twoProposals v s = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q ⟨h1, h2, _⟩ => ?_
  have h1 : run.received (s + 1) v = {q.1} := h1
  have h3 : q.1 ∈ run.received (s + 1) v := by rw [h1]; rfl
  rw [h3.2] at h2
  exact h2
theorem view_eq (v s) : run.view twoProposals v s = full (votes v s) (4 * s + 5) := by
  unfold Run.view
  rw [taken_none, look_eq v s 3 _]
  simp [full]

/-! ## Limits and heads -/

/-- A node may stop at its own block, and at genesis before `x` and `y` are there. -/
theorem stop_low {v t c} (h : c = home v ∨ c = g ∧ t < 18) : c ∈ (Φ v t).stop := by
  refine ⟨has_low (v := v) (by rcases h with rfl | ⟨rfl, -⟩; exacts [le_rfl, bot_le]), bot_le, ?_⟩
  have one : height c = 1 := by rcases h with rfl | ⟨rfl, -⟩; exacts [(by decide : ∀ v : N3, height (home v) = 1) v, rfl]
  rcases Nat.lt_or_ge t 18 with ht | ht
  · refine Or.inl fun d hd => ?_
    change height d ≤ height c
    rw [one]
    rcases hd with hd | hd | hd
    · exact (by decide : ∀ d, d ≤ a → height d ≤ 1) d hd
    · exact (by decide : ∀ d, d ≤ b → height d ≤ 1) d hd
    · omega
  · obtain rfl : c = home v := h.resolve_right (by omega)
    refine Or.inr ⟨fun d _ => ?_, fun J hJ => ?_⟩
    · change height d ≤ height (home v) + 1
      rw [one]; exact (by decide : ∀ d, height d ≤ 2) d
    · have hJ : (if 18 ≤ t then some (1, home v) else none) = some (height (home v), J) := hJ
      rw [ite_eq_left ht] at hJ
      exact (congrArg Prod.snd (Option.some.inj hJ)).ge

theorem in_dom {v s c} (h : c ≤ home v) : c ∈ run.domain v s := ⟨has_low h, Or.inl (has_low h)⟩

/-- What a voter in slot `s + 1` finds. -/
noncomputable abbrev L (v : N3) (s : Nat) : Limits Blk := forHead Φ run.domain v s (4 * s + 5)
theorem L_eq (v s) : L v s = (Φ v (4 * s + 5)).inside (run.domain v s) := ite_eq_left rfl
theorem stop_home (v s) : home v ∈ (L v s).stop := by rw [L_eq]; exact ⟨stop_low (Or.inl rfl), fun _ => in_dom le_rfl⟩
theorem cross_home (v s) : home v ∈ (L v s).cross := by
  refine ⟨?_, _, stop_home v s, le_rfl⟩
  rw [L_eq]; exact bot_le
theorem stop_vote (v s) : vote s v ∈ (L v s).stop := by
  unfold vote
  split
  · next h => rw [L_eq]; exact ⟨stop_low (Or.inr ⟨rfl, by omega⟩), fun _ => in_dom bot_le⟩
  · exact stop_home v s

noncomputable abbrev Go (v : N3) (s : Nat) : Guide Blk := byScore size rank (L v s).cross (L v s).stop s (full (votes v s) (4 * s + 5))

theorem score_eq' (v s C) : (Go v s).score C = size s (support (votes v s) (votes v s) C) := by
  change size s (votedTwice (votes v s) ∪ _) = _
  rw [twice_none, Set.empty_union]; rfl
theorem counts_iff {v s C} : (Go v s).counts C ↔ C ≤ vote s v := by
  change size s (heard (votes v s)) < 2 * (Go v s).score C ↔ _
  rw [score_eq']
  exact maj_iff v s C

theorem ends (v s) : (Go v s).children (vote s v) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h1, _, h2⟩ => absurd (counts_iff.1 (h2 (stop_vote v s))) h1.lt.not_ge
theorem only {v : N3} {D : Blk} (h : g ⋖ D) (h' : D ≤ home v) : D = home v := (below v D h').resolve_right fun e => absurd h.lt (by rw [e]; decide)
theorem walks (v : N3) {s} (hs : 1 ≤ s) : (Go v s).Step g (home v) := by
  have e : vote s v = home v := ite_eq_right (by omega)
  refine ⟨⟨⟨(by decide : ∀ v : N3, g < home v) v, fun c => (by decide : ∀ (v : N3) c, g < c → ¬ c < home v) v c⟩, cross_home v s, fun _ => counts_iff.2 e.ge⟩, fun D h1 h2 => Or.inl ?_⟩
  rw [score_eq', score_eq', support_no fun h => h2 (only h1.1 (h.trans e.le)), support_yes e.ge, size_one, size_none]
  decide

/-! ## Locks -/

/-- The locks of a node lie below what it found itself. -/
theorem binds_low {v s S X} (h : X ∈ P.binds run v s S) : X ≤ if 2 ≤ s then home v else g := by
  obtain ⟨l1, l2, -⟩ := Today.locks_laws chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps (B := Blk) size com 2 2 (Weights.weightsCount N3 w)
  have low := (limitsMove N3 Blk size rank _ Φ run.domain twoProposals run (Weights.weightsCount N3 w)).lowers l2
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨h0, j, h1, H, M', h2, h3, h4⟩ := moved_from low M hM
  obtain ⟨R, hR, h5⟩ := l1.rests _ _ _ M' h2 (by omega)
  obtain rfl : vote j v = R := Option.some.inj hR
  refine (h3.trans h5).trans ?_
  split
  · exact vote_le j v
  · rw [show vote j v = g from ite_eq_left (by omega)]

theorem head (v s) : run.Head P v s (run.view P.ballot v s) (vote s v) := by
  classical
  rw [show run.view P.ballot v s = _ from view_eq v s]
  change (Go v s).IsEnd (insert (L v s).root (P.binds run v s (full (votes v s) (4 * s + 5)))) (vote s v)
  rw [show (L v s).root = g by rw [L_eq]; rfl]
  set D := P.binds run v s (full (votes v s) (4 * s + 5))
  have low : ∀ X ∈ D, X ≤ if 2 ≤ s then home v else g := fun X => binds_low
  by_cases hh : home v ∈ D
  · have h2 : 2 ≤ s := by
      by_contra h
      have := low _ hh
      rw [ite_eq_right h] at this
      exact (by decide : ∀ v : N3, ¬ home v ≤ g) v this
    refine ⟨home v, ⟨Or.inr hh, fun X hX => hX.elim (fun h => h ▸ bot_le) fun hX => (low X hX).trans (ite_eq_left h2).le⟩, ?_, ends v s⟩
    rw [show vote s v = home v from ite_eq_right (by omega)]
  · refine ⟨g, ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun hX => ?_⟩, ?_, ends v s⟩
    · have h1 : X ≤ home v := (low X hX).trans (by split; exacts [le_rfl, bot_le])
      exact ((below v X h1).resolve_left fun h => hh (h ▸ hX)).le
    · rcases Nat.eq_zero_or_pos s with rfl | h
      · exact .refl
      · rw [show vote s v = home v from ite_eq_right (by omega)]; exact .single (walks v h)

/-! ## The rules -/

theorem follows : run.Follows P where
  tree := tree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => by rw [(same h).1, (same h).2]; rfl⟩
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores _ _ _ ht _ hb := hb.imp id (Or.imp id fun h => h.trans ht)
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v _ C := by
    rw [look_eq v s 2 _]
    constructor
    · rintro ⟨D, h1, -, h2⟩
      exact ⟨_, rfl, h1.trans ((maj_iff v s D).1 h2)⟩
    · rintro ⟨R, hR, hC⟩
      cases hR
      exact ⟨vote s v, hC, bot_le, (maj_iff v s _).2 le_rfl⟩
  asleep _ _ h := absurd trivial h
  onParent := by
    rintro s v _ ⟨rfl, rfl⟩
    exact ⟨(by decide : ∀ v : N3, g < home v) v, has_low (v := v) le_rfl⟩
  votes s v _ := by
    refine ⟨_, head v s, ?_, fun h => h.elim⟩
    change (∃ Q ∈ run.open P v s, Q.parent = vote s v ∧ _) ∨ _
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exact Or.inl ⟨⟨home v, g, ⟨∅, ∅, 0⟩⟩, ⟨⟨rfl, rfl⟩, cross_home v 0⟩, rfl, rfl⟩
    · refine Or.inr ⟨fun Q hQ => absurd hQ.1.1 (by omega), ?_⟩
      change vote (s + 1) v = vote s v
      unfold vote; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  proposes _ _ _ h := h.elim

/-! ## Finality -/

theorem even_in (T) : even ∈ sets T := by cases T <;> first | exact Or.inl rfl | rfl
theorem votes_x : {v | (v, 1, a) ∈ record.leaving x} = {v : N3 | v ≠ 2} := by ext v; simp [record, left]
theorem votes_y : {v | (v, 1, b) ∈ record.leaving y} = {v : N3 | v ≠ 1} := by ext v; simp [record, left]
theorem passed_x : Record.Passed (twoThirdsOfEach sets) (record.leaving x) (1, a) := by
  refine ⟨⟨_, even_in a⟩, fun u hu => ?_⟩
  rw [votes_x, weigh, weigh_all]
  rcases hu with rfl | rfl <;> decide
theorem passed_y : Record.Passed (twoThirdsOfEach sets) (record.leaving y) (1, b) := by
  refine ⟨⟨_, even_in b⟩, fun u hu => ?_⟩
  rw [votes_y, weigh, weigh_all]
  rcases hu with rfl | rfl <;> decide
theorem not_enough : ¬ twoThirdsOfEach sets a {v | (v, 1, b) ∈ record.leaving y} := by
  rintro ⟨-, h⟩
  have h := h (more 1) (Or.inr rfl)
  rw [votes_y, weigh, weigh_all] at h
  revert h; decide

theorem finality : record.Rules (twoThirdsOfEach sets) where
  tree := tree
  leave c h h1 h2 := by
    have h2 : h < height c := h2
    obtain rfl : h = 1 := by have := (by decide : ∀ c, height c ≤ 2) c; omega
    rcases (by decide : ∀ c, 1 < height c → c = x ∨ c = y) c h2 with rfl | rfl
    · exact ⟨a, by decide, rfl, passed_x⟩
    · exact ⟨b, by decide, rfl, passed_y⟩
  finalize _ _ _ h := by cases h

/-- After slot 2 a node writes a slow lock on its block. It holds it in slot 3. -/
theorem holds_home (v : N3) : home v ∈ P.holds run v 3 := by
  classical
  set Λ : Locks N3 Blk := (Today.locks size com 2 2).within Φ
  set D := run.diary twoProposals v
  have h1 : (⟨"slow", home v, 4⟩ : Lock Blk) ∈ Λ.writes 2 (fun i _ => D.notes i) (Λ.trims v 2 '' Λ.next v D 2 (Λ.held v D 2)) :=
    Or.inl ⟨rfl, ⟨by omega, fun i _ hi => ⟨home v, congrArg some (ite_eq_right (by omega)), le_rfl⟩⟩, rfl⟩
  have h2 : home v ∈ (Φ v (4 * 2 + 6)).cross := ⟨bot_le, home v, stop_low (Or.inl rfl), le_rfl⟩
  refine ⟨Λ.trims v 2 ⟨"slow", home v, 4⟩, ⟨?_, le_rfl⟩, highestUpTo_eq (Or.inl ⟨h2, le_rfl⟩)⟩
  exact Set.mem_of_mem_of_subset (Set.mem_image_of_mem _ (Or.inr h1)) (ite_eq_right (Option.some_ne_none (home v) : (D.notes 2).result ≠ none)).ge

theorem tied : Tied record justified K (P.locked run) run Set.univ (enough := twoThirdsOfEach sets) where
  grows := by decide
  justifies c h J hJ := by
    cases c <;> cases hJ
    · exact ⟨by decide, rfl, passed_x⟩
    · exact ⟨by decide, rfl, passed_y⟩
  same _ _ := rfl
  knows := {
    finite := fun _ _ => Set.toFinite _
    below := fun _ _ _ hb _ hc => hb.imp hc.trans (Or.imp hc.trans id) }
  genesis _ _ := Or.inl (by decide)
  root _ _ := Or.inl rfl
  pair v t p hp := by
    have hp : (if 18 ≤ t then some (1, home v) else none) = some p := hp
    split at hp
    · next h =>
      cases hp
      exact ⟨if v = 2 then y else x, Or.inr (Or.inr h), (by decide : ∀ v : N3, justified (if v = 2 then y else x) = some (1, home v)) v⟩
    · cases hp
  signed _ t c hc h T u _ hT := by
    have hT : left c u T := hT.2
    have ht : 18 ≤ t := by
      rcases hc with hc | hc | h
      · exact absurd hT ((by decide : ∀ c u T, c ≤ a → ¬ left c u T) c u T hc)
      · exact absurd hT ((by decide : ∀ c u T, c ≤ b → ¬ left c u T) c u T hc)
      · exact h
    obtain ⟨v, hv⟩ := (by decide : ∀ c u T, left c u T → ∃ v : N3, T ≤ home v) c u T hT
    exact ⟨14, by omega, v, Or.inl ⟨by omega, _, holds_home v, hv⟩⟩

theorem runs : Runs 2 2 w sets com rank run record justified K Set.univ where
  ranks := by intro c d; revert c d; decide
  chain := follows
  finality := finality
  tied := tied
  enough T _ := ⟨even, even_in T, by rw [Set.compl_univ, (Weights.weightsCount N3 fun _ => even).empty 0, weigh_all]; decide⟩

theorem branchesDiffer : BranchesDiffer := by
  refine ⟨N3, Blk, inferInstance, inferInstance, inferInstance, w, sets, com, rank, run, record, justified, K, runs, fun _ _ _ T T' _ _ _ => ⟨even, even_in T, even_in T'⟩, fun c h T hT u hu => ?_,
    0, 18, x, Or.inr (Or.inr le_rfl), y, Or.inr (Or.inr le_rfl), 1, a, b, by unfold OneChain; decide, passed_x, passed_y, not_enough⟩
  rw [show offenders record h = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, h, _⟩ => h.elim, (Weights.weightsCount N3 fun _ => u).empty 0, weigh_all]
  have hu : u = even ∨ u = more 1 ∨ u = more 0 := by cases T <;> first | exact hu.imp id Or.inl | exact hu.imp id Or.inr | exact Or.inl hu
  rcases hu with rfl | rfl | rfl <;> decide

end Consensus.Layers.TodayWeights.Branch
end
