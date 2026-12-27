module
public import ConsensusLeanTest.Layers.Combined.TodayFinality
import ConsensusLeanTest.Layers.Check.All
public import ConsensusLeanTest.Layers.Chain.Laws

public section

/-! # A run in which finality keeps growing

Not part of the design and not measured. There is one validator. Block `s` is proposed in slot `s`
and confirmed in it. The chain leaves a height every 3 slots: with block `3 j` it reaches height
`j + 1`, the validator signs for block `3 j + 1` when it holds a slow lock on `3 j`, and the vote is
in block `3 j + 3`. This block justifies block `3 j` and finalizes block `3 j - 3`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Today.Grows
open Chain Finality Framed

abbrev V := Unit
@[expose] def votes (s : Nat) : Votes V Nat := {x | x.2 = s}
/-- The highest block that is there at a time. -/
@[expose] def hi (t : Nat) : Nat := (t - 1) / 4
@[expose] def makes (s : Nat) : Proposal V Nat := ⟨s + 1, s, full (votes s) (4 * s + 4)⟩
@[expose] def root (t : Nat) : Nat := 3 * (hi t / 3) - 6

@[expose] def run : Run V Nat where
  voters _ := Set.univ
  others _ := ∅
  up _ _ := Set.univ
  vote s _ := s
  seen _ s _ := votes s
  has _ t := {b | b ≤ hi t}
  root _ t := root t
  early _ := ∅
  result _ s := some s
  received s _ := {Q | 1 ≤ s ∧ Q = makes (s - 1)}
  leaders s := {x | 1 ≤ s ∧ x = ((), makes (s - 1))}

/-- The vote with which the chain leaves height `j + 1`. -/
@[expose] def cast (j : Nat) : FinalityVote Nat := ⟨j + 1, 3 * j, false, if 1 ≤ j then some (j, 3 * j - 3) else none⟩
@[expose] def on (b : Nat) : Set (V × FinalityVote Nat) := {x | ∃ j, 3 * j + 3 ≤ b ∧ x.2 = cast j}
@[expose] def record : Record V Nat where
  height b := b / 3 + 1
  final b := if 6 ≤ b then some (b / 3 - 1, 3 * (b / 3) - 6) else none
  leaving b := {x | ∃ y, (x.1, y) ∈ on b ∧ y.height = x.2.1 ∧ y.block = x.2.2}
  finalizing b := {x | ∃ y, (x.1, y) ∈ on b ∧ y.final = some x.2}
@[expose] def justified (b : Nat) : Option (Nat × Nat) := if 3 ≤ b then some (b / 3, 3 * (b / 3) - 3) else none
@[expose] def K (_ : V) (t : Nat) : Known Nat := ⟨{b | b ≤ hi t}, root t, justified (hi t)⟩
@[expose] def e : FinalityRun V Nat where
  slot b := b
  votes := on
  knows := K
  turn _ t := t % 12 = 10
  source _ t := if t % 12 = 10 then some (3 * (t / 12) + 1) else none
  sends _ t := {x | t % 12 = 10 ∧ x = cast (t / 12)}
  timeout := 15
  wait := 11
  way := 1

abbrev com (_ : Nat) : Set V := Set.univ
abbrev Φ (v : V) (t : Nat) : Limits Nat := (K v t).limits record
noncomputable abbrev count (_ : Nat) (A : Set V) : Nat := A.ncard
noncomputable abbrev P : Parts V Nat := goldilocks 2 2 com id Φ run.domain

/-! ## Votes and limits -/

theorem one : (Set.univ : Set V).ncard = 1 := by rw [Set.ncard_univ]; simp
theorem hi_le {s t : Nat} (h : t ≤ 4 * s + 6) : hi t ≤ s + 1 := by unfold hi; omega
theorem le_hi {s t : Nat} (h : 4 * s < t) : s ≤ hi t := by unfold hi; omega
theorem hi_mono {t t' : Nat} (h : t ≤ t') : hi t ≤ hi t' := by unfold hi; omega
theorem root_le {s t : Nat} (h : t ≤ 4 * s + 6) : root t ≤ s := by have := hi_le h; unfold root; omega
theorem heard_all (s) : heard (votes s) = Set.univ := Set.eq_univ_of_forall fun _ => ⟨s, rfl⟩
theorem twice_none (s) : votedTwice (votes s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.trans h2.symm)
theorem support_eq (s C : Nat) : support (votes s) (votes s) C = {_v | C ≤ s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => h2.trans (le_of_eq h1), fun h => ⟨⟨s, rfl, h⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩⟩
theorem size_support (s C : Nat) : (support (votes s) (votes s) C).ncard = if C ≤ s then 1 else 0 := by
  rw [support_eq]; split
  · rw [show {_v : V | C ≤ s} = Set.univ from Set.eq_univ_of_forall fun _ => ‹_›, one]
  · rw [show {_v : V | C ≤ s} = ∅ from Set.eq_empty_of_forall_notMem fun _ => ‹_›, Set.ncard_empty]
theorem maj_iff (n s C : Nat) : Majority count n (votes s) (votes s) C ↔ C ≤ s := by
  unfold Majority count; rw [heard_all, size_support, one]; split <;> simp_all
theorem look_eq (v s d t) (hd : 1 ≤ d) (ht : t ≤ 4 * s + 6) : run.look v s d t = full (votes s) t :=
  congrArg (fun S => (⟨votes s, S, t⟩ : Look V Nat)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by
    rw [show x.2 = s from hx]; exact ⟨le_hi (by omega), root_le ht⟩⟩⟩)
theorem view_eq (v s) : run.view twoProposals v s = full (votes s) (4 * s + 5) := by
  have sub : Prod.snd '' run.taken twoProposals v s ⊆ votes s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show run.seen v s 5 = votes s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq v s _ _ (by omega) (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look V Nat)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

theorem stop {v : V} {C t : Nat} (h1 : C ≤ hi t) (h2 : root t ≤ C) (h3 : hi t ≤ C + 1) : C ∈ (Φ v t).stop := by
  refine ⟨h1, h2, Or.inr ⟨fun c hc => ?_, fun J hJ => ?_⟩⟩
  · have hc : c ≤ hi t := hc
    change c / 3 + 1 ≤ C / 3 + 1 + 1; omega
  · have hJ : justified (hi t) = some (C / 3 + 1, J) := hJ
    unfold justified at hJ
    split at hJ
    · have := Option.some.inj hJ
      have h4 := congrArg Prod.fst this
      have h5 := congrArg Prod.snd this
      dsimp only at h4 h5
      omega
    · cases hJ
theorem stop_head {v : V} {s t : Nat} (h4 : 4 * s < t) (h5 : t ≤ 4 * s + 6) : s ∈ (forHead Φ run.domain v s t).stop := by
  have h := stop (v := v) (le_hi h4) (root_le h5) (hi_le h5)
  unfold forHead
  split
  · exact ⟨h, fun _ => ⟨le_hi (by omega), Or.inl (le_hi (by omega))⟩⟩
  · exact h
theorem cross_head {v : V} {s t C : Nat} (h4 : 4 * s < t) (h5 : t ≤ 4 * s + 6) (h : root t ≤ C) (hC : C ≤ s) : C ∈ (forHead Φ run.domain v s t).cross :=
  ⟨by rw [forHead_root]; exact h, s, stop_head h4 h5, hC⟩

/-! ## Locks -/

theorem locks_ok : let Λ : Locks V Nat := locks count com 2 2
    Λ.writes.Sound 2 ∧ (Λ.within Φ).Lowers ∧ Λ.writes.Covers 2 2 ∧ (locks (B := Nat) count com 2 2).Lowers :=
  have h := locks_laws (V := V) (B := Nat) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers GiveUp.givingUpKeeps count com 2 2 (Paper.numbersCount V)
  ⟨h.1, (limitsWork.moves V Nat count id (locks count com 2 2) Φ run.domain twoProposals run (Paper.numbersCount V)).lowers h.2.1, h.2.2.1, h.2.1⟩
theorem ntree : Chain.Tree Nat := fun a b _ _ _ => le_total a b
theorem locks_low {v s X} (h : X ∈ run.mayBind P v s) : X ≤ s := by
  rcases (chainWorks.holding V Nat (byWalkIn count id Φ run.domain) ((locks count com 2 2).within Φ) twoProposals run 2 ntree locks_ok.1 locks_ok.2.1).resting v s X h with rfl | ⟨j, hj, u, R, hR, hX⟩
  · exact Nat.zero_le _
  · obtain rfl : j = R := Option.some.inj hR
    exact hX.trans hj.le


/-! ## The chain follows the rules -/

theorem head (v s) {t : Nat} (h4 : 4 * s + 4 ≤ t) (h5 : t ≤ 4 * s + 5) : run.Head P v s (full (votes s) t) s := by
  have low : ∀ X ∈ insert (forHead Φ run.domain v s t).root (P.binds run v s (full (votes s) t)), X ≤ s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact root_le (by omega)
    · exact locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  obtain ⟨X, hX⟩ := greatest (((Set.finite_Iic s)).subset low) ⟨_, Or.inl rfl⟩ fun X _ Y _ => le_total X Y
  have hroot : root t ≤ X := by have := hX.2 (Or.inl rfl); rwa [forHead_root] at this
  have counts : ∀ {C}, (heard (votes s)).ncard < 2 * score count s (full (votes s) t) C ↔ C ≤ s := fun {C} => by
    change _ < 2 * (votedTwice (votes s) ∪ support (votes s) (votes s) C).ncard ↔ _
    rw [twice_none, Set.empty_union, heard_all, one, size_support]; split <;> simp_all
  refine ⟨X, hX, ?_, Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, _, h8⟩ => ?_⟩
  · have go : ∀ n, X + n ≤ s → Relation.ReflTransGen (byScore count id (forHead Φ run.domain v s t).cross (forHead Φ run.domain v s t).stop s (full (votes s) t)).Step X (X + n) := by
      intro n
      induction n with
      | zero => exact fun _ => .refl
      | succ n ih =>
        intro hn
        have hc : X + (n + 1) ∈ (forHead Φ run.domain v s t).cross := cross_head (v := v) (s := s) (t := t) (by omega) (by omega) (by omega) hn
        refine (ih (by omega)).tail ⟨⟨Order.covBy_add_one _, hc, fun _ => counts.2 hn⟩, fun D hD hne => ?_⟩
        exact absurd (Nat.covBy_iff_add_one_eq.1 hD.1).symm hne
    have := go (s - X) (by have := low X hX.1; omega)
    rwa [Nat.add_sub_cancel' (low X hX.1)] at this
  · have := counts.1 (h8 (stop_head (t := t) (by omega) (by omega)))
    exact absurd h6.1 (not_lt.2 this)

theorem follows : run.Follows P where
  tree := ntree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl trivial, fun _ => h⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h _ hb := le_trans hb (hi_mono h)
  roots _ _ := rfl
  climbs _ t t' h := by have := hi_mono h; change root t ≤ root t'; unfold root; omega
  joined _ := le_rfl
  results s v _ C := by
    rw [look_eq v s 2 _ (by omega) (by omega)]
    change (∃ D, C ≤ D ∧ root (4 * s + 6) ≤ D ∧ Majority count s (votes s) (votes s) D) ↔ ∃ R, some s = some R ∧ C ≤ R
    simp only [maj_iff]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨s, (Option.some.inj h1) ▸ h2, root_le le_rfl, le_rfl⟩⟩
  asleep _ _ h := absurd trivial h
  onParent s v Q hQ := by
    obtain ⟨h1, rfl⟩ := hQ
    exact ⟨Nat.lt_succ_self _, show s - 1 + 1 ≤ hi (4 * s + 1) from le_hi (by omega)⟩
  votes s v _ := by
    refine ⟨s, ?_, Or.inl ⟨makes s, ⟨⟨by omega, rfl⟩, ?_⟩, rfl, rfl⟩, fun h => h.elim⟩
    · rw [show run.view P.ballot v s = run.view twoProposals v s from rfl, view_eq]
      exact head v s (by omega) le_rfl
    · have h := stop (v := v) (t := 4 * s + 5) (C := s + 1) (le_hi (by omega)) ((root_le (s := s) (by omega)).trans (Nat.le_succ s)) ((hi_le (s := s) (by omega)).trans (Nat.le_succ _))
      change s + 1 ∈ (forHead Φ run.domain v s (4 * s + 5)).cross
      refine ⟨by rw [forHead_root]; exact h.2.1, s + 1, ?_, le_rfl⟩
      unfold forHead
      rw [ite_eq_left rfl]
      exact ⟨h, fun _ => ⟨h.1, Or.inr ⟨makes s, ⟨by omega, rfl⟩, le_rfl⟩⟩⟩
  proposes s p Q h := by
    obtain ⟨-, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨trivial, Nat.lt_succ_self s, (look_eq _ _ _ _ (by omega) (by omega)).symm, s, head _ s le_rfl (by omega), rfl⟩

theorem good (s) : run.Good P.toCount s where
  arrive _ _ _ _ := rfl
  blocks _ _ _ _ _ := le_hi (s := s) (by omega)
  majority := by change (∅ : Set V).ncard < (Set.univ : Set V).ncard; rw [Set.ncard_empty, one]; exact Nat.one_pos
  relay _ _ _ _ _ _ _ _ := ⟨fun _ _ h => Or.inl h, fun _ h _ => le_trans h (hi_mono (by omega))⟩
  earlier i _ _ _ _ _ _ := le_hi (s := i) (by omega)
  proposal x hx _ _ _ _ := ⟨hx.1, congrArg Prod.snd hx.2⟩

/-! ## Finality -/

theorem two {T : Nat} {S : Set V} : twoThirds V Nat T S ↔ S.Nonempty := by
  unfold twoThirds
  rw [show Nat.card V = 1 by simp]
  constructor
  · intro h
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.1 h0, Set.ncard_empty] at h
    omega
  · rintro ⟨u, hu⟩
    rw [show S = Set.univ from Set.eq_univ_of_forall fun _ => hu, one]
    omega
theorem left {b h T} {u : V} : (u, h, T) ∈ record.leaving b ↔ ∃ j, 3 * j + 3 ≤ b ∧ h = j + 1 ∧ T = 3 * j :=
  ⟨fun ⟨_, ⟨j, h1, h2⟩, h3, h4⟩ => ⟨j, h1, h3.symm.trans (congrArg FinalityVote.height h2), h4.symm.trans (congrArg FinalityVote.block h2)⟩,
    fun ⟨j, h1, h2, h3⟩ => ⟨cast j, ⟨j, h1, rfl⟩, h2.symm, h3.symm⟩⟩
theorem cast_final {j p} : (cast j).final = some p ↔ 1 ≤ j ∧ p = (j, 3 * j - 3) := by
  unfold cast; dsimp only
  by_cases h : 1 ≤ j <;> simp [h, eq_comm]
theorem fins {b p} {u : V} : (u, p) ∈ record.finalizing b ↔ ∃ j, 3 * j + 3 ≤ b ∧ 1 ≤ j ∧ p = (j, 3 * j - 3) :=
  ⟨fun ⟨_, ⟨j, h1, h2⟩, h3⟩ => ⟨j, h1, cast_final.1 (h2 ▸ h3)⟩, fun ⟨j, h1, h2⟩ => ⟨cast j, ⟨j, h1, rfl⟩, cast_final.2 h2⟩⟩
theorem just {b : Nat} {p : Nat × Nat} : justified b = some p ↔ 3 ≤ b ∧ p = (b / 3, 3 * (b / 3) - 3) := by
  unfold justified; by_cases h : 3 ≤ b <;> simp [h, eq_comm]
theorem final {b : Nat} {p : Nat × Nat} : record.final b = some p ↔ 6 ≤ b ∧ p = (b / 3 - 1, 3 * (b / 3) - 6) := by
  change (if 6 ≤ b then _ else _) = _ ↔ _; by_cases h : 6 ≤ b <;> simp [h, eq_comm]
theorem enters {b T : Nat} : record.Enters b T ↔ T = 3 * (b / 3) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2 : T / 3 + 1 = b / 3 + 1 := h2
    by_contra h
    have : (3 * (b / 3)) / 3 + 1 < b / 3 + 1 := h3 (3 * (b / 3)) (by change 3 * (b / 3) < T; omega)
    omega
  · rintro rfl
    refine ⟨by change 3 * (b / 3) ≤ b; omega, by change (3 * (b / 3)) / 3 + 1 = b / 3 + 1; omega, fun a h => ?_⟩
    have h : a < 3 * (b / 3) := h
    change a / 3 + 1 < b / 3 + 1; omega

theorem rules : record.Rules (twoThirds V Nat) where
  tree := ntree
  leave b h h1 h2 := by
    have h2 : h < b / 3 + 1 := h2
    refine ⟨3 * (h - 1), by change 3 * (h - 1) ≤ b; omega, by change 3 * (h - 1) / 3 + 1 = h; omega, two.2 ⟨(), left.2 ⟨h - 1, by omega, by omega, rfl⟩⟩⟩
  finalize b h T hb := by
    obtain ⟨h1, h2⟩ := final.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨by omega, by change _ < b / 3 + 1; omega, by change 3 * (b / 3) - 6 ≤ b; omega, two.2 ⟨(), left.2 ⟨b / 3 - 2, by omega, by omega, by omega⟩⟩,
      two.2 ⟨(), fins.2 ⟨b / 3 - 1, by omega, by omega, by congr 1; omega⟩⟩⟩

theorem signed {v t b h T} (hb : b ∈ run.has v t) {u : V} (hu : (u, h, T) ∈ record.leaving b) :
    ∃ j, h = j + 1 ∧ T = 3 * j ∧ 12 * j + 10 < t ∧ 3 * j + 3 ≤ b := by
  obtain ⟨j, h1, h2, h3⟩ := left.1 hu
  have hb : b ≤ (t - 1) / 4 := hb
  exact ⟨j, h2, h3, by omega, h1⟩

/-! ## Locks for finality -/

theorem knows : Knows run.has := ⟨fun _ t => Set.finite_Iic (hi t), fun _ _ _ hb _ ha => le_trans ha hb⟩

/-- **The validator holds a lock on `C`** from the count of slot `C + 1` on: a slow lock on two
results. -/
theorem holds {C : Nat} : ∃ X ∈ P.holds run () (C + 2), C ≤ X := by
  classical
  let Λ := (locks (B := Nat) count com 2 2).within Φ
  let D := run.diary twoProposals ()
  let L : Lock Nat := ⟨"slow", C, C + 3⟩
  have hw : L ∈ Λ.next () D (C + 1) (Λ.held () D (C + 1)) ∪ Λ.writes (C + 1) (fun i _ => D.notes i) (Λ.trims () (C + 1) '' Λ.next () D (C + 1) (Λ.held () D (C + 1))) :=
    Or.inr (Or.inl ⟨rfl, ⟨by omega, fun i _ h => ⟨i, rfl, show C ≤ i by omega⟩⟩, rfl⟩)
  have hr : root (4 * (C + 1) + 6) ≤ C := by unfold root hi; omega
  have hc : C ∈ (Φ () (4 * (C + 1) + 6)).cross :=
    ⟨hr, C + 1, stop (le_hi (by omega)) (hr.trans (Nat.le_succ C)) (hi_le le_rfl), Nat.le_succ C⟩
  have hb : (Λ.trims () (C + 1) L).block = C := highestUpTo_eq (X := C) (Or.inl ⟨hc, le_rfl⟩)
  have hs : Λ.trims () (C + 1) L ∈ Λ.held () D (C + 2) := by
    refine ⟨?_, le_rfl⟩
    unfold Locks.stored
    split
    · next h => cases h
    · exact ⟨L, hw, rfl⟩
  exact ⟨_, ⟨_, hs, rfl⟩, hb.ge⟩

/-! ## All conditions -/

theorem tied : Tied record justified K (P.locked run) run Set.univ where
  grows a b h := by have h : a ≤ b := h; change a / 3 + 1 ≤ b / 3 + 1; omega
  justifies b h J hb := by
    obtain ⟨h1, h2⟩ := just.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨by change 3 * (b / 3) - 3 ≤ b; omega, by change (3 * (b / 3) - 3) / 3 + 1 = _; omega, two.2 ⟨(), left.2 ⟨b / 3 - 1, by omega, by omega, by omega⟩⟩⟩
  same _ _ := rfl
  knows := knows
  genesis _ _ := Nat.zero_le _
  root v t := by
    by_cases h : 6 ≤ hi t
    · exact Or.inr ⟨hi t, le_refl (hi t), _, final.2 ⟨h, rfl⟩⟩
    · exact Or.inl (by change root t = 0; unfold root; omega)
  pair v t p h := ⟨hi t, le_refl (hi t), h⟩
  signed v t b hb h T u _ hu := by
    obtain ⟨j, rfl, rfl, h1, -⟩ := signed hb hu
    obtain ⟨X, h2, h3⟩ := holds (C := 3 * j)
    exact ⟨12 * j + 10, h1, u, Or.inl ⟨by omega, X, by rwa [show (12 * j + 10 - 2) / 4 = 3 * j + 2 by omega], h3⟩⟩

theorem runs : Runs 2 2 com id run record justified K Set.univ where
  ranks := fun _ _ h => h
  chain := follows
  finality := rules
  tied := tied
  enough := by simp

theorem moves : Moves record justified e where
  finite b := Set.finite_Iic b
  later _ _ h := le_of_lt h
  rises _ _ h _ := h
  leaving b u h T := Iff.rfl
  step a b hab T hT := by
    obtain rfl : a + 1 = b := Nat.covBy_iff_add_one_eq.1 hab
    obtain rfl := enters.1 hT
    by_cases h : (a + 1) / 3 = a / 3
    · refine Or.inl ⟨congrArg (· + 1) h, ?_⟩
      unfold justified; rw [h]; split <;> split <;> first | rfl | omega
    · refine Or.inr ⟨by change (a + 1) / 3 + 1 = a / 3 + 1 + 1; omega, Or.inl ⟨just.2 ⟨by omega, ?_⟩, fun h' J hJ h1 => ?_⟩⟩
      · exact Prod.ext (by change a / 3 + 1 = _; omega) (by change 3 * (a / 3) = _; omega)
      · obtain ⟨h2, h3⟩ := just.1 hJ
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        exact ⟨3 * ((a + 1) / 3) - 6, final.2 ⟨by omega, Prod.ext (by dsimp only; omega) rfl⟩⟩
  keeps a b h p hp := by
    have h : a ≤ b := h
    obtain ⟨h1, rfl⟩ := final.1 hp
    exact ⟨_, final.2 ⟨by omega, rfl⟩, by dsimp only; omega⟩
  enough a b hab _ T hT h := by
    obtain rfl : a + 1 = b := Nat.covBy_iff_add_one_eq.1 hab
    obtain ⟨u, x, ⟨j, h1, h2⟩, h3, -⟩ := two.1 h
    have h2 : x = cast j := h2
    subst h2
    have h3 : j + 1 = a / 3 + 1 := h3
    change a / 3 + 1 < (a + 1) / 3 + 1; omega
  timesOut a b hab _ T hT h _ := by
    obtain rfl : a + 1 = b := Nat.covBy_iff_add_one_eq.1 hab
    obtain rfl := enters.1 hT
    have h : 3 * (a / 3) + 15 ≤ a + 1 := h
    omega

theorem source {u t X} (h : e.source u t = some X) : t % 12 = 10 ∧ X = 3 * (t / 12) + 1 := by
  change (if t % 12 = 10 then _ else _) = _ at h
  split at h
  · next h1 => exact ⟨h1, (Option.some.inj h).symm⟩
  · cases h
theorem source_eq (u) {t} (h : t % 12 = 10) : e.source u t = some (3 * (t / 12) + 1) := ite_eq_left h

/-- The locks of this run, for signing. -/
noncomputable abbrev locks : SignerLocks Unit Nat := signerLocks 2 2 com id record K run

theorem signing (z) : Signing com locks run record justified K Set.univ e 0 z where
  awake _ _ _ _ _ := le_rfl
  knows u t := ⟨le_rfl, fun _ h => le_trans h (hi_mono (Nat.le_succ t)), le_rfl, by
    have := hi_mono (show t ≤ t + 1 by omega); change root t ≤ root (t + 1); unfold root; omega⟩
  below _ _ _ hb _ ha := le_trans ha hb
  pair _ t _ h := ⟨hi t, le_refl (hi t), h⟩
  turns u _ t _ _ := ⟨t + (21 - t % 12) % 12 + 1 - 12 * ((21 - t % 12) % 12 / 11), by
    change _ ∧ _ ≤ t + 11 ∧ _ % 12 = 10; omega⟩
  highest u _ t _ _ ht j h1 h2 C hw _ _ _ := by
    obtain ⟨L, hL, hC⟩ := hw
    have ht : t % 12 = 10 := ht
    refine ⟨_, source_eq u ht, le_trans hC ?_⟩
    obtain ⟨⟨R, hR, hLR⟩, -⟩ := hL.2.2.2.1.1
    obtain rfl : j = R := Option.some.inj hR
    have hLR : L.block ≤ j := hLR
    change L.block ≤ 3 * (t / 12) + 1; omega
  speaks u _ t X hX T hT := by
    obtain ⟨h1, rfl⟩ := source hX
    obtain rfl := enters.1 hT
    exact Or.inl ⟨t, le_rfl, _, ⟨h1, rfl⟩, by change t / 12 + 1 = (3 * (t / 12) + 1) / 3 + 1; omega, by change 3 * (t / 12) = _; omega⟩
  only u _ t x hx := by
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨X, h2, h3⟩ := holds (C := 3 * (t / 12))
    exact ⟨3 * (t / 12) + 1, le_hi (by omega), source_eq u h1, by change t / 12 + 1 = (3 * (t / 12) + 1) / 3 + 1; omega,
      enters.2 (by change 3 * (t / 12) = _; omega), Or.inl ⟨t, le_rfl, by omega, X, by rwa [show (t - 2) / 4 = 3 * (t / 12) + 2 by omega], h3⟩⟩
  timeout u _ t x hx h := by
    obtain ⟨-, rfl⟩ := hx
    cases h
  finality u _ t X hX x hx h J hJ _ := by
    obtain ⟨h1, rfl⟩ := source hX
    obtain ⟨-, rfl⟩ := hx
    obtain ⟨h2, h3⟩ := just.1 hJ
    exact Or.inl (cast_final.2 ⟨by omega, h3.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩)
  pending u _ t x hx p hp := by
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨h2, rfl⟩ := cast_final.1 hp
    exact ⟨_, source_eq u h1, _, le_rfl, just.2 ⟨by omega, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩⟩
  signed _ t b hb u _ x hx := by
    obtain ⟨j, h1, h2⟩ := hx
    have hb : b ≤ (t - 1) / 4 := hb
    exact ⟨12 * j + 10, by omega, by omega, (show x = cast j from h2).trans (congrArg cast (by omega))⟩
  carried s _ p Q hQ u _ t ht x hx h _ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    obtain ⟨h1, rfl⟩ := hx
    have h : t / 12 + 1 = s / 3 + 1 := h
    have ht : max t 0 + 1 ≤ 4 * (s + 1) := ht
    exact ⟨t / 12, by change 3 * (t / 12) + 3 ≤ s + 1; omega, rfl⟩
  proposes s p Q hQ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    exact ⟨Order.covBy_add_one _, Nat.lt_succ_self _⟩

theorem growing (z) : Growing com locks run record justified K Set.univ e 0 z where
  members _ := Set.subset_univ _
  half _ _ _ := by
    change (Set.univ : Set V).ncard < 2 * (Set.univ : Set V).ncard
    rw [Set.ncard_univ]
    simp
  few := by
    have : {v | record.Offends v} = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨b, b', h, T, T', hne, h1, h2⟩ => by
      obtain ⟨j, -, h3, h4⟩ := fins.1 h1
      obtain ⟨i, -, h5, h6⟩ := left.1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact hne (by omega)
    rw [this, Set.ncard_empty]; simp
  most := by simp
  slots s p Q hQ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    rfl
  moves := moves
  signing := signing z
  newest v t b hb p hp := by
    have hb : b ≤ hi t := hb
    obtain ⟨h1, rfl⟩ := final.1 hp
    change 3 * (b / 3) - 6 ≤ root t; unfold root; omega

theorem renewed : Renewed record P run 0 1 5 where
  good _ _ _ := good _
  stayed _ _ _ _ _ _ _ := trivial
  old _ b hb := by have hb : b ≤ 0 := hb; change b / 3 + 1 ≤ 1; omega
  raised := let ⟨X, h1, h2⟩ := holds (C := 3); ⟨(), X, h1, by change 1 < X / 3 + 1; omega⟩

end Grows

theorem growthHappens : GrowthHappens :=
  ⟨Unit, Nat, inferInstance, inferInstance, inferInstance, 2, 2, Grows.com, id, Grows.run, Grows.record, Grows.justified, Grows.K, Set.univ, Grows.e, 0, 1, 5, 5,
    le_rfl, le_rfl, by omega, le_rfl, by decide, by decide, le_rfl, le_rfl, Grows.runs, Grows.growing, Grows.renewed,
    fun s _ => ⟨Grows.good s, (), Grows.makes s, Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, fun _ _ _ h => h.2⟩⟩

end Consensus.Layers.Today

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.growthHappens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Today.growthHappens
end
