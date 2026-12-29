module
public import ConsensusLeanLayers.Combined.TodayBacked
public import ConsensusLeanLayers.Combined.TodayFinality
import ConsensusLeanLayers.Check.All
public import ConsensusLeanLayers.Chain.Laws

public section

/-! # A run in which finality keeps growing

Not part of the design and not measured. Validator `z` is on every committee, alone. Block `s` is
proposed in slot `s` and confirmed in it. The chain leaves a height every 3 slots: with block `3 j`
it reaches height `j + 1`, validators sign for block `3 j + 1` when they hold a slow lock on `3 j`,
and the vote is in block `3 j + 3`. This block justifies block `3 j` and finalizes block `3 j - 3`.

Here there is one validator. All but the last section allows more, who may turn faulty (`live`),
and any votes of the faulty on the chains (`on`). `Check/TodayChangeRun` uses this. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today.Grows
open Chain Finality Framed

section
variable {V : Type} (z : V) (live : Nat → Set V) (on : Nat → Set (V × FinalityVote Nat))

@[expose] def votes (s : Nat) : Votes V Nat := {x | x = (z, s)}
/-- The highest block that is there at a time. -/
@[expose] def hi (t : Nat) : Nat := (t - 1) / 4
@[expose] def makes (s : Nat) : Proposal V Nat := ⟨s + 1, s, full (votes z s) (4 * s + 4)⟩
@[expose] def root (t : Nat) : Nat := 3 * (hi t / 3) - 6

open Classical in
@[expose] noncomputable def run : Run V Nat where
  voters _ := {z}
  others _ := ∅
  up s d := live (4 * s + d)
  vote s _ := s
  seen _ s _ := votes z s
  has _ t := {b | b ≤ hi t}
  root _ t := root t
  early _ := ∅
  result v s := if v ∈ live (4 * s + 6) then some s else none
  received s _ := {Q | 1 ≤ s ∧ Q = makes z (s - 1)}
  leaders s := {x | 1 ≤ s ∧ x = (z, makes z (s - 1))}

/-- The vote with which the chain leaves height `j + 1`. -/
@[expose] def cast (j : Nat) : FinalityVote Nat := ⟨j + 1, 3 * j, false, if 1 ≤ j then some (j, 3 * j - 3) else none⟩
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

abbrev com (_ : Nat) : Set V := {z}
abbrev Φ (v : V) (t : Nat) : Limits Nat := (K v t).limits (record on)
noncomputable abbrev count (_ : Nat) (A : Set V) : Nat := A.ncard
noncomputable abbrev P : Parts V Nat := goldilocks 2 2 (com z) id (Φ on) (run z live).domain

/-- **What the run asks of who is honest and of the votes on its chains.** Validator `z` is always
honest. Blocks have the votes of all who are honest when they are proposed, and what a block has of
somebody honest is what it signed. -/
structure Fine : Prop where
  here : ∀ t, z ∈ live t
  less : ∀ t t', t ≤ t' → live t' ⊆ live t
  puts : ∀ b j, ∀ u ∈ live (4 * b), 3 * j + 3 ≤ b → (u, cast j) ∈ on b
  own : ∀ t, ∀ u ∈ live t, ∀ b ≤ hi t, ∀ x, (u, x) ∈ on b → ∃ j, 3 * j + 3 ≤ b ∧ x = cast j

/-- **What it asks of the quorum rule**: nothing is enough without `z`, and the votes on the chains
are. -/
structure Enough (enough : Nat → Set V → Prop) : Prop where
  needs : ∀ T S, enough T S → z ∈ S
  leave : ∀ b j, 3 * j + 3 ≤ b → Record.Passed enough ((record on).leaving b) (j + 1, 3 * j)
  final : ∀ b j, 1 ≤ j → 3 * j + 3 ≤ b → Record.Passed enough ((record on).finalizing b) (j, 3 * j - 3)
end

section
variable {V : Type} [Finite V] {z : V} {live : Nat → Set V} {on : Nat → Set (V × FinalityVote Nat)}

/-! ## Votes and limits -/

theorem one : ({z} : Set V).ncard = 1 := Set.ncard_singleton z
theorem hi_le {s t : Nat} (h : t ≤ 4 * s + 6) : hi t ≤ s + 1 := by unfold hi; omega
theorem le_hi {s t : Nat} (h : 4 * s < t) : s ≤ hi t := by unfold hi; omega
theorem hi_mono {t t' : Nat} (h : t ≤ t') : hi t ≤ hi t' := by unfold hi; omega
theorem root_le {s t : Nat} (h : t ≤ 4 * s + 6) : root t ≤ s := by have := hi_le h; unfold root; omega
theorem heard_all (s) : heard (votes z s) = {z} := Set.ext fun _ => ⟨fun ⟨_, h⟩ => congrArg Prod.fst h, fun h => ⟨s, Prod.ext h rfl⟩⟩
theorem twice_none (s) : votedTwice (votes z s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
theorem support_eq (s C : Nat) : support (votes z s) (votes z s) C = {v | v = z ∧ C ≤ s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => ⟨congrArg Prod.fst h1, h2.trans (congrArg Prod.snd h1).le⟩, fun ⟨h0, h⟩ => ⟨⟨s, Prod.ext h0 rfl, h⟩, fun _ _ h1 h2 => (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm⟩⟩
theorem size_support (s C : Nat) : (support (votes z s) (votes z s) C).ncard = if C ≤ s then 1 else 0 := by
  rw [support_eq]; split
  · rw [show {v : V | v = z ∧ C ≤ s} = {z} from Set.ext fun _ => and_iff_left ‹_›, one]
  · rw [show {v : V | v = z ∧ C ≤ s} = ∅ from Set.eq_empty_of_forall_notMem fun _ h => absurd h.2 ‹_›, Set.ncard_empty]
theorem maj_iff (n s C : Nat) : Majority count n (votes z s) (votes z s) C ↔ C ≤ s := by
  unfold Majority count; rw [heard_all, size_support, one]; split <;> simp_all
theorem look_eq (v s d t) (hd : 1 ≤ d) (ht : t ≤ 4 * s + 6) : (run z live).look v s d t = full (votes z s) t :=
  congrArg (fun S => (⟨votes z s, S, t⟩ : Look V Nat)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by
    rw [show x.2 = s from congrArg Prod.snd hx]; exact ⟨le_hi (by omega), root_le ht⟩⟩⟩)
theorem view_eq (v s) : (run z live).view twoProposals v s = full (votes z s) (4 * s + 5) := by
  have sub : Prod.snd '' (run z live).taken twoProposals v s ⊆ votes z s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show (run z live).seen v s 5 = votes z s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq v s _ _ (by omega) (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look V Nat)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

theorem stop {v : V} {C t : Nat} (h1 : C ≤ hi t) (h2 : root t ≤ C) (h3 : hi t ≤ C + 1) : C ∈ (Φ on v t).stop := by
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
theorem stop_head {v : V} {s t : Nat} (h4 : 4 * s < t) (h5 : t ≤ 4 * s + 6) : s ∈ (forHead (Φ on) (run z live).domain v s t).stop := by
  have h := stop (on := on) (v := v) (le_hi h4) (root_le h5) (hi_le h5)
  unfold forHead
  split
  · exact ⟨h, fun _ => ⟨le_hi (by omega), Or.inl (le_hi (by omega))⟩⟩
  · exact h
theorem cross_head {v : V} {s t C : Nat} (h4 : 4 * s < t) (h5 : t ≤ 4 * s + 6) (h : root t ≤ C) (hC : C ≤ s) : C ∈ (forHead (Φ on) (run z live).domain v s t).cross :=
  ⟨by rw [forHead_root]; exact h, s, stop_head h4 h5, hC⟩

/-! ## Results and locks -/

theorem result_at {v : V} {s : Nat} (h : v ∈ live (4 * s + 6)) : (run z live).result v s = some s := ite_eq_left h
theorem result_is {v : V} {s R : Nat} (h : (run z live).result v s = some R) : R = s := by
  by_cases hv : v ∈ live (4 * s + 6)
  · exact Option.some.inj (h.symm.trans (result_at hv))
  · exact nomatch h.symm.trans (ite_eq_right hv : (run z live).result v s = none)
theorem locks_ok : let Λ : Locks V Nat := locks count (com z) 2 2
    Λ.writes.Sound 2 ∧ (Λ.within (Φ on)).Lowers ∧ Λ.writes.Covers 2 2 ∧ (locks (B := Nat) count (com z) 2 2).Lowers :=
  have h := locks_laws (V := V) (B := Nat) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers GiveUp.givingUpKeeps count (com z) 2 2 (Paper.numbersCount V)
  ⟨h.1, (limitsWork.moves V Nat count id (locks count (com z) 2 2) (Φ on) (run z fun _ => ∅).domain twoProposals (run z fun _ => ∅) (Paper.numbersCount V)).lowers h.2.1, h.2.2.1, h.2.1⟩
theorem ntree : Chain.Tree Nat := fun a b _ _ _ => le_total a b
theorem locks_low {v s X} (h : X ∈ (run z live).mayBind (P z live on) v s) : X ≤ s := by
  rcases (chainWorks.holding V Nat (byWalkIn count id (Φ on) (run z live).domain) ((locks count (com z) 2 2).within (Φ on)) twoProposals (run z live) 2 ntree (locks_ok (on := on)).1 (locks_ok (on := on)).2.1).resting v s X h with rfl | ⟨j, hj, u, R, hR, hX⟩
  · exact Nat.zero_le _
  · exact hX.trans ((result_is (z := z) hR).le.trans hj.le)

/-! ## The chain follows the rules -/

theorem head (v s) {t : Nat} (h4 : 4 * s + 4 ≤ t) (h5 : t ≤ 4 * s + 5) : (run z live).Head (P z live on) v s (full (votes z s) t) s := by
  have low : ∀ X ∈ insert (forHead (Φ on) (run z live).domain v s t).root ((P z live on).binds (run z live) v s (full (votes z s) t)), X ≤ s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact root_le (by omega)
    · exact locks_low (Or.inr (Or.inl ⟨_, hX⟩))
  obtain ⟨X, hX⟩ := greatest (((Set.finite_Iic s)).subset low) ⟨_, Or.inl rfl⟩ fun X _ Y _ => le_total X Y
  have hroot : root t ≤ X := by have := hX.2 (Or.inl rfl); rwa [forHead_root] at this
  have counts : ∀ {C}, (heard (votes z s)).ncard < 2 * score count s (full (votes z s) t) C ↔ C ≤ s := fun {C} => by
    change _ < 2 * (votedTwice (votes z s) ∪ support (votes z s) (votes z s) C).ncard ↔ _
    rw [twice_none, Set.empty_union, heard_all, one, size_support]; split <;> simp_all
  refine ⟨X, hX, ?_, Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, _, h8⟩ => ?_⟩
  · have go : ∀ n, X + n ≤ s → Relation.ReflTransGen (byScore count id (forHead (Φ on) (run z live).domain v s t).cross (forHead (Φ on) (run z live).domain v s t).stop s (full (votes z s) t)).Step X (X + n) := by
      intro n
      induction n with
      | zero => exact fun _ => .refl
      | succ n ih =>
        intro hn
        have hc : X + (n + 1) ∈ (forHead (Φ on) (run z live).domain v s t).cross := cross_head (v := v) (s := s) (t := t) (by omega) (by omega) (by omega) hn
        refine (ih (by omega)).tail ⟨⟨Order.covBy_add_one _, hc, fun _ => counts.2 hn⟩, fun D hD hne => ?_⟩
        exact absurd (Nat.covBy_iff_add_one_eq.1 hD.1).symm hne
    have := go (s - X) (by have := low X hX.1; omega)
    rwa [Nat.add_sub_cancel' (low X hX.1)] at this
  · have := counts.1 (h8 (stop_head (t := t) (by omega) (by omega)))
    exact absurd h6.1 (not_lt.2 this)

section Honest
variable (F : Fine z live on)
include F

theorem follows : (run z live).Follows (P z live on) where
  tree := ntree
  start _ _ := rfl
  genuine _ _ _ _ _ h := ⟨Or.inl (congrArg Prod.fst h), fun _ => congrArg Prod.snd h⟩
  before _ _ _ h := F.less _ _ (Nat.add_le_add_left h _)
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h _ hb := le_trans hb (hi_mono h)
  roots _ _ := rfl
  climbs _ t t' h := by have := hi_mono h; change root t ≤ root t'; unfold root; omega
  joined s v hv := by obtain rfl : v = z := hv; exact F.here _
  results s v hv C := by
    rw [look_eq v s 2 _ (by omega) (by omega)]
    change (∃ D, C ≤ D ∧ root (4 * s + 6) ≤ D ∧ Majority count s (votes z s) (votes z s) D) ↔ ∃ R, (run z live).result v s = some R ∧ C ≤ R
    rw [result_at hv]
    simp only [maj_iff]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨s, (Option.some.inj h1) ▸ h2, root_le le_rfl, le_rfl⟩⟩
  asleep _ _ h := ite_eq_right h
  onParent s v Q hQ := by
    obtain ⟨h1, rfl⟩ := hQ
    exact ⟨Nat.lt_succ_self _, show s - 1 + 1 ≤ hi (4 * s + 1) from le_hi (by omega)⟩
  votes s v _ := by
    refine ⟨s, ?_, Or.inl ⟨makes z s, ⟨⟨by omega, rfl⟩, ?_⟩, rfl, rfl⟩, fun h => h.elim⟩
    · rw [show (run z live).view (P z live on).ballot v s = (run z live).view twoProposals v s from rfl, view_eq]
      exact head v s (by omega) le_rfl
    · have h := stop (on := on) (v := v) (t := 4 * s + 5) (C := s + 1) (le_hi (by omega)) ((root_le (s := s) (by omega)).trans (Nat.le_succ s)) ((hi_le (s := s) (by omega)).trans (Nat.le_succ _))
      change s + 1 ∈ (forHead (Φ on) (run z live).domain v s (4 * s + 5)).cross
      refine ⟨by rw [forHead_root]; exact h.2.1, s + 1, ?_, le_rfl⟩
      unfold forHead
      rw [ite_eq_left rfl]
      exact ⟨h, fun _ => ⟨h.1, Or.inr ⟨makes z s, ⟨by omega, rfl⟩, le_rfl⟩⟩⟩
  proposes s p Q h := by
    obtain ⟨-, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨F.here _, Nat.lt_succ_self s, (look_eq _ _ _ _ (by omega) (by omega)).symm, s, head _ s le_rfl (by omega), rfl⟩

omit F in
theorem good (s) : (run z live).Good (P z live on).toCount s where
  arrive _ hx _ _ := Prod.ext hx rfl
  blocks _ _ _ _ _ := le_hi (s := s) (by omega)
  majority := by change (∅ : Set V).ncard < ({z} : Set V).ncard; rw [Set.ncard_empty, one]; exact Nat.one_pos
  relay _ _ _ _ _ _ _ _ := ⟨fun _ _ h => Or.inl h, fun _ h _ => le_trans h (hi_mono (by omega))⟩
  earlier i _ _ _ _ _ _ := le_hi (s := i) (by omega)
  proposal x hx _ _ _ _ := ⟨hx.1, congrArg Prod.snd hx.2⟩

/-! ## Finality -/

omit F [Finite V] in
theorem cast_final {j p} : (cast j).final = some p ↔ 1 ≤ j ∧ p = (j, 3 * j - 3) := by
  unfold cast; dsimp only
  by_cases h : 1 ≤ j <;> simp [h, eq_comm]
/-- What a chain has of somebody honest. -/
theorem left {t b h T : Nat} {u : V} (hu : u ∈ live t) (hb : b ≤ hi t) (hx : (u, h, T) ∈ (record on).leaving b) : ∃ j, 3 * j + 3 ≤ b ∧ h = j + 1 ∧ T = 3 * j := by
  obtain ⟨y, h1, h2, h3⟩ := hx
  obtain ⟨j, h4, rfl⟩ := F.own t u hu b hb y h1
  exact ⟨j, h4, h2.symm, h3.symm⟩
theorem left_all {b h T : Nat} : (z, h, T) ∈ (record on).leaving b → ∃ j, 3 * j + 3 ≤ b ∧ h = j + 1 ∧ T = 3 * j :=
  left F (F.here (4 * b + 1)) (le_hi (by omega))
omit F [Finite V] in
theorem just {b : Nat} {p : Nat × Nat} : justified b = some p ↔ 3 ≤ b ∧ p = (b / 3, 3 * (b / 3) - 3) := by
  unfold justified; by_cases h : 3 ≤ b <;> simp [h, eq_comm]
omit F [Finite V] in
theorem final {b : Nat} {p : Nat × Nat} : (record on).final b = some p ↔ 6 ≤ b ∧ p = (b / 3 - 1, 3 * (b / 3) - 6) := by
  change (if 6 ≤ b then _ else _) = _ ↔ _; by_cases h : 6 ≤ b <;> simp [h, eq_comm]
omit F [Finite V] in
theorem enters {b T : Nat} : (record on).Enters b T ↔ T = 3 * (b / 3) := by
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

omit F in
theorem rules {enough} (E : Enough z on enough) : (record on).Rules enough where
  tree := ntree
  leave b h h1 h2 := by
    have h2 : h < b / 3 + 1 := h2
    have h3 := E.leave b (h - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at h3
    exact ⟨3 * (h - 1), by change 3 * (h - 1) ≤ b; omega, by change 3 * (h - 1) / 3 + 1 = h; omega, h3⟩
  finalize b h T hb := by
    obtain ⟨h1, h2⟩ := final.1 hb
    have h3 := E.leave b (b / 3 - 2) (by omega)
    have h4 := E.final b (b / 3 - 1) (by omega) (by omega)
    rw [show ((b / 3 - 2 + 1, 3 * (b / 3 - 2)) : Nat × Nat) = (b / 3 - 1, 3 * (b / 3) - 6) from Prod.ext (by dsimp only; omega) (by dsimp only; omega), ← h2] at h3
    rw [show ((b / 3 - 1, 3 * (b / 3 - 1) - 3) : Nat × Nat) = (b / 3 - 1, 3 * (b / 3) - 6) from Prod.ext rfl (by dsimp only; omega), ← h2] at h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨by omega, by change _ < b / 3 + 1; omega, by change 3 * (b / 3) - 6 ≤ b; omega, h3, h4⟩

/-- **What a chain decided**: the block with which it came to a height that it left. -/
theorem decided {enough} (E : Enough z on enough) {b : Nat} {p : Nat × Nat} (h : (record on).Decided justified enough b p) : ∃ j, 3 * j + 3 ≤ b ∧ p = (j + 1, 3 * j) := by
  obtain ⟨i, T⟩ := p
  obtain ⟨j, h1, rfl, rfl⟩ := left_all F (E.needs _ _ h.2.1)
  exact ⟨j, h1, rfl⟩

/-! ## Locks for finality -/

omit F in
theorem knows : Knows (run z live).has := ⟨fun _ t => Set.finite_Iic (hi t), fun _ _ _ hb _ ha => le_trans ha hb⟩

/-- **Who is honest holds a lock on `C`** from the count of slot `C + 1` on: a slow lock on two
results. -/
theorem holds {v : V} {C : Nat} (hv : v ∈ live (4 * (C + 1) + 6)) : ∃ X ∈ (P z live on).holds (run z live) v (C + 2), C ≤ X := by
  classical
  let Λ := (locks (B := Nat) count (com z) 2 2).within (Φ on)
  let D := (run z live).diary twoProposals v
  let L : Lock Nat := ⟨"slow", C, C + 3⟩
  have hw : L ∈ Λ.next v D (C + 1) (Λ.held v D (C + 1)) ∪ Λ.writes (C + 1) (fun i _ => D.notes i) (Λ.trims v (C + 1) '' Λ.next v D (C + 1) (Λ.held v D (C + 1))) :=
    Or.inr (Or.inl ⟨rfl, ⟨by omega, fun i _ h => ⟨i, result_at (z := z) (F.less _ _ (by omega) hv), show C ≤ i by omega⟩⟩, rfl⟩)
  have hr : root (4 * (C + 1) + 6) ≤ C := by unfold root hi; omega
  have hc : C ∈ (Φ on v (4 * (C + 1) + 6)).cross :=
    ⟨hr, C + 1, stop (le_hi (by omega)) (hr.trans (Nat.le_succ C)) (hi_le le_rfl), Nat.le_succ C⟩
  have hb : (Λ.trims v (C + 1) L).block = C := highestUpTo_eq (X := C) (Or.inl ⟨hc, le_rfl⟩)
  have hs : Λ.trims v (C + 1) L ∈ Λ.held v D (C + 2) := by
    refine ⟨?_, le_rfl⟩
    unfold Locks.stored
    split
    · next h =>
      have h : (if v ∈ live (4 * (C + 1) + 6) then some (C + 1) else none) = none := h
      rw [ite_eq_left hv] at h
      cases h
    · exact ⟨L, hw, rfl⟩
  exact ⟨_, ⟨_, hs, rfl⟩, hb.ge⟩
/-- So when it signs in height `j + 1`, it holds a lock on `3 j`. -/
theorem locked {v : V} {j : Nat} (hv : v ∈ live (12 * j + 10)) : (P z live on).locked (run z live) v (12 * j + 10) (3 * j) := by
  obtain ⟨X, h2, h3⟩ := holds F (v := v) (C := 3 * j) (by rwa [show 4 * (3 * j + 1) + 6 = 12 * j + 10 by omega])
  exact ⟨by omega, X, by rwa [show (12 * j + 10 - 2) / 4 = 3 * j + 2 by omega], h3⟩

/-! ## All conditions -/

theorem tied {enough} (E : Enough z on enough) {honest : Set V} (hon : ∀ t, honest ⊆ live t) : Tied (record on) justified K ((P z live on).locked (run z live)) (run z live) honest enough where
  grows a b h := by have h : a ≤ b := h; change a / 3 + 1 ≤ b / 3 + 1; omega
  justifies b h J hb := by
    obtain ⟨h1, h2⟩ := just.1 hb
    have h3 := E.leave b (b / 3 - 1) (by omega)
    rw [show ((b / 3 - 1 + 1, 3 * (b / 3 - 1)) : Nat × Nat) = (b / 3, 3 * (b / 3) - 3) from Prod.ext (by dsimp only; omega) (by dsimp only; omega), ← h2] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨by change 3 * (b / 3) - 3 ≤ b; omega, by change (3 * (b / 3) - 3) / 3 + 1 = _; omega, h3⟩
  same _ _ := rfl
  knows := knows
  genesis _ _ := Nat.zero_le _
  root v t := by
    by_cases h : 6 ≤ hi t
    · exact Or.inr ⟨hi t, le_refl (hi t), _, final.2 ⟨h, rfl⟩⟩
    · exact Or.inl (by change root t = 0; unfold root; omega)
  pair v t p h := ⟨hi t, le_refl (hi t), h⟩
  signed v t b hb h T u hu hx := by
    have hb : b ≤ hi t := hb
    obtain ⟨j, h1, rfl, rfl⟩ := left F (hon t hu) hb hx
    exact ⟨12 * j + 10, by unfold hi at hb; omega, u, Or.inl (locked F (hon _ hu))⟩

/-- **The run is one for a quorum rule** by which nothing is enough without `z`. -/
theorem backedRuns {enough} (E : Enough z on enough) : BackedRuns 2 2 (com z) id (run z live) (record on) justified K enough where
  ranks := fun _ _ h => h
  chain := follows F
  finality := rules E
  tied :=
    { tied F E (honest := ∅) (fun _ _ h => h.elim) with
      backed := fun v t b hb p hp => by
        have hb : b ≤ hi t := hb
        obtain ⟨j, h1, rfl⟩ := decided F E hp
        exact ⟨12 * j + 10, by unfold hi at hb; omega, z, Or.inl (locked F (F.here _))⟩ }

theorem moves {tested : Nat → Set V → Prop} (needs : ∀ a S, tested a S → z ∈ S) : Moves (record on) justified (e on) tested where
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
    obtain ⟨x, h1, h3, -⟩ := needs _ _ h
    obtain ⟨j, h4, rfl⟩ := F.own _ z (F.here (4 * (a + 1) + 1)) (a + 1) (le_hi (by omega)) x h1
    have h3 : j + 1 = a / 3 + 1 := h3
    change a / 3 + 1 < (a + 1) / 3 + 1; omega
  timesOut a b hab _ T hT h _ := by
    obtain rfl : a + 1 = b := Nat.covBy_iff_add_one_eq.1 hab
    obtain rfl := enters.1 hT
    have h : 3 * (a / 3) + 15 ≤ a + 1 := h
    omega

omit F [Finite V] in
theorem source {u : V} {t X} (h : (e on).source u t = some X) : t % 12 = 10 ∧ X = 3 * (t / 12) + 1 := by
  change (if t % 12 = 10 then _ else _) = _ at h
  split at h
  · next h1 => exact ⟨h1, (Option.some.inj h).symm⟩
  · cases h
omit F [Finite V] in
theorem source_eq (u : V) {t} (h : t % 12 = 10) : (e on).source u t = some (3 * (t / 12) + 1) := ite_eq_left h

variable (z live on) in
/-- The locks of this run, for signing. -/
noncomputable abbrev signs : SignerLocks V Nat := signerLocks 2 2 (com z) id (record on) K (run z live)

theorem signing (n) : Signing (com z) (signs z live on) (run z live) (record on) justified K live (e on) 0 n where
  awake _ _ _ _ _ := le_rfl
  knows u t := ⟨le_rfl, fun _ h => le_trans h (hi_mono (Nat.le_succ t)), le_rfl, by
    have := hi_mono (show t ≤ t + 1 by omega); change root t ≤ root (t + 1); unfold root; omega⟩
  below _ _ _ hb _ ha := le_trans ha hb
  pair _ t _ h := ⟨hi t, le_refl (hi t), h⟩
  turns t _ _ u _ := ⟨t + (21 - t % 12) % 12 + 1 - 12 * ((21 - t % 12) % 12 / 11), by
    change _ ∧ _ ≤ t + 11 ∧ _ % 12 = 10; omega⟩
  highest t _ _ u _ ht j h1 h2 C hw _ _ _ := by
    obtain ⟨L, hL, hC⟩ := hw
    have ht : t % 12 = 10 := ht
    refine ⟨_, source_eq u ht, le_trans hC ?_⟩
    obtain ⟨⟨R, hR, hLR⟩, -⟩ := hL.2.2.2.1.1
    have hLR : L.block ≤ R := hLR
    have := result_is (z := z) hR
    change L.block ≤ 3 * (t / 12) + 1; omega
  speaks t u _ X hX T hT := by
    obtain ⟨h1, rfl⟩ := source hX
    obtain rfl := enters.1 hT
    exact Or.inl ⟨t, le_rfl, _, ⟨h1, rfl⟩, by change t / 12 + 1 = (3 * (t / 12) + 1) / 3 + 1; omega, by change 3 * (t / 12) = _; omega⟩
  only t u hu x hx := by
    obtain ⟨h1, rfl⟩ := hx
    have e1 : 12 * (t / 12) + 10 = t := by omega
    have h2 := locked F (v := u) (j := t / 12) (by rwa [e1])
    rw [e1] at h2
    exact ⟨3 * (t / 12) + 1, le_hi (by omega), source_eq u h1, by change t / 12 + 1 = (3 * (t / 12) + 1) / 3 + 1; omega,
      enters.2 (by change 3 * (t / 12) = _; omega), Or.inl ⟨t, le_rfl, h2⟩⟩
  timeout t u _ x hx h := by
    obtain ⟨-, rfl⟩ := hx
    cases h
  finality t u _ X hX x hx h J hJ _ := by
    obtain ⟨h1, rfl⟩ := source hX
    obtain ⟨-, rfl⟩ := hx
    obtain ⟨h2, h3⟩ := just.1 hJ
    exact Or.inl (cast_final.2 ⟨by omega, h3.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega))⟩)
  pending t u _ x hx p hp := by
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨h2, rfl⟩ := cast_final.1 hp
    exact ⟨_, source_eq u h1, _, le_rfl, just.2 ⟨by omega, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩⟩
  signed _ t b hb u hu x hx := by
    have hb : b ≤ hi t := hb
    obtain ⟨j, h1, rfl⟩ := F.own t u hu b hb x hx
    unfold hi at hb
    exact ⟨12 * j + 10, by omega, by omega, congrArg cast (by omega)⟩
  carried s _ p Q hQ u hu t ht x hx h _ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    obtain ⟨h1, rfl⟩ := hx
    have h : t / 12 + 1 = s / 3 + 1 := h
    have ht : max t 0 + 1 ≤ 4 * (s + 1) := ht
    exact F.puts (s + 1) (t / 12) u hu (by omega)
  proposes s p Q hQ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    exact ⟨Order.covBy_add_one _, Nat.lt_succ_self _⟩

/-- **Finality grows in this run**, for a quorum rule by which those who are honest when a block is
proposed are enough for it. -/
theorem backedGrowing {enough tested : Nat → Set V → Prop} (E : Enough z on enough) (needs : ∀ a S, tested a S → z ∈ S) (ask : ∀ s S, live (4 * (s + 1)) ⊆ S → tested s S) (n) :
    BackedGrowing (com z) (signs z live on) (run z live) (record on) justified K live (e on) enough tested 0 n where
  members _ _ hx := hx.elim id fun h => h.elim
  half _ _ _ := by change ({z} : Set V).ncard < 2 * ({z} : Set V).ncard; rw [one]; omega
  counted _ _ _ := ⟨z, F.here _⟩
  binds b b' h T hb hh := by
    obtain ⟨h1, h2⟩ := final.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have hh : b / 3 - 1 < b' / 3 + 1 := hh
    exact ⟨by change 3 * (b / 3) - 6 ≤ b'; omega, by change (3 * (b / 3) - 6) / 3 + 1 = b / 3 - 1; omega⟩
  less := F.less
  first v t b hb p hp := by
    have hb : b ≤ hi t := hb
    obtain ⟨j, h1, rfl⟩ := decided F E hp
    unfold hi at hb
    exact ⟨12 * j + 10, by omega, z, F.here _, cast j, ⟨by omega, congrArg cast (by omega)⟩, rfl, rfl⟩
  most s _ p Q hQ S hS := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    exact ask s S hS
  slots s p Q hQ := by
    obtain ⟨-, hQ⟩ := hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    rfl
  moves := moves F needs
  signing := signing F n
  newest v t b hb p hp := by
    have hb : b ≤ hi t := hb
    obtain ⟨h1, rfl⟩ := final.1 hp
    change 3 * (b / 3) - 6 ≤ root t; unfold root; omega

theorem renewed : Renewed (record on) (P z live on) (run z live) 0 1 5 where
  good _ _ _ := good _
  stayed _ _ _ hv _ _ hi := .inl (F.less _ _ (by omega) hv)
  old _ b hb := by have hb : b ≤ 0 := hb; change b / 3 + 1 ≤ 1; omega
  raised := let ⟨X, h1, h2⟩ := holds F (C := 3) (F.here _); ⟨z, X, h1, by change 1 < X / 3 + 1; omega⟩

omit F in
theorem leads (s) : ((run z live).outcome (P z live on)).good s ∧ ∃ p Q, ((run z live).outcome (P z live on)).onlyLeader s p Q :=
  ⟨good s, z, makes z s, Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, fun _ _ _ h => h.2⟩
end Honest

/-! ## One validator -/

/-- The chains have all votes of the one validator. -/
@[expose] def alone (b : Nat) : Set (Unit × FinalityVote Nat) := {x | ∃ j, 3 * j + 3 ≤ b ∧ x.2 = cast j}

omit [Finite V] in
theorem alone_fine : Fine () (fun _ => Set.univ) alone where
  here _ := trivial
  less _ _ _ := le_rfl
  puts _ j _ _ h := ⟨j, h, rfl⟩
  own _ _ _ _ _ _ h := h

theorem two {T : Nat} {S : Set Unit} : twoThirds Unit Nat T S ↔ () ∈ S := by
  unfold twoThirds
  rw [show Nat.card Unit = 1 by simp]
  constructor
  · intro h
    by_contra h0
    rw [show S = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h0 h, Set.ncard_empty] at h
    omega
  · intro hu
    rw [show S = {()} from Set.ext fun _ => ⟨fun _ => rfl, fun _ => hu⟩, one]
    omega

theorem alone_enough : Enough () alone (twoThirds Unit Nat) where
  needs _ _ h := two.1 h
  leave _ j h := two.2 ⟨cast j, ⟨j, h, rfl⟩, rfl, rfl⟩
  final _ j h1 h := two.2 ⟨cast j, ⟨j, h, rfl⟩, cast_final.2 ⟨h1, rfl⟩⟩

theorem alone_growing (n) : Growing (com ()) (signs () (fun _ => Set.univ) alone) (run () fun _ => Set.univ) (record alone) justified K Set.univ (e alone) 0 n :=
  have G := backedGrowing alone_fine alone_enough (fun _ _ h => two.1 h) (fun _ _ h => two.2 (h trivial)) n
  { members := G.members, half := G.half, slots := G.slots, moves := G.moves, signing := G.signing, newest := G.newest
    most := by simp
    few := by
      have : {v | (record alone).Offends v} = ∅ := Set.eq_empty_of_forall_notMem fun v ⟨b, b', h, T, T', hne, ⟨y, ⟨j, _, h1⟩, h2⟩, h3⟩ => by
        obtain rfl : y = cast j := h1
        obtain ⟨-, h4⟩ := cast_final.1 h2
        obtain ⟨i, -, h5, h6⟩ := left_all alone_fine h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        exact hne (by omega)
      rw [this, Set.ncard_empty]; simp }
end
end Grows

theorem growthHappens : GrowthHappens :=
  ⟨Unit, Nat, inferInstance, inferInstance, inferInstance, 2, 2, Grows.com (), id, Grows.run () fun _ => Set.univ, Grows.record Grows.alone, Grows.justified, Grows.K, Set.univ, Grows.e Grows.alone, 0, 1, 5, 5,
    le_rfl, le_rfl, by omega, le_rfl, by decide, by decide, le_rfl, le_rfl,
    have R := Grows.backedRuns Grows.alone_fine Grows.alone_enough
    ⟨R.ranks, R.chain, R.finality, Grows.tied Grows.alone_fine Grows.alone_enough fun _ => le_rfl, by simp⟩,
    Grows.alone_growing, Grows.renewed Grows.alone_fine, fun s _ => Grows.leads s⟩

end Consensus.Layers.Today

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Today.growthHappens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Today.growthHappens
end
