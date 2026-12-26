module
public import ConsensusLeanTest.Layers.Check.Walk
public import ConsensusLeanTest.Layers.Combined.TodayEpbs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Card

public section

/-! # Places, the payload committee, and the walk of today's ePBS

Not part of the design and not measured. The walk passes each place with a majority, as the walks
over blocks do. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Relation

/-! ## Places -/

section
variable {B : Type} [PartialOrder B] {onPayload : B → Prop} {X Y D H : Place onPayload} {b : B} {p : Payload}

theorem block_le (h : X ≤ Y) : X.block ≤ Y.block := h.elim (fun h => h.1.le) fun h => h.1.le
theorem is_open (h : X = ⟨b, .open⟩) : X.block = b ∧ X.payload = .open := by subst h; exact ⟨rfl, rfl⟩
theorem is_block (h : (⟨b, p⟩ : Place onPayload) = X) : b = X.block := by subst h; rfl
theorem same_block (h : X ≤ Y) (hb : X.block = Y.block) : X.payload = .open ∨ X = Y := by
  rcases h with ⟨-, h | h⟩ | h
  exacts [Or.inl h, Or.inr (Place.ext hb h), absurd hb h.1.ne]
theorem open_le : (⟨b, .open⟩ : Place onPayload) ≤ X ↔ b ≤ X.block :=
  ⟨block_le, fun h => h.eq_or_lt.imp (fun h => ⟨h, Or.inl rfl⟩) fun h => ⟨h, Or.inl rfl⟩⟩
theorem open_self : (⟨X.block, .open⟩ : Place onPayload) ≤ X := open_le.2 le_rfl
/-- What lies below a later block lies below it with its payload open. -/
theorem le_open (h : X ≤ Y) (hb : X.block < Y.block) : X ≤ ⟨Y.block, .open⟩ := h.elim (fun h => absurd h.1 hb.ne) fun h => Or.inr h

theorem tree (h : Chain.Tree B) : Chain.Tree (Place onPayload) := by
  have key : ∀ x y z : Place onPayload, x ≤ z → y ≤ z → x.block < y.block → x ≤ y := by
    rintro ⟨x, p⟩ ⟨y, q⟩ ⟨z, t⟩ h1 h2 hxy
    have hyz : y ≤ z := block_le h2
    refine Or.inr ⟨hxy, ?_⟩
    rcases h1 with ⟨h1, -⟩ | ⟨-, h1 | ⟨c, c1, c2, c3⟩⟩
    · simp only at h1; exact absurd (hxy.trans_le hyz) (by simp [h1])
    · exact Or.inl h1
    · refine Or.inr ⟨c, c1, ?_, c3⟩
      rcases h c y z c2 hyz with h4 | h4
      · exact h4
      · exact h4.lt_or_eq.elim (fun h5 => (c1.2 hxy h5).elim) fun h5 => h5.ge
  intro x y z h1 h2
  have same : x.block = y.block → OneChain x y := by
    intro h4
    obtain ⟨x, p⟩ := x; obtain ⟨y, q⟩ := y; obtain ⟨z, t⟩ := z
    simp only at h4; subst h4
    by_cases hp : p = .open
    · exact Or.inl (Or.inl ⟨rfl, Or.inl hp⟩)
    by_cases hq : q = .open
    · exact Or.inr (Or.inl ⟨rfl, Or.inl hq⟩)
    suffices p = q from Or.inl (this ▸ le_rfl)
    rcases h1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;> simp only at e1 e2 h1 h2
    · exact (h1.resolve_left hp).trans (h2.resolve_left hq).symm
    · exact absurd e1 e2.ne
    · exact absurd e2 e1.ne
    · obtain ⟨c, c1, c2, c3⟩ := h1.resolve_left hp
      obtain ⟨d, d1, d2, d3⟩ := h2.resolve_left hq
      have : c = d := by
        rcases h c d z c2 d2 with h5 | h5
        · exact h5.lt_or_eq.elim (fun h6 => (d1.2 c1.1 h6).elim) id
        · exact h5.lt_or_eq.elim (fun h6 => (c1.2 d1.1 h6).elim) Eq.symm
      subst this
      have := c3.symm.trans d3
      cases p <;> cases q <;> simp_all
  rcases h _ _ _ (block_le h1) (block_le h2) with h3 | h3 <;> rcases h3.lt_or_eq with h4 | h4
  exacts [Or.inl (key _ _ _ h1 h2 h4), same h4, Or.inr (key _ _ _ h2 h1 h4), same h4.symm]

/-- The two sides of a block conflict. -/
theorem sides (ht : Chain.Tree B) (h : (⟨b, .paid⟩ : Place onPayload) ≤ X) (h' : (⟨b, .missed⟩ : Place onPayload) ≤ X) : False := by
  have key : ∀ {p q : Payload}, p ≠ .open → p ≠ q → ¬ (⟨b, p⟩ : Place onPayload) ≤ ⟨b, q⟩ := fun hp hq h =>
    (same_block h rfl).elim hp fun e => hq (congrArg Place.payload e)
  exact (tree ht _ _ _ h h').elim (key (by decide) (by decide)) (key (by decide) (by decide))

theorem open_cover (hp : p ≠ .open) : (⟨b, .open⟩ : Place onPayload) ⋖ ⟨b, p⟩ := by
  refine ⟨lt_of_le_of_ne (open_le.2 le_rfl) fun h => hp (congrArg Place.payload h).symm, fun Z h1 h2 => ?_⟩
  have e : Z.block = b := le_antisymm (block_le h2.le) (block_le h1.le)
  rcases same_block h2.le e with h | h
  · exact h1.ne (Place.ext e.symm h.symm)
  · exact h2.ne h
/-- A step to a settled place comes from the block itself. -/
theorem from_open (h : H ⋖ D) (hp : D.payload ≠ .open) : H = ⟨D.block, .open⟩ := by
  rcases (block_le h.1.le).eq_or_lt with e | e
  · exact (same_block h.1.le e).elim (fun h1 => Place.ext e h1) fun h1 => absurd h1 h.1.ne
  · exact absurd (lt_of_le_of_ne open_self fun h1 => hp (congrArg Place.payload h1).symm) (h.2 (lt_of_le_of_ne (le_open h.1.le e) fun h1 => e.ne (is_open h1).1))
/-- A step from an open place settles the payload. -/
theorem from_open' (h : H ⋖ D) (hp : H.payload = .open) (fin : ({Y | Y ≤ D} : Set (Place onPayload)).Finite) : D.payload ≠ .open ∧ D.block = H.block := by
  classical
  rcases (block_le h.1.le).eq_or_lt with e | e
  · exact ⟨fun h1 => h.1.ne (Place.ext e (hp.trans h1.symm)), e.symm⟩
  · have fin' : {E | H.block < E ∧ E ≤ D.block}.Finite :=
      (fin.image Place.block).subset fun E hE => ⟨⟨E, .open⟩, open_le.2 hE.2, rfl⟩
    obtain ⟨c, h1, h2⟩ := cover fin' e
    let q : Payload := if onPayload c then .paid else .missed
    have hq : q ≠ .open := by unfold q; split <;> decide
    have hq' : onPayload c ↔ q = .paid := by unfold q; split <;> simp_all
    have lo : H < ⟨H.block, q⟩ := lt_of_eq_of_lt (Place.ext rfl hp : H = ⟨H.block, .open⟩) (show (⟨H.block, .open⟩ : Place onPayload) < ⟨H.block, q⟩ from (open_cover hq).1)
    have hi : (⟨H.block, q⟩ : Place onPayload) < D := lt_of_le_of_ne (Or.inr ⟨e, Or.inr ⟨c, h1, h2, hq'⟩⟩) fun h3 => e.ne (is_block h3)
    exact absurd hi (h.2 lo)
end

/-! ## The payload committee -/

section
variable {V B : Type}

theorem favoured_mono {S T : PayloadVotes V B} (h : Backed S T) {side : Set (B × Bool)} {x} (hx : x ∈ favoured S side) : x ∈ favoured T side := by
  rcases hx with ⟨y, hy, h1⟩ | h1
  · exact (h _ _ h1).imp (fun h => ⟨y, hy, h⟩) id
  · exact Or.inr (h.twice h1)

/-- **A voter decides as the proposer did**, if the proposal says what the proposer decided. The proposer had `C`. The voter had `A` before, and has `D` now. -/
theorem says_agree [Finite V] {A C D : PayloadVotes V B} (h1 : Backed A C) (h2 : Backed C D) (b : B) (β : Prop) (hβ : β ↔ Says False C C b) : Says β A D b ↔ β := by
  by_cases h : β
  · have h0 := (hβ.1 h).2 not_false
    simp only [Says, h, iff_true, not_true, true_implies, false_implies, and_true]
    refine lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) (h0.trans_le (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    · rintro x ⟨⟨y, hy⟩, h3⟩
      have hyy : y ≠ (b, true) := by
        rintro rfl
        exact h3 (favoured_mono h2 ((h1 _ _ hy).imp (fun h => ⟨_, rfl, h⟩) id))
      exact (h1 _ _ hy).imp (fun h4 => ⟨y, by simpa using hyy, h4⟩) id
    · rintro x ⟨⟨y, hy⟩, h3⟩
      have : y = (b, true) := by
        by_contra h5; exact h3 (Or.inl ⟨y, by simpa using h5, hy⟩)
      exact favoured_mono h2 (Or.inl ⟨y, by simpa using this, hy⟩)
  · have h0 : ¬ (_ < _) := fun h9 => h (hβ.2 ⟨fun h => h.elim, fun _ => h9⟩)
    simp only [Says, h, iff_false, not_false_iff, true_implies, false_implies, true_and] at h0 ⊢
    refine fun h9 => h0 (lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) (h9.trans_le (Set.ncard_le_ncard ?_ (Set.toFinite _))))
    · exact fun x hx => favoured_mono h2 hx
    · rintro x ⟨⟨y, hy⟩, h3⟩
      have h4 : x ∉ favoured C {y | ¬ y = (b, true)} := fun h => h3 (favoured_mono h2 h)
      exact ⟨(h1 _ _ hy).elim (fun h5 => ⟨y, h5⟩) fun h5 => (h4 (Or.inr h5)).elim, h4⟩
end

/-! ## The walk -/

theorem enough_of {V B : Type} [PartialOrder B] {size : Nat → Set V → Nat} (hc : Counts size) {s : Nat} {S : Look V B} {C : B} (h : Majority size s S.resolved S.all C) :
    size s (heard S.all) < 2 * score size s S C := by
  have := score_eq (s := s) (S := S) hc C
  unfold Majority at h; omega

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat} {came came' : V → (s time : Nat) → B → Prop} {v v' : V}
  {n : Nat} {T : B → Prop} {cross stop cross' stop' : Set (Place onPayload)} {s : Nat} {S S' : Look V (Place onPayload)}

theorem open_counts {D : Place onPayload} (h : D.payload = .open) : (settling slot rank n T cross stop s S).counts D ↔ (plain rank cross stop s S).counts D := by
  unfold settling; simp only [h, ite_true]
theorem open_score {D : Place onPayload} (h : D.payload = .open) : (settling slot rank n T cross stop s S).score D = (plain rank cross stop s S).score D := by
  unfold settling; simp only [h, ite_true]
theorem side_counts {D : Place onPayload} (h : D.payload ≠ .open) : (settling slot rank n T cross stop s S).counts D ↔ slot D.block < n := by
  unfold settling; simp only [h, ite_false]
open Classical in
theorem side_score {D : Place onPayload} (h : D.payload ≠ .open) : (settling slot rank n T cross stop s S).score D = if D.payload = .paid ↔ T D.block then 1 else 0 := by
  unfold settling; simp only [h, ite_false]

/-- Of the two sides one has score 1, and the other 0. -/
theorem other_side {D D' : Place onPayload} (h : D.payload ≠ .open) (h' : D'.payload ≠ .open) (hb : D'.block = D.block) (hne : D' ≠ D) (hD : D.payload = .paid ↔ T D.block) :
    (settling slot rank n T cross stop s S).score D' < (settling slot rank n T cross stop s S).score D := by
  classical
  have : D'.payload ≠ D.payload := fun h => hne (Place.ext hb h)
  rw [side_score h, side_score h', hb, ite_eq_left hD, ite_eq_right]
  · exact Nat.one_pos
  · rw [← hD]; revert h h' this; cases D.payload <;> cases D'.payload <;> decide

theorem tells_more (hr : rank.Injective) (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (c : Place onPayload → Prop) : ({ settling slot rank n T cross stop s S with counts := c } : Guide _).Tells := by
  intro H D hD D' hD' hs hk
  change (settling slot rank n T cross stop s S).score D = (settling slot rank n T cross stop s S).score D' at hs
  by_contra hne
  by_cases h : D.payload = .open <;> by_cases h' : D'.payload = .open
  · exact hne (Place.ext (hr hk) (h.trans h'.symm))
  · exact (from_open' hD.1 (is_open (from_open hD'.1 h')).2 (fin D hD.2.1)).1 h
  · exact (from_open' hD'.1 (is_open (from_open hD.1 h)).2 (fin D' hD'.2.1)).1 h'
  · have e : D'.block = D.block := ((is_open (from_open hD'.1 h')).1.symm.trans (is_open (from_open hD.1 h)).1)
    by_cases hS : D.payload = .paid ↔ T D.block
    · exact absurd hs (other_side h h' e (Ne.symm hne) hS).ne'
    · refine absurd hs (other_side h' h e.symm hne ?_).ne
      rw [e]
      have : D'.payload ≠ D.payload := fun h => hne (Place.ext e h).symm
      revert h h' this hS; cases D.payload <;> cases D'.payload <;> simp

theorem tells (hr : rank.Injective) (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) : (settling slot rank n T cross stop s S).Tells := tells_more (slot := slot) (n := n) hr fin _

/-- **Enough votes** `M` for a block, so that a walk has to pass it: more than half by the count of the walk, and more than for any other child of the block before it. -/
structure Strong {B : Type} [PartialOrder B] (s : Nat) (S : Look V B) (M : B → Prop) : Prop where
  mono : ∀ {C D}, C ≤ D → M D → M C
  voter : ∀ {C}, M C → ∃ x X, (x, X) ∈ S.resolved ∧ C ≤ X
  enough : ∀ {C}, M C → (heard S.all).ncard < 2 * score (fun _ A => A.ncard) s S C
  most : ∀ {H D D'}, H ⋖ D → H ⋖ D' → D' ≠ D → M D → score (fun _ A => A.ncard) s S D' < score (fun _ A => A.ncard) s S D

omit [PartialOrder B] [OrderBot B] in
/-- A majority is enough. -/
theorem Strong.majority {B : Type} [PartialOrder B] {S : Look V B} (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree B) : Strong s S (Majority (fun _ A => A.ncard) s S.resolved S.all) where
  mono := majority_mono (Paper.numbersCount V)
  voter := Chain.voter (Paper.numbersCount V)
  enough := enough_of (Paper.numbersCount V)
  most h h' hne hm := Chain.most hsub (Paper.numbersCount V) ht h h' hne hm

section
variable {M : Place onPayload → Prop} (hM : Strong s S M) (hsub : S.resolved ⊆ S.all) (hs : StrictMono slot) (fits : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s)
include hM hsub hs fits

/-- A side with enough votes is one of an earlier block. -/
theorem strong_before {D : Place onPayload} (hp : D.payload ≠ .open) (hm : M D) : slot D.block < s := by
  obtain ⟨x, X, hX, hDX⟩ := hM.voter hm
  have hf := fits x X hX
  rcases (block_le hDX).eq_or_lt with e | e
  · have := (same_block hDX e).resolve_left hp
    subst this
    exact lt_of_le_of_ne hf.1 fun h => hp (hf.2 h)
  · exact (hs e).trans_le hf.1

/-- **A side with enough votes is the one that the walk takes.** -/
theorem strong_side {D : Place onPayload} (hp : D.payload ≠ .open) (hm : M D) :
    slot D.block < s ∧ (D.payload = .paid ↔ Settles slot rank came v s S D.block) := by
  have hlt := strong_before hM hsub hs fits hp hm
  have hb : ∀ {p}, p ≠ .open → (⟨D.block, .open⟩ : Place onPayload) ⋖ ⟨D.block, p⟩ := open_cover
  refine ⟨hlt, fun h => ?_, fun h => ?_⟩
  · have e : D = ⟨D.block, .paid⟩ := Place.ext rfl h
    rw [e] at hm
    exact ⟨fun h => absurd h hlt.ne, fun _ => ⟨hM.enough hm, (hM.most (hb (by decide)) (hb (by decide)) (by simp) hm).le⟩⟩
  · by_contra h1
    have e : D = ⟨D.block, .missed⟩ := Place.ext rfl (by revert hp h1; cases D.payload <;> simp)
    rw [e] at hm
    exact absurd (h.2 hlt.ne).2 (hM.most (hb (by decide)) (hb (by decide)) (by simp) hm).not_ge

/-- **A walk passes every place with enough votes**, if it may cross all places below it and takes each side that has them. It may enter others too. -/
theorem strong_more (c : Place onPayload → Prop) (hc' : ∀ D, (settling slot rank n T cross stop s S).counts D → c D) {X C H : Place onPayload} (hn : s ≤ n) (hT : ∀ D : Place onPayload, D.payload ≠ .open → M D → (D.payload = .paid ↔ T D.block)) (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : M C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w : Guide (Place onPayload) := { settling slot rank n T cross stop s S with counts := c }
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H := by
  intro w h he
  refine passes (fun Y hY hlt => ?_) h he hX
  obtain ⟨D, hcov, hDC⟩ := cover ((fin C (hk C (hY.trans_lt hlt) le_rfl)).subset fun D (h : Y < D ∧ D ≤ C) => h.2) hlt
  have hD := hk D (hY.trans_lt hcov.1) hDC
  have hm := hM.mono hDC hC
  refine ⟨D, hDC, ?_⟩
  by_cases hp : D.payload = .open
  · refine ⟨⟨hcov, hD, fun _ => hc' _ ((open_counts hp).2 (hM.enough hm))⟩, fun D' hD' hne => Or.inl ?_⟩
    · have hp' : D'.payload = .open := by
        by_contra h'
        exact (from_open' hcov (is_open (from_open hD'.1 h')).2 (fin D hD)).1 hp
      change (settling slot rank n T cross stop s S).score D' < (settling slot rank n T cross stop s S).score D
      rw [open_score hp, open_score hp']
      exact hM.most hcov hD'.1 hne hm
  · have h1 := (strong_before hM hsub hs fits hp hm).trans_le hn
    have h2 := hT D hp hm
    have hY := from_open hcov hp
    refine ⟨⟨hcov, hD, fun _ => hc' _ ((side_counts hp).2 h1)⟩, fun D' hD' hne => Or.inl ?_⟩
    obtain ⟨h3, h4⟩ := from_open' hD'.1 (is_open hY).2 (fin D' hD'.2.1)
    exact other_side (slot := slot) (n := n) hp h3 (h4.trans ((is_open hY).1)) hne h2

/-- **The walk passes every place with enough votes**, if it may cross all places below it. -/
theorem strong_all {X C H : Place onPayload} (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : M C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w := guide slot rank came v cross stop s S
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H :=
  strong_more hM hsub hs fits _ (fun _ h => h) (Nat.le_succ s) (fun _ hp hm => (strong_side hM hsub hs fits hp hm).2) fin hX hC hk
end

/-! What this says of a majority. -/

variable (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree B) (hs : StrictMono slot) (fits : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s)
include hsub ht hs fits

/-- Of two sides one of which has a majority, this one has the higher score. -/
theorem side_most {b : B} {q q' : Payload} (hq : q ≠ .open) (hq' : q' ≠ .open) (hne : q' ≠ q) (hm : Majority (fun _ A => A.ncard) s S.resolved S.all (⟨b, q⟩ : Place onPayload)) :
    score (fun _ A => A.ncard) s S (⟨b, q'⟩ : Place onPayload) < score (fun _ A => A.ncard) s S (⟨b, q⟩ : Place onPayload) :=
  (Strong.majority hsub (tree ht)).most (open_cover hq) (open_cover hq') (fun h => hne (congrArg Place.payload h)) hm
theorem passes_more (c : Place onPayload → Prop) (hc' : ∀ D, (settling slot rank n T cross stop s S).counts D → c D) {X C H : Place onPayload} (hn : s ≤ n) (hT : ∀ D : Place onPayload, D.payload ≠ .open → Majority (fun _ A => A.ncard) s S.resolved S.all D → (D.payload = .paid ↔ T D.block)) (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : Majority (fun _ A => A.ncard) s S.resolved S.all C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w : Guide (Place onPayload) := { settling slot rank n T cross stop s S with counts := c }
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H :=
  strong_more (Strong.majority hsub (tree ht)) hsub hs fits c hc' hn hT fin hX hC hk
/-- **The walk passes every place with a majority**, if it may cross all places below it. -/
theorem passes_all {X C H : Place onPayload} (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : Majority (fun _ A => A.ncard) s S.resolved S.all C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w := guide slot rank came v cross stop s S
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H :=
  strong_all (Strong.majority hsub (tree ht)) hsub hs fits fin hX hC hk
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat} {came came' : V → (s time : Nat) → B → Prop} {v v' : V}
  {cross stop cross' stop' : Set (Place onPayload)} {s : Nat} {S S' : Look V (Place onPayload)}

/-- **A walk takes the steps of another** from `C` on, if votes count the same from there on, and the second walk settles each block as the first one did. -/
theorem along {C H : Place onPayload} (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) :
    let w := guide slot rank came v cross stop s S
    let w' := guide slot rank came' v' cross' stop' s S'
    Alike {D | C ≤ D} S S' → C ∈ stop → C ∈ stop' →
      (∀ D, C < D → D.payload = .open → w.counts D → (D ∈ cross' → D ∈ cross) ∧ (D ∈ cross → D ≤ H → D ∈ cross') ∧ (D ∈ cross → D ∈ stop) ∧ (D ∈ cross' → D ∈ stop')) →
      (∀ Y D, C ≤ Y → Y ∈ stop → Y ∈ stop' → D.payload ≠ .open → w.Step Y D → D ≤ H → w'.Step Y D ∧ D ∈ stop ∧ D ∈ stop') →
      (∀ Y, C ≤ Y → Y ∈ stop → Y.payload = .open → slot Y.block ≤ s → (w.children Y).Nonempty) →
        ReflTransGen w.Step C H → w.children H = ∅ → ReflTransGen w'.Step C H ∧ w'.children H = ∅ := by
  intro w w' al hs hs' same side on h1 he
  have sc : ∀ {D}, C ≤ D → D.payload = .open → w.score D = w'.score D := fun hD hp => by
    rw [open_score hp, open_score hp]; change score (fun _ A => A.ncard) s S _ = score (fun _ A => A.ncard) s S' _; exact al.score fun _ h => hD.trans h
  have ct : ∀ {D}, C ≤ D → D.payload = .open → (w.counts D ↔ w'.counts D) := fun {D} hD hp => by
    rw [open_counts hp, open_counts hp]
    change _ < 2 * score _ s S D ↔ _ < 2 * score _ s S' D
    rw [al.score fun _ h => hD.trans h, alike_all al]
  have sub : ∀ {Y}, C ≤ Y → Y ∈ stop' → ∀ D ∈ w'.children Y, D.payload = .open → D ∈ w.children Y := by
    intro Y hCY hs' D ⟨a, b, c⟩ hp
    have hc := (ct (hCY.trans a.1.le) hp).2 (c hs')
    exact ⟨a, (same D (hCY.trans_lt a.1) hp hc).1 b, fun _ => hc⟩
  have key : ∀ {Y}, C ≤ Y → Y ∈ stop → Y ∈ stop' → ReflTransGen w.Step Y H → ReflTransGen w'.Step Y H ∧ w'.children H = ∅ := by
    intro Y hCY hs hs' h1
    induction h1 using ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨.refl, Set.eq_empty_iff_forall_notMem.2 fun D hD => ?_⟩
      by_cases hp : D.payload = .open
      · exact (he ▸ sub hCY hs' D hD hp : D ∈ (∅ : Set _))
      · have e := from_open hD.1 hp
        have h2 : (w.children H).Nonempty := on H hCY hs (is_open e).2 (by rw [e]; exact Nat.le_of_lt_succ ((side_counts hp).1 (hD.2.2 hs')))
        rw [he] at h2; exact Set.not_nonempty_empty h2
    | @head Y Z hs1 hr ih =>
      have lt : C < Z := hCY.trans_lt hs1.1.1.1
      by_cases hp : Z.payload = .open
      · have hc := hs1.1.2.2 hs
        obtain ⟨a, b, c, d⟩ := same Z lt hp hc
        have hZ := b hs1.1.2.1 (walk_le hr)
        have hs2 : w'.Step Y Z := by
          refine ⟨⟨hs1.1.1, hZ, fun _ => (ct lt.le hp).1 hc⟩, fun D hD hne => ?_⟩
          have hpD : D.payload = .open := by
            by_contra h'
            exact (from_open' hs1.1.1 (is_open (from_open hD.1 h')).2 (fin Z hs1.1.2.1)).1 hp
          have := hs1.2 D (sub hCY hs' D hD hpD) hne
          rwa [sc (hCY.trans hD.1.1.le) hpD, sc lt.le hp] at this
        obtain ⟨h2, h3⟩ := ih lt.le (c hs1.1.2.1) (d hZ)
        exact ⟨.head hs2 h2, h3⟩
      · obtain ⟨h4, h5, h6⟩ := side Y Z hCY hs hs' hp hs1 (walk_le hr)
        obtain ⟨h2, h3⟩ := ih lt.le h5 h6
        exact ⟨.head h4 h2, h3⟩
  exact key le_rfl hs hs' h1
end

end Consensus.Layers.TodayEpbs
end
