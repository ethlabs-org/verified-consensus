module
public import ConsensusLeanLayers.Check.Walk
public import ConsensusLeanLayers.Combined.TodayEpbs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Card

public section

/-! # Places, the payload committee, and the walk of today's ePBS

Not part of the design and not measured. The walk passes each place that wins, as the walks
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

section
variable (hsub : S.resolved ⊆ S.all) (ht : Chain.Tree (Place onPayload)) (hs : StrictMono slot) (fits : ∀ x X, (x, X) ∈ S.resolved → X.Fits slot s)
include hsub ht hs fits

/-- A side that wins is one of an earlier block. -/
theorem side_before {D : Place onPayload} (hp : D.payload ≠ .open) (hm : Wins (fun _ A => A.ncard) s S D) : slot D.block < s := by
  obtain ⟨x, X, hX, hDX, -⟩ := hm.supporter (Paper.numbersCount V)
  have hf := fits x X hX
  rcases (block_le hDX).eq_or_lt with e | e
  · have := (same_block hDX e).resolve_left hp
    subst this
    exact lt_of_le_of_ne hf.1 fun h => hp (hf.2 h)
  · exact (hs e).trans_le hf.1

/-- **A side that wins is the one that the walk takes.** -/
theorem side_wins {D : Place onPayload} (hp : D.payload ≠ .open) (hm : Wins (fun _ A => A.ncard) s S D) :
    slot D.block < s ∧ (D.payload = .paid ↔ Settles slot rank came v s S D.block) := by
  have hlt := side_before hsub ht hs fits hp hm
  have hb : ∀ {p}, p ≠ .open → (⟨D.block, .open⟩ : Place onPayload) ⋖ ⟨D.block, p⟩ := open_cover
  refine ⟨hlt, fun h => ?_, fun h => ?_⟩
  · have e : D = ⟨D.block, .paid⟩ := Place.ext rfl h
    rw [e] at hm
    exact ⟨fun h => absurd h hlt.ne, fun _ => ⟨hm.enough (Paper.numbersCount V), (hm.most hsub (Paper.numbersCount V) ht (hb (by decide)) (hb (by decide)) (by simp)).le⟩⟩
  · by_contra h1
    have e : D = ⟨D.block, .missed⟩ := Place.ext rfl (by revert hp h1; cases D.payload <;> simp)
    rw [e] at hm
    exact absurd (h.2 hlt.ne).2 (hm.most hsub (Paper.numbersCount V) ht (hb (by decide)) (hb (by decide)) (by simp)).not_ge

/-- **A walk passes every place that wins**, if it may cross all places below it and takes each side that wins. It may enter others too. -/
theorem passes_more (c : Place onPayload → Prop) (hc' : ∀ D, (settling slot rank n T cross stop s S).counts D → c D) {X C H : Place onPayload} (hn : s ≤ n) (hT : ∀ D : Place onPayload, D.payload ≠ .open → Wins (fun _ A => A.ncard) s S D → (D.payload = .paid ↔ T D.block)) (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : Wins (fun _ A => A.ncard) s S C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w : Guide (Place onPayload) := { settling slot rank n T cross stop s S with counts := c }
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H := by
  intro w h he
  refine passes (fun Y hY hlt => ?_) h he hX
  obtain ⟨D, hcov, hDC⟩ := cover ((fin C (hk C (hY.trans_lt hlt) le_rfl)).subset fun D (h : Y < D ∧ D ≤ C) => h.2) hlt
  have hD := hk D (hY.trans_lt hcov.1) hDC
  have hm := hC.mono (Paper.numbersCount V) hDC
  refine ⟨D, hDC, ?_⟩
  by_cases hp : D.payload = .open
  · refine ⟨⟨hcov, hD, fun _ => hc' _ ((open_counts hp).2 (hm.enough (Paper.numbersCount V)))⟩, fun D' hD' hne => Or.inl ?_⟩
    · have hp' : D'.payload = .open := by
        by_contra h'
        exact (from_open' hcov (is_open (from_open hD'.1 h')).2 (fin D hD)).1 hp
      change (settling slot rank n T cross stop s S).score D' < (settling slot rank n T cross stop s S).score D
      rw [open_score hp, open_score hp']
      exact hm.most hsub (Paper.numbersCount V) ht hcov hD'.1 hne
  · have h1 := (side_before hsub ht hs fits hp hm).trans_le hn
    have h2 := hT D hp hm
    have hY := from_open hcov hp
    refine ⟨⟨hcov, hD, fun _ => hc' _ ((side_counts hp).2 h1)⟩, fun D' hD' hne => Or.inl ?_⟩
    obtain ⟨h3, h4⟩ := from_open' hD'.1 (is_open hY).2 (fin D' hD'.2.1)
    exact other_side (slot := slot) (n := n) hp h3 (h4.trans ((is_open hY).1)) hne h2

/-- **The walk passes every place that wins**, if it may cross all places below it. -/
theorem passes_all {X C H : Place onPayload} (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) (hX : X ≤ C)
    (hC : Wins (fun _ A => A.ncard) s S C) (hk : ∀ D, X < D → D ≤ C → D ∈ cross) :
    let w := guide slot rank came v cross stop s S
    ReflTransGen w.Step X H → w.children H = ∅ → ReflTransGen w.Step X C ∧ ReflTransGen w.Step C H :=
  passes_more hsub ht hs fits _ (fun _ h => h) (Nat.le_succ s) (fun _ hp hm => (side_wins hsub ht hs fits hp hm).2) fin hX hC hk
end

end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat} {came came' : V → (s time : Nat) → B → Prop} {v v' : V}
  {cross stop cross' stop' : Set (Place onPayload)} {s : Nat} {S S' : Look V (Place onPayload)}

/-- **A walk takes the steps of another** from `C` on, if votes count the same from there on, both may stop at the same places of the first walk, and the second settles each block of it as the first did. -/
theorem along {C H : Place onPayload} (fin : ∀ D ∈ cross, ({Y | Y ≤ D} : Set (Place onPayload)).Finite) :
    let w := guide slot rank came v cross stop s S
    let w' := guide slot rank came' v' cross' stop' s S'
    Alike {D | C ≤ D} S S' → (∀ D, C ≤ D → D ≤ H → (D ∈ stop ↔ D ∈ stop')) → (∀ D, C < D → D ∈ cross → D ≤ H → D ∈ cross') →
      (∀ Y D, C ≤ Y → Y ≤ H → Y ⋖ D → D ∈ cross' → (Y ∈ stop → w.counts D) → D ∈ cross) →
      (∀ Y D, C ≤ Y → Y ⋖ D → D ≤ H → D.payload ≠ .open → (D.payload = .paid ↔ Settles slot rank came v s S D.block) → (D.payload = .paid ↔ Settles slot rank came' v' s S' D.block)) →
        ReflTransGen w.Step C H → w.children H = ∅ → ReflTransGen w'.Step C H ∧ w'.children H = ∅ := by
  intro w w' al hs on off side h1 he
  have sc : ∀ {D}, C ≤ D → D.payload = .open → w.score D = w'.score D := fun hD hp => by
    rw [open_score hp, open_score hp]; change score (fun _ A => A.ncard) s S _ = score (fun _ A => A.ncard) s S' _; exact al.score fun _ h => hD.trans h
  have ct : ∀ {D}, C ≤ D → (w.counts D ↔ w'.counts D) := fun {D} hD => by
    by_cases hp : D.payload = .open
    · rw [open_counts hp, open_counts hp]
      change _ < 2 * score _ s S D ↔ _ < 2 * score _ s S' D
      rw [al.score fun _ h => hD.trans h, alike_all al]
    · rw [side_counts hp, side_counts hp]
  have sub : ∀ {Y}, C ≤ Y → Y ≤ H → w'.children Y ⊆ w.children Y := fun {Y} hCY hYH D ⟨a, b, c⟩ =>
    have hc := fun h => (ct (hCY.trans a.1.le)).2 (c ((hs _ hCY hYH).1 h))
    ⟨a, off Y D hCY hYH a b hc, hc⟩
  have key : ∀ {Y}, C ≤ Y → ReflTransGen w.Step Y H → ReflTransGen w'.Step Y H ∧ w'.children H = ∅ := by
    intro Y hCY h1
    induction h1 using ReflTransGen.head_induction_on with
    | refl => exact ⟨.refl, Set.subset_eq_empty (sub hCY le_rfl) he⟩
    | @head Y Z hs1 hr ih =>
      have lt : C < Z := hCY.trans_lt hs1.1.1.1
      have hZH := walk_le hr
      have hYH := hs1.1.1.1.le.trans hZH
      refine ⟨.head ⟨⟨hs1.1.1, on Z lt hs1.1.2.1 hZH, fun h => (ct lt.le).1 (hs1.1.2.2 ((hs Y hCY hYH).2 h))⟩, fun D hD hne => ?_⟩ (ih lt.le).1, (ih lt.le).2⟩
      have hD' := sub hCY hYH hD
      have h2 := hs1.2 D hD' hne
      by_cases hp : Z.payload = .open
      · have hpD : D.payload = .open := by
          by_contra h'
          exact (from_open' hs1.1.1 (is_open (from_open hD.1 h')).2 (fin Z hs1.1.2.1)).1 hp
        rwa [sc (hCY.trans hD.1.1.le) hpD, sc lt.le hp] at h2
      -- the first walk could take both sides, and took the one that is settled
      · obtain ⟨h3, h4⟩ := from_open' hD'.1 (is_open (from_open hs1.1.1 hp)).2 (fin D hD'.2.1)
        have hb : D.block = Z.block := h4.trans (is_open (from_open hs1.1.1 hp)).1
        refine Or.inl (other_side hp h3 hb hne (side Y Z hCY hs1.1.1 hZH hp ?_))
        by_contra hn
        have h5 : D.payload = .paid ↔ Settles slot rank came v s S D.block := by
          rw [hb]
          have : D.payload ≠ Z.payload := fun h => hne (Place.ext hb h)
          revert hp h3 this hn; cases D.payload <;> cases Z.payload <;> simp
        have h6 : w.score Z < w.score D := other_side h3 hp hb.symm hne.symm h5
        exact h2.elim (fun h => absurd h h6.asymm) fun h => absurd h.1 h6.ne'
  exact key le_rfl h1
end

end Consensus.Layers.TodayEpbs
end
