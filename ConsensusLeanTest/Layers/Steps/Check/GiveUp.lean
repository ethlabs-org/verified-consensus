module
public import ConsensusLeanTest.Layers.Steps.Check.Rest
public import ConsensusLeanTest.Layers.Steps.GiveUp.Glue
import Mathlib.Data.Set.Card.Arithmetic

public section

/-! # A check of the obligations of locks that can be given up

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Steps.GiveUp

open Chain

variable {V B : Type} [PartialOrder B]

theorem chain_down (ht : Tree B) {X X' Y Y' : B} (h : OneChain X X') (h1 : Y ≤ X) (h2 : Y' ≤ X') : OneChain Y Y' :=
  h.elim (fun h => ht _ _ X' (h1.trans h) h2) fun h => ht _ _ X h1 (h2.trans h)

variable [OrderBot B] {size : Nat → Set V → Nat} {K : Nat → Set V} {n : Nat → Note V B}

theorem moveBack_le (s : Nat) (S : Votes V B) (X : B) : moveBack size K s S X ≤ X := by
  unfold moveBack
  split
  · rename_i h; exact h.choose_spec.1.1
  · exact bot_le

theorem moveBack_eq {s : Nat} {S : Votes V B} {X : B} (h : Tolerated size K s S X) : moveBack size K s S X = X := by
  have hX : IsGreatest {C | C ≤ X ∧ Tolerated size K s S C} X := ⟨⟨le_rfl, h⟩, fun C hC => hC.1⟩
  have hex : ∃ C, IsGreatest {C | C ≤ X ∧ Tolerated size K s S C} C := ⟨X, hX⟩
  unfold moveBack
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique hX

theorem movedTo_anti (j : Nat) (X : B) {a b : Nat} (h : a ≤ b) : movedTo size K n j X b ≤ movedTo size K n j X a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (moveBack_le _ _ _).trans ih

theorem movedTo_eq {j : Nat} {X : B} : ∀ {i}, (∀ i' < i, Tolerated size K (j + 1 + i') (n (j + 1 + i')).used X) →
    movedTo size K n j X i = X
  | 0, _ => rfl
  | i + 1, h => by
    rw [movedTo, movedTo_eq fun i' hi => h i' (by omega)]
    exact moveBack_eq (h i (by omega))

/-- How a lock was written. -/
def Written (size : Nat → Set V → Nat) (K : Nat → Set V) (k c : Nat) (n : Nat → Note V B) (s j : Nat) (X : B) : Prop :=
  (s ≤ j + k ∧ k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R) ∨
    (s ≤ j + c ∧ IsGreatest (HalfSupport size K n j) X ∧ ∀ L' ∈ held size K k c n (j + 1), OneChain X L'.2)

theorem mem_held {k c s j : Nat} {Y : B} : (j, Y) ∈ held size K k c n s ↔
    ∃ X, j + 2 ≤ s ∧ Y = movedTo size K n j X (s - (j + 1)) ∧ Written size K k c n s j X := by
  rw [held]
  exact ⟨fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3⟩, fun ⟨X, h1, h2, h3⟩ => ⟨X, h1, h2, h3⟩⟩

theorem Written.result {k c s j : Nat} {X : B} (h : Written size K k c n s j X) (hs : j + 2 ≤ s) :
    ∃ R, (n j).result = some R ∧ X ≤ R :=
  h.elim (fun ⟨h1, _, h⟩ => h j (by omega) le_rfl) fun ⟨_, h, _⟩ => h.1.1

theorem Written.until {k c s s' j : Nat} {X : B} (h : Written size K k c n s j X) (hs : s' ≤ s) : Written size K k c n s' j X :=
  h.imp (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) fun ⟨h1, h2⟩ => ⟨by omega, h2⟩

theorem heldLocking : HeldLocking := by
  intro V B _ _ size K k c ht hc
  refine ⟨fun n s Y hY Y' hY' => ?_, fun n s Y ⟨j, hY⟩ => ?_⟩
  · obtain ⟨j, hY⟩ := hY
    obtain ⟨j', hY'⟩ := hY'
    wlog hle : j ≤ j' generalizing j j' Y Y'
    · exact (this Y' Y j' hY' j hY (by omega)).symm
    obtain ⟨X, h1, rfl, hw⟩ := mem_held.1 hY
    obtain ⟨X', h1', rfl, hw'⟩ := mem_held.1 hY'
    have hsk : s ≤ j + k := hw.elim (·.1) fun h => by have := h.1; omega
    have same : (∃ R, (n j).result = some R ∧ X' ≤ R) → OneChain (movedTo size K n j X (s - (j + 1))) (movedTo size K n j' X' (s - (j' + 1))) := by
      rintro ⟨R', hR', hX'⟩
      obtain ⟨R, hR, hX⟩ := hw.result h1
      obtain rfl := Option.some.inj (hR.symm.trans hR')
      exact chain_down ht (ht _ _ _ hX hX') (movedTo_anti j X (Nat.zero_le _)) (movedTo_anti j' X' (Nat.zero_le _))
    rcases hle.lt_or_eq with hlt | rfl
    · rcases hw' with ⟨_, _, hs⟩ | ⟨_, _, hg⟩
      · exact same (hs j (by omega) hle)
      · have := hg (j, movedTo size K n j X (j' + 1 - (j + 1))) (mem_held.2 ⟨X, by omega, rfl, hw.until (by omega)⟩)
        exact (chain_down ht this (movedTo_anti j' X' (Nat.zero_le _)) (movedTo_anti j X (by omega))).symm
    · exact same (hw'.result h1')
  · obtain ⟨X, h1, rfl, hw⟩ := mem_held.1 hY
    obtain ⟨R, hR, hX⟩ := hw.result h1
    exact ⟨j, h1, hw.elim (·.1) (fun h => by have := h.1; omega), R, hR, (movedTo_anti j X (Nat.zero_le _)).trans hX⟩

theorem heldBacked : HeldBacked := by
  intro V B _ _ _ P r K k c hc h hcd hu ho m e O v s Y ⟨j, hY⟩
  obtain ⟨X, h1, rfl, hw⟩ := mem_held.1 hY
  have hle := movedTo_anti (size := P.size) (K := K) (n := r.notes P.ballot v) j X (Nat.zero_le (s - (j + 1)))
  have base : ∃ j', j' = j ∧ j' + 2 ≤ s ∧ (∃ R, r.result v j' = some R ∧ X ≤ R) ∧
      (m < j' → ∃ i, m ≤ i ∧ i ≤ j' ∧ ∀ C, (r.outcome P).AllVoteFor i C → (∀ w, ∀ Y ∈ r.locks P w (i + 1), OneChain C Y) → OneChain C X) := by
    have h0 := O.short
    refine ⟨j, rfl, h1, hw.result h1, fun hmj => ?_⟩
    rcases hw with ⟨h2, h3, hX⟩ | ⟨h2, hg, -⟩
    · rcases Nat.lt_or_ge j e with hje | hej
      · obtain ⟨R, hR, hXR⟩ := hX m (by omega) hmj.le
        exact ⟨m, le_rfl, hmj.le, fun C hC hL => all_result h hcd hu (O.before m le_rfl) hC hR hXR (hL v)⟩
      · obtain ⟨R, hR, hXR⟩ := hX j (by omega) le_rfl
        exact ⟨j, hmj.le, le_rfl, fun C hC hL => all_result h hcd hu (O.after j hej) hC hR hXR (hL v)⟩
    · refine ⟨j, hmj.le, le_rfl, fun C hC _ => ?_⟩
      by_contra hn
      have hsub : support (r.seen v j 2) (r.seen v j 6) X ⊆ r.others j := by
        rintro x ⟨⟨Y, hY, hXY⟩, -⟩
        obtain ⟨h3, h4⟩ := h.genuine v j 2 x Y hY
        exact h3.resolve_left fun hv => hn (h.tree _ _ _ (hC x hv) (hXY.trans (h4 hv).le))
      have h5 := hc.mono j _ _ hsub
      have h6 : P.size j (K j) ≤ 2 * P.size j (support (r.seen v j 2) (r.seen v j 6) X) := hg.1.2
      have := ho j
      omega
  obtain ⟨j', rfl, a, ⟨R, hR, hXR⟩, d⟩ := base
  exact Or.inr ⟨v, j', a, ⟨R, hR, hle.trans hXR⟩, fun hm => let ⟨i, p, q, t⟩ := d hm
    ⟨i, p, q, fun C hC hL => chain_down h.tree (t C hC hL) le_rfl hle⟩⟩

theorem heldArmed : HeldArmed := by
  intro V B _ _ _ P r K k c hP hc h ho v m C _ hk hR s h1 h2 _ hall _
  rw [Run.locks, hP]
  refine ⟨m, mem_held.2 ⟨C, h1, (movedTo_eq fun i hi => ?_).symm, Or.inl ⟨h2, hk, hR⟩⟩⟩
  have hsub : opponents (r.notes P.ballot v (m + 1 + i)).used C ∩ K (m + 1 + i) ⊆ r.others (m + 1 + i) := by
    rintro x ⟨hx, -⟩
    have gen : ∀ X, (x, X) ∈ (r.notes P.ballot v (m + 1 + i)).used → (x ∈ r.voters (m + 1 + i) ∨ x ∈ r.others (m + 1 + i)) ∧
        (x ∈ r.voters (m + 1 + i) → X = r.vote (m + 1 + i) x) := fun X hX => h.genuine v _ 5 x X (view_le h hX.1 hX.2)
    rcases hx with ⟨X, hX, hn⟩ | ⟨X, Y, hX, hY, hn⟩
    · exact (gen X hX).1.resolve_left fun hv => hn (Or.inr (((gen X hX).2 hv).symm ▸ hall _ (by omega) (by omega) x hv))
    · exact (gen X hX).1.resolve_left fun hv => hn (((gen X hX).2 hv).trans ((gen Y hY).2 hv).symm)
  have h3 := hc.mono (m + 1 + i) _ _ hsub
  have h4 := ho (m + 1 + i)
  unfold Tolerated
  omega

theorem fasterIfAllTakeSides : FasterIfAllTakeSides := by
  intro V B _ _ K S C D ht hK hside hC hD
  by_contra hn
  have hsub : K ⊆ (opponents S C ∩ K) ∪ (opponents S D ∩ K) := by
    intro v hv
    obtain ⟨X, hX⟩ := hK hv
    by_cases h1 : OneChain X C
    · by_cases h2 : OneChain X D
      · refine absurd ?_ (hside v X hX)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact ⟨h1, h2⟩
        · exact absurd (Or.inr (h2.trans h1)) hn
        · exact absurd (Or.inl (h1.trans h2)) hn
        · exact absurd (ht _ _ _ h1 h2) hn
      · exact Or.inr ⟨Or.inl ⟨X, hX, h2⟩, hv⟩
    · exact Or.inl ⟨Or.inl ⟨X, hX, h1⟩, hv⟩
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hC : 2 * (opponents S C ∩ K).ncard < K.ncard := hC
  have hD : 2 * (opponents S D ∩ K).ncard < K.ncard := hD
  omega

/-! ## Two camps that keep their locks -/

namespace Camps

/-- Genesis and two conflicting blocks on it. -/
inductive Blk | g | a | b
  deriving DecidableEq

instance : Fintype Blk := ⟨{.g, .a, .b}, fun x => by cases x <;> decide⟩

instance : PartialOrder Blk where
  le x y := x = .g ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z h h' := by rcases h with h | rfl <;> [exact Or.inl h; exact h']
  le_antisymm x y h h' := by
    rcases h with rfl | h <;> [skip; exact h]
    rcases h' with h | h <;> exact h.symm

instance : OrderBot Blk where
  bot := .g
  bot_le _ := Or.inl rfl

instance (x y : Blk) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x = .g ∨ x = y))

/-- Validators 0 and 1 are in camp `a`, 2 and 3 in camp `b`. Validator 4 is silent. -/
def camp (v : Fin 5) : Blk := if v < 2 then .a else .b

/-- The camps vote for their blocks in the slots 1 to `2 * k`. -/
def on (k s : Nat) : Prop := 1 ≤ s ∧ s ≤ 2 * k

/-- In the slots 1 to `k` no vote reaches the other camp. -/
def apart (k s : Nat) : Prop := 1 ≤ s ∧ s ≤ k

instance (k s : Nat) : Decidable (on k s) := inferInstanceAs (Decidable (1 ≤ s ∧ s ≤ 2 * k))
instance (k s : Nat) : Decidable (apart k s) := inferInstanceAs (Decidable (1 ≤ s ∧ s ≤ k))

def vote (k s : Nat) (v : Fin 5) : Blk := if on k s then camp v else .g

/-- The votes of slot `s` that node `v` ever sees, one for each validator or none. -/
def ballot (k s : Nat) (v x : Fin 5) : Option Blk :=
  if x < 4 ∧ (apart k s → camp x = camp v) then some (vote k s x) else none

def votes (k s : Nat) (v : Fin 5) : Votes (Fin 5) Blk := {x | ballot k s v x.1 = some x.2}

def run (k : Nat) : Run (Fin 5) Blk where
  voters _ := {v | v < 4}
  others _ := {4}
  awake _ := {v | v < 4}
  vote := vote k
  seen v s _ := votes k s v
  result v s := if v < 4 then some (if apart k s then camp v else .g) else none
  received s v := if s = 1 then {⟨camp v, .g, ∅⟩} else ∅
  leaders _ := ∅

/-! ### Counting -/

/-- The votes of a slot are one of three sets. -/
theorem kinds (k s : Nat) (v : Fin 5) :
    (apart k s ∧ ballot k s v = fun x => if x < 4 ∧ camp x = camp v then some (camp x) else none) ∨
    (¬ apart k s ∧ on k s ∧ ballot k s v = fun x => if x < 4 then some (camp x) else none) ∨
    (¬ apart k s ∧ ¬ on k s ∧ ballot k s v = fun x => if x < 4 then some .g else none) := by
  by_cases h : apart k s
  · have ho : on k s := ⟨h.1, by have := h.2; omega⟩
    exact Or.inl ⟨h, by funext x; simp [ballot, vote, h, ho]⟩
  · by_cases ho : on k s
    · exact Or.inr (Or.inl ⟨h, ho, by funext x; simp [ballot, vote, h, ho]⟩)
    · exact Or.inr (Or.inr ⟨h, ho, by funext x; simp [ballot, vote, h, ho]⟩)

theorem heard_eq (f : Fin 5 → Option Blk) : heard {x : Fin 5 × Blk | f x.1 = some x.2} =
    ((Finset.univ.filter fun v => (f v).isSome : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp [heard, Option.isSome_iff_exists]

theorem support_eq (f : Fin 5 → Option Blk) (C : Blk) :
    support {x : Fin 5 × Blk | f x.1 = some x.2} {x | f x.1 = some x.2} C =
      ((Finset.univ.filter fun v => ∃ X, f v = some X ∧ C ≤ X : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp only [support, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  exact fun _ X Y hX hY => Option.some.inj (hX.symm.trans hY)

theorem opponents_eq (f : Fin 5 → Option Blk) (C : Blk) :
    opponents {x : Fin 5 × Blk | f x.1 = some x.2} C =
      ((Finset.univ.filter fun v => ∃ X, f v = some X ∧ ¬ (X ≤ C ∨ C ≤ X) : Finset (Fin 5)) : Set (Fin 5)) := by
  ext v
  simp only [opponents, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, OneChain]
  exact ⟨fun h => h.elim id fun ⟨X, Y, hX, hY, hn⟩ => absurd (Option.some.inj (hX.symm.trans hY)) hn, Or.inl⟩

noncomputable def count : Nat → Set (Fin 5) → Nat := fun _ A => A.ncard

/-- What a node finds: its camp's block while the camps are apart, and else genesis. -/
theorem majority_iff (k s : Nat) (v : Fin 5) (C : Blk) :
    Majority count s (votes k s v) (votes k s v) C ↔ C ≤ if apart k s then camp v else .g := by
  unfold Majority votes count
  rw [heard_eq, support_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rcases kinds k s v with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, -, e⟩ <;> rw [e]
  · rw [ite_eq_left h]; clear h e; revert v C; decide
  · rw [ite_eq_right h]; clear h e; revert C; decide
  · rw [ite_eq_right h]; clear h e; revert C; decide

/-- Two of five are never half of the committee, so only genesis has half support. -/
theorem half (k s : Nat) (v : Fin 5) (C : Blk)
    (h : (Set.univ : Set (Fin 5)).ncard ≤ 2 * (support (votes k s v) (votes k s v) C).ncard) : C = .g := by
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  unfold votes at h
  rw [hu, support_eq, Set.ncard_coe_finset] at h
  rcases kinds k s v with ⟨_, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ <;> rw [e] at h <;> clear e <;> revert h
  · revert v C; decide
  · revert C; decide
  · revert C; decide

/-- The other camp is less than half of the committee, so a lock on the own block is tolerated. -/
theorem tolerated (k s : Nat) (v : Fin 5) : Tolerated count (fun _ => Set.univ) s (votes k s v) (camp v) := by
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  unfold Tolerated count votes
  rw [Set.inter_univ, opponents_eq, hu, Set.ncard_coe_finset]
  rcases kinds k s v with ⟨_, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ <;> rw [e] <;> clear e <;> revert v <;> decide

/-! ### Locks -/

/-- The notes of node `v` in this run. -/
structure Mine (k : Nat) (v : Fin 5) (n : Nat → Note (Fin 5) Blk) : Prop where
  early : ∀ i, (n i).early = votes k i v
  all : ∀ i, (n i).all = votes k i v
  used : ∀ i, (n i).used = votes k i v
  result : ∀ i, (n i).result = some (if apart k i then camp v else .g)

theorem slow_le {k s : Nat} {v : Fin 5} {n} (hn : Mine k v n) {j : Nat} {X : Blk} (h1 : j + 2 ≤ s) (h2 : s ≤ j + k)
    (h : ∀ i, j < i + k → i ≤ j → ∃ R, (n i).result = some R ∧ X ≤ R) : X ≤ camp v ∧ (2 * k < s → X ≤ .g) := by
  obtain ⟨R, hR, hX⟩ := h j (by omega) le_rfl
  obtain rfl := Option.some.inj ((hn.result j).symm.trans hR)
  by_cases ha : apart k j
  · rw [ite_eq_left ha] at hX
    exact ⟨hX, fun hs => by have := ha.2; omega⟩
  · rw [ite_eq_right ha] at hX
    exact ⟨hX.trans (Or.inl rfl), fun _ => hX⟩

theorem fast_le {k j : Nat} {v : Fin 5} {n} (hn : Mine k v n) {X : Blk}
    (h : IsGreatest (HalfSupport count (fun _ => Set.univ) n j) X) : X = .g := by
  have := h.1.2
  rw [hn.early, hn.all] at this
  exact half k j v X this

/-- What both rules give in this run. -/
structure Fits (k : Nat) (locks : (Nat → Note (Fin 5) Blk) → Nat → Set Blk) : Prop where
  le : ∀ v n, Mine k v n → ∀ s, ∀ X ∈ locks n s, X ≤ camp v ∧ (2 * k < s → X ≤ .g)
  mem : ∀ v n, Mine k v n → ∀ s, k + 2 ≤ s → s ≤ 2 * k → camp v ∈ locks n s
  first : ∀ n, ∀ X ∈ locks n 1, X = .g

theorem window {k : Nat} {v : Fin 5} {n} (hn : Mine k v n) : ∀ i, k < i + k → i ≤ k → ∃ R, (n i).result = some R ∧ camp v ≤ R :=
  fun i h1 h2 => ⟨camp v, by rw [hn.result, ite_eq_left ⟨by omega, h2⟩], le_rfl⟩

theorem fits_fast (k c : Nat) : Fits k (withFast count (fun _ => Set.univ) c (slowLocks k)) := by
  refine ⟨fun v n hn s X hX => ?_, fun v n hn s h1 h2 => Or.inl ⟨k, h1, by omega, by omega, window hn⟩, fun n X hX => ?_⟩
  rotate_left
  · rcases hX with ⟨j, h1, _⟩ | hX
    · omega
    · obtain ⟨j, h1, _⟩ := FastLocks.mem_fast hX
      omega
  rcases hX with ⟨j, h1, h2, _, h⟩ | hX
  · exact slow_le hn h1 h2 h
  · obtain ⟨j, _, _, hg, _⟩ := FastLocks.mem_fast hX
    rw [fast_le hn hg]
    exact ⟨Or.inl rfl, fun _ => le_rfl⟩

theorem fits_held (k c : Nat) : Fits k (heldLocks count (fun _ => Set.univ) k c) := by
  refine ⟨fun v n hn s Y ⟨j, hY⟩ => ?_, fun v n hn s h1 h2 => ⟨k, mem_held.2 ⟨camp v, h1, ?_, Or.inl ⟨by omega, by omega, window hn⟩⟩⟩,
    fun n Y ⟨j, hY⟩ => by obtain ⟨X, h1, _⟩ := mem_held.1 hY; omega⟩
  · obtain ⟨X, h1, rfl, hw⟩ := mem_held.1 hY
    have hle := movedTo_anti (size := count) (K := fun _ => Set.univ) (n := n) j X (Nat.zero_le (s - (j + 1)))
    rcases hw with ⟨h2, _, h⟩ | ⟨_, hg, _⟩
    · have := slow_le hn h1 h2 h
      exact ⟨hle.trans this.1, fun hs => hle.trans (this.2 hs)⟩
    · have hX := fast_le hn hg
      subst hX
      exact ⟨hle.trans (Or.inl rfl), fun _ => hle⟩
  · exact (movedTo_eq fun i _ => by rw [hn.used]; exact tolerated k _ v).symm

/-! ### The run follows the rules -/

variable {k : Nat} {P : Parts (Fin 5) Blk}

theorem view_eq (v : Fin 5) (s : Nat) : (run k).view P.ballot v s = votes k s v :=
  Set.union_eq_self_of_subset_right fun _ hx => hx.1

theorem mine {v : Fin 5} (hv : v < 4) (s : Nat) : Mine k v ((run k).notesFor P.ballot v s ((run k).view P.ballot v s)) := by
  rw [notesFor_view (show v ∈ (run k).awake s from hv)]
  refine ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun i => ite_eq_left hv⟩
  change {x | v < 4 ∧ x ∈ (run k).view P.ballot v i} = _
  rw [view_eq]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

theorem camp_ne (v : Fin 5) : ¬ camp v ≤ Blk.g := by revert v; decide

/-- Both protocols, but for the locks. -/
noncomputable abbrev Q0 (locks : (Nat → Note (Fin 5) Blk) → Nat → Set Blk) : Parts (Fin 5) Blk := simple count locks oneProposal
variable {locks : (Nat → Note (Fin 5) Blk) → Nat → Set Blk}

/-- The head of a node: genesis in slot 1, its camp's block until slot `2 * k`, and then genesis. -/
theorem head (hP : Fits k locks) {v : Fin 5} (hv : v < 4) (s : Nat) :
    (run k).Head (Q0 locks) v s ((run k).view oneProposal v s) (if 1 ≤ s ∧ s < 2 * k then camp v else .g) := by
  have hm := mine (k := k) (P := Q0 locks) hv s
  have maj : ∀ C, Majority count s ((run k).view oneProposal v s) ((run k).view oneProposal v s) C ↔ C ≤ if apart k s then camp v else .g := by
    intro C; rw [show (run k).view oneProposal v s = _ from view_eq (P := Q0 locks) v s]; exact majority_iff k s v C
  by_cases h : 1 ≤ s ∧ s < 2 * k
  · rw [ite_eq_left h]
    refine ⟨fun X hX => (hP.le v _ hm _ X hX).1, fun C hC _ => ?_, ?_⟩
    · have := (maj C).1 hC
      split at this
      · exact this
      · exact this.trans (Or.inl rfl)
    · by_cases ha : apart k s
      · exact Or.inr (Or.inr ((maj _).2 (by rw [ite_eq_left ha])))
      · exact Or.inr (Or.inl (hP.mem v _ hm _ (by unfold apart at ha; omega) (by omega)))
  · rw [ite_eq_right h]
    have ha : 2 ≤ k → ¬ apart k s := fun hk ha => h ⟨ha.1, by have := ha.2; omega⟩
    refine ⟨fun X hX => ?_, fun C hC _ => ?_, Or.inl rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | h0
      · exact (hP.first _ X hX).le
      · exact (hP.le v _ hm _ X hX).2 (by omega)
    · have := (maj C).1 hC
      rwa [ite_eq_right] at this
      rintro ⟨h1, h2⟩; omega

theorem follows (hk : 2 ≤ k) (hP : Fits k locks) :
    (run k).Follows (Q0 locks) where
  tree := by unfold Tree OneChain; decide
  start v _ := ite_eq_right (t := camp v) (show ¬ on k 0 from fun h => absurd h.1 (by omega))
  genuine v s d x X hx := by
    have hx : (if x < 4 ∧ (apart k s → camp x = camp v) then some (vote k s x) else none) = some X := hx
    split at hx
    · rename_i h; exact ⟨Or.inl h.1, fun _ => (Option.some.inj hx).symm⟩
    · exact absurd hx.symm (Option.some_ne_none X)
  keeps _ _ _ _ _ _ := subset_rfl
  joined _ := subset_rfl
  results s v hv C := by
    refine (majority_iff k s v C).trans ⟨fun h => ⟨_, ite_eq_left hv, h⟩, fun ⟨R, hR, h⟩ => ?_⟩
    obtain rfl := Option.some.inj ((ite_eq_left (show v < 4 from hv)).symm.trans hR)
    exact h
  asleep s v hv := ite_eq_right hv
  onParent s v Q hQ := by
    change Q ∈ (if s = 1 then _ else _) at hQ
    split at hQ
    · obtain rfl := hQ
      exact lt_of_le_not_ge (Or.inl rfl) (camp_ne v)
    · exact absurd hQ (Set.notMem_empty Q)
  votes s v hv := by
    refine ⟨_, head hP hv s, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · refine Or.inl ⟨⟨camp v, .g, ∅⟩, rfl, ?_, ?_⟩
      · exact (ite_eq_right (by omega)).symm
      · exact ite_eq_left (show on k 1 from ⟨le_rfl, by omega⟩)
    · refine Or.inr ⟨fun Q hQ => ?_, ?_⟩
      · have hQ : (if s + 1 = 1 then _ else (∅ : Set (Proposal (Fin 5) Blk))) = {Q} := hQ
        rw [ite_eq_right (by omega)] at hQ
        exact absurd (hQ.superset rfl) (Set.notMem_empty Q)
      · change (if on k (s + 1) then camp v else .g) = _
        by_cases h : 1 ≤ s ∧ s < 2 * k
        · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h0, by have := h'.2; omega⟩]
  proposes _ _ _ h := absurd h (Set.notMem_empty _)

theorem good (hs : P.size = count) {s : Nat} (h : k < s) : (run k).Good P.size s where
  arrive x hx v _ := ite_eq_left ⟨hx, fun ha => by have := ha.2; omega⟩
  relay v _ w _ _ _ _ := by
    intro x hx
    have hx : (if x.1 < 4 ∧ (apart k s → camp x.1 = camp v) then some (vote k s x.1) else none) = some x.2 := hx
    have ha : ¬ apart k s := fun ha => by have := ha.2; omega
    simp only [ha, false_imp_iff, and_true] at hx
    change (if x.1 < 4 ∧ (apart k s → camp x.1 = camp w) then some (vote k s x.1) else none) = some x.2
    simp only [ha, false_imp_iff, and_true]
    exact hx
  proposal _ h := absurd h (Set.notMem_empty _)
  majority := by
    have h1 : (run k).others s = (({4} : Finset (Fin 5)) : Set (Fin 5)) := by simp [run]
    have h2 : (run k).voters s = ((Finset.univ.filter fun v : Fin 5 => v < 4 : Finset (Fin 5)) : Set (Fin 5)) := by
      ext v; simp [run]
    rw [hs, h1, h2]
    unfold count
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    decide

end Camps

theorem notFaster : NotFaster := by
  intro k c hk
  have hu : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [Set.ncard_univ]; simp
  refine ⟨Fin 5, Camps.Blk, inferInstance, inferInstance, inferInstance, fun _ => Set.univ, Camps.run k,
    Camps.follows hk (Camps.fits_held k c), Camps.follows hk (Camps.fits_fast k c),
    fun s hs => Camps.good (P := Camps.Q0 (heldLocks (fun _ A => A.ncard) (fun _ => Set.univ) k c)) rfl hs, fun s => ?_, 0, (by decide : (0 : Fin 5) < 4), 2, (by decide : (2 : Fin 5) < 4), ?_⟩
  · change 2 * ({4} : Set (Fin 5)).ncard < _
    rw [hu, Set.ncard_singleton]
    omega
  · have h : ∀ v, (Camps.run k).vote (2 * k) v = Camps.camp v := fun v => ite_eq_left ⟨by omega, le_rfl⟩
    rw [h, h]
    unfold OneChain
    decide

theorem giveUp_ok {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} (hc : c ≤ k) : Claims V B k c :=
  claims ⟨countingWorks, majorityChooses, headsExist, startWorks, recoveryWorks, outageWorks⟩ Paper.numbersCount Paper.oneProposalOk
    heldLocking heldBacked heldArmed hc

end Consensus.Layers.Steps.GiveUp
end
