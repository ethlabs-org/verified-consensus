module
public import ConsensusLeanTest.Layers.Check.TodayOutput
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

@[expose] public section

/-! # Runs in which the output is less than what was confirmed

Not part of the design and not measured. There are two blocks: genesis is `false`, and `true` is on
it. -/

set_option linter.style.longLine false
set_option linter.unusedDecidableInType false

namespace Consensus.Layers.Today
open Chain Finality Framed Relation

abbrev N5 := Fin 5
abbrev card5 (p : N5 → Prop) [DecidablePred p] : Nat := (Finset.univ.filter p).card
theorem ncard5 (p : N5 → Prop) [DecidablePred p] : ({x | p x} : Set N5).ncard = card5 p := by
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp

/-- A majority, for votes that Lean can compute. -/
abbrev Maj5 (E S : N5 → Bool → Bool) (C : Bool) : Prop :=
  card5 (fun x => ∃ X, S x X = true) < 2 * card5 fun x => (∃ X, E x X = true ∧ C ≤ X) ∧ ∀ X Y, S x X = true → S x Y = true → X = Y
def set5 (S : N5 → Bool → Bool) : Votes N5 Bool := {x | S x.1 x.2 = true}
theorem maj5 {E S : N5 → Bool → Bool} {C : Bool} (n : Nat) : Majority (fun _ A => A.ncard) n (set5 E) (set5 S) C ↔ Maj5 E S C := by
  unfold Majority Maj5
  rw [← ncard5, ← ncard5]
  exact Iff.rfl

theorem up_true : ∀ {a b : Bool}, a = true → a ≤ b → b = true := by decide
theorem tree2 : Tree Bool := fun a b _ _ _ => le_total a b

/-! ## An old record is shown again

Validators 1 to 3 are honest, 0 and 4 are faulty. Nodes 1 and 2 confirm `true` in slot 1, and node 3
misses their votes. In every later slot 1 and 2 vote for `true` and 3 for genesis. The faulty ones
vote for genesis, and their votes come to node 3 in time for its next vote, but to 1 and 2 only a
delay later. So until then `true` has two votes of three at node 1, and then two of five. -/

namespace Old

abbrev up (v : N5) : Bool := v = 1 ∨ v = 2 ∨ v = 3
/-- The votes at node `v` in slot 0, slot 1 and later slots, `d` delays after the start. -/
def S (q : Nat) (v : N5) (d : Nat) (x : N5) (X : Bool) : Bool := match q with
  | 0 => up x ∧ X = false
  | 1 => if v = 3 then x = 3 ∧ X = false else (x = 1 ∨ x = 2) ∧ X = true
  | _ => up x ∧ X = decide (x ≠ 3) ∨ ¬ up x ∧ X = false ∧ (if v = 3 then 3 ≤ d else 4 ≤ d)
abbrev Q : Proposal N5 Bool := ⟨true, false, full ∅ 0⟩

def run : Run N5 Bool where
  voters _ := {v | up v = true}
  others _ := {v | up v = false}
  up _ _ := {v | up v = true}
  vote s v := decide (1 ≤ s ∧ v ≠ 3)
  seen v s d := set5 (S (min s 2) v (min d 6))
  has v t := {X | X = true → 5 ≤ t ∧ v ≠ 3 ∨ 10 ≤ t}
  root _ _ := ⊥
  early _ := ∅
  result v s := if up v then some (decide (s = 1 ∧ v ≠ 3)) else none
  received s v := {R | R = Q ∧ s = 1 ∧ v ≠ 3}
  leaders _ := ∅

noncomputable abbrev P : Parts N5 Bool := Paper.inCore N5 Bool 2

theorem see (v s d x X) : ((x, X) ∈ run.seen v s d) = (S (min s 2) v (min d 6) x X = true) := rfl

/-- All votes are resolved from 2 delays on. -/
theorem look_eq (v s d t) (hd : 2 ≤ d ∨ s = 0) : run.look v s d t = full (set5 (S (min s 2) v (min d 6))) t := by
  refine congrArg (fun E => (⟨_, E, t⟩ : Look N5 Bool)) (Set.ext fun ⟨x, X⟩ => ⟨fun h => h.1, fun h => ⟨h, fun hX => ?_, bot_le⟩⟩)
  change S (min s 2) v (min d 6) x X = true at h
  change X = true at hX
  subst hX
  rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with rfl | rfl | hs
  · simp [S] at h
  · refine Or.inl ⟨by omega, ?_⟩
    rintro rfl
    simp [S] at h
  · exact Or.inr (by omega)

theorem view_eq (v s) : run.view oneProposal v s = full (set5 (S (min s 2) v 3)) (4 * s + 5) := by
  have e : run.taken oneProposal v s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨h1, h2, _⟩ => by
    have := among_one _ _ _ h1
    obtain ⟨h3, -⟩ := this
    rw [h3] at h2
    exact h2.elim
  unfold Run.view
  rw [e, look_eq v s 3 _ (by omega)]
  simp [full]

/-- The highest block with a majority, `d` delays after the start. -/
abbrev top (s : Nat) (v : N5) (d : Nat) : Bool := decide (s = 1 ∧ v ≠ 3 ∨ 2 ≤ s ∧ if v = 3 then d < 3 else d < 4)

theorem maj_top (v s d t) (hv : up v = true) : Majority (fun _ A => A.ncard) s (full (set5 (S (min s 2) v (min d 6))) t).resolved (full (set5 (S (min s 2) v (min d 6))) t).all true ↔ top s v d = true := by
  refine (maj5 s).trans ?_
  have key : ∀ q ≤ 2, ∀ d ≤ 6, ∀ v, up v = true → (Maj5 (S q v d) (S q v d) true ↔ top q v d = true) := by decide +kernel
  have h := key (min s 2) (by omega) (min d 6) (by omega) v hv
  refine h.trans ?_
  simp only [top, decide_eq_true_eq]
  refine or_congr (and_congr_left fun _ => by omega) (and_congr (by omega) ?_)
  split <;> omega

theorem head_top {v s d t} {L : Set Bool} (hv : up v = true) (hL : ∀ X ∈ L, X = ⊥) : IsHead (fun _ A => A.ncard) L s (full (set5 (S (min s 2) v (min d 6))) t) (top s v d) := by
  have h := maj_top v s d t hv
  refine ⟨fun X hX => hL X hX ▸ bot_le, fun C hC _ => ?_, ?_⟩
  · cases C
    · exact Bool.false_le _
    · exact (h.1 hC).ge
  · cases e : top s v d
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (h.2 e))

theorem locks_bot (v s) (St : Look N5 Bool) : ∀ X, X ∈ P.binds run v s St ∨ X ∈ P.holds run v s ∨ X ∈ P.vetoes run v s → X = ⊥ := by
  intro X hX
  have low := (still (slowLocks (V := N5) (B := Bool) 2)).1
  obtain ⟨L, rfl, -, j, -, H, M, hM, h1, -⟩ : ∃ L : Lock Bool, L.block = X ∧ s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ slowLocks 2 j (fun i _ => run.notes v i) H, L.block ≤ M.block ∧ L.last = M.last :=
    hX.elim (fun ⟨L, hL, h⟩ => ⟨L, h, moved_from low L hL⟩) fun h => h.elim (fun ⟨L, hL, h⟩ => ⟨L, h, held_from low s L hL⟩) fun ⟨L, hL, h⟩ => ⟨L, h, left_from low L hL⟩
  obtain ⟨-, ⟨h2, h3⟩, -⟩ := hM
  refine le_bot_iff.1 (h1.trans ?_)
  have no : ∀ i, i ≠ 1 → (∃ R, (run.notes v i).result = some R ∧ M.block ≤ R) → M.block ≤ ⊥ := by
    rintro i hi ⟨R, hR, h⟩
    change (if up v then some (decide (i = 1 ∧ v ≠ 3)) else none) = some R at hR
    split at hR
    · cases hR
      simpa [hi] using h
    · cases hR
  rcases Nat.lt_or_ge j 2 with h | h
  · exact no 0 (by omega) (h3 0 (by omega) (by omega))
  · exact no j (by omega) (h3 j le_rfl (by omega))

theorem follows : run.Follows P where
  tree := tree2
  start _ _ := rfl
  genuine v s d x X h := by
    rw [see] at h
    refine ⟨?_, fun hx => ?_⟩
    · cases e : up x
      · exact Or.inr e
      · exact Or.inl e
    · change up x = true at hx
      change X = decide (1 ≤ s ∧ x ≠ 3)
      have key : ∀ q ≤ 2, ∀ d ≤ 6, ∀ v x X, up x = true → S q v d x X = true → X = decide (1 ≤ q ∧ x ≠ 3) := by decide +kernel
      rw [key (min s 2) (by omega) (min d 6) (by omega) v x X hx h]
      congr 1
      apply propext
      exact and_congr_left fun _ => by omega
  before _ _ _ _ := subset_rfl
  keeps s d' _ v _ d hd := by
    rintro ⟨x, X⟩ h
    rw [see] at h ⊢
    have key : ∀ q ≤ 2, ∀ d' ≤ 6, ∀ d ≤ d', ∀ v x X, S q v d x X = true → S q v d' x X = true := by decide +kernel
    exact key _ (by omega) _ (by omega) _ (by omega) v x X h
  stores v t t' ht X h hX := (h hX).imp (fun h => ⟨by omega, h.2⟩) fun h => by omega
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v hv C := by
    change up v = true at hv
    have e1 : (run.look v s 2 (4 * s + 6)).resolved = set5 (S (min s 2) v 2) := by rw [look_eq v s 2 _ (by omega)]; rfl
    have e2 : run.result v s = some (decide (s = 1 ∧ v ≠ 3)) := ite_eq_left hv
    rw [e1, e2]
    refine (maj5 (E := S (min s 2) v 2) (S := S (min s 2) v 6) s).trans ?_
    have key : ∀ q ≤ 2, ∀ v C, up v = true → (Maj5 (S q v 2) (S q v 6) C ↔ C ≤ decide (q = 1 ∧ v ≠ 3)) := by decide +kernel
    refine (key (min s 2) (by omega) v C hv).trans ?_
    rw [show (decide (min s 2 = 1 ∧ v ≠ 3)) = decide (s = 1 ∧ v ≠ 3) by congr 1; apply propext; exact and_congr_left fun _ => by omega]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  asleep s v hv := ite_eq_right hv
  onParent := by
    rintro s v _ ⟨rfl, rfl, hv⟩
    exact ⟨by decide, fun _ => Or.inl ⟨le_rfl, hv⟩⟩
  votes s v hv := by
    change up v = true at hv
    refine ⟨top s v 3, ?_, ?_, fun h => h.elim⟩
    · rw [show P.ballot = oneProposal from rfl, view_eq]
      exact head_top (d := 3) hv fun X hX => locks_bot v s _ X (Or.inl hX)
    · rw [run.open_all P (v := v) (s := s) rfl]
      change (∃ R, run.received (s + 1) v = {R} ∧ R.parent = _ ∧ _) ∨ _
      by_cases h : s = 0 ∧ v ≠ 3
      · obtain ⟨rfl, h⟩ := h
        exact Or.inl ⟨Q, Set.ext fun R => ⟨fun h => h.1, fun e => ⟨e, rfl, h⟩⟩, rfl, by simp [run, h]⟩
      · refine Or.inr ⟨fun R hR => ?_, ?_⟩
        · obtain ⟨-, h1, h2⟩ : R ∈ run.received (s + 1) v := hR ▸ rfl
          exact absurd ⟨by omega, h2⟩ h
        · change decide (1 ≤ s + 1 ∧ v ≠ 3) = _
          simp only [top, decide_eq_decide]
          by_cases h3 : v = 3
          · simp [h3]
          · have : s ≠ 0 := fun e => h ⟨e, h3⟩
            simp only [h3, not_false_eq_true, and_true, ite_false, ne_eq]
            omega
  proposes _ _ _ h := h.elim

theorem good {s : Nat} (hs : 2 ≤ s) : run.Good P.toCount s where
  arrive x hx v hv := by
    change up x = true at hx
    change S (min s 2) v 2 x (decide (1 ≤ s ∧ x ≠ 3)) = true
    rw [show min s 2 = 2 by omega, show decide (1 ≤ s ∧ x ≠ 3) = decide (x ≠ 3) by congr 1; apply propext; exact and_iff_right (by omega)]
    change up v = true at hv
    clear hs
    revert x v; decide +kernel
  blocks x _ v _ _ _ := Or.inr (by omega)
  majority := by
    change ({x | up x = false} : Set N5).ncard < ({x | up x = true} : Set N5).ncard
    rw [ncard5, ncard5]; decide
  relay d h1 h2 v hv w hw _ := by
    refine ⟨fun x X hX => Or.inl ?_, fun _ _ _ _ => Or.inr (by omega)⟩
    rw [see] at hX ⊢
    rw [show min s 2 = 2 by omega] at hX ⊢
    have key : ∀ d ≤ 5, 2 ≤ d → ∀ v w x X, S 2 v d x X = true → S 2 w (d + 1) x X = true := by decide +kernel
    rw [show min d 6 = d by omega] at hX
    rw [show min (d + 1) 6 = d + 1 by omega]
    exact key d h2 h1 v w x X hX
  earlier _ _ _ _ _ _ _ _ := Or.inr (by omega)
  proposal _ h := h.elim

theorem record {s : Nat} (hs : 2 ≤ s) : run.record P 1 s = true := by
  have res : ∀ i, run.result 1 i = some (decide (i = 1)) := fun i => by
    change (if up 1 then some (decide (i = 1 ∧ (1 : N5) ≠ 3)) else none) = _
    simp
  have no : ∀ i, ∀ R : Bool, ¬ ∃ X ∈ P.vetoes run 1 i, ¬ OneChain R X := fun i R ⟨X, hX, hn⟩ => hn (locks_bot 1 i (full ∅ 0) X (Or.inr (Or.inr hX)) ▸ Or.inr bot_le)
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : run.record P 1 1 = false := by
      rw [Run.record, res]
      dsimp only
      split <;> rfl
    rw [Run.record, res, h1]
    dsimp only
    rw [ite_eq_right]
    · rfl
    · rintro (h | ⟨h, -⟩)
      · exact no _ _ h
      · exact absurd h (by decide)
  | succ s hs ih =>
    rw [Run.record, res, ih]
    dsimp only
    rw [ite_eq_left]
    refine Or.inr ⟨le_top, fun _ => Or.inr (by omega), bot_le⟩

end Old

theorem oldRecordShows : OldRecordShows := by
  have h := Old.follows
  refine ⟨N5, Bool, inferInstance, inferInstance, inferInstance, 2, 2, Old.run, fun v t => Old.top (slotAt t) v (t - 4 * slotAt t), le_rfl, h, fun i hi => Old.good hi, fun v t hv => ?_,
    1, 18, 20, true, by omega, ⟨fun i hi _ => Old.good hi, by decide, Or.inr (by decide)⟩, ⟨(rfl : Old.up 1 = true), fun _ => (rfl : Old.up 1 = true)⟩, ⟨(rfl : Old.up 1 = true), fun _ => (rfl : Old.up 1 = true)⟩, ⟨?_, by decide⟩, fun hn => ?_⟩
  · have hv : Old.up v = true := hv.1
    change IsHead _ _ _ _ _
    rw [Old.look_eq v (slotAt t) (t - 4 * slotAt t) t (by unfold slotAt; omega)]
    refine Old.head_top hv fun X hX => ?_
    change (if t = 4 * slotAt t + 5 then _ else _) at hX
    split at hX
    · exact Old.locks_bot v _ _ X (Or.inl hX)
    · rcases hX with hX | ⟨-, hX⟩
      · exact Old.locks_bot v _ (full ∅ 0) X (Or.inr (Or.inl hX))
      · generalize slotAt t = s at hX
        cases s with
        | zero => exact hX.elim
        | succ m =>
          change X ∈ (if Old.run.result v m = none then _ else _) at hX
          split at hX
          · exact Old.locks_bot v _ _ X (Or.inl hX)
          · exact Old.locks_bot v _ (full ∅ 0) X (Or.inr (Or.inr hX))
  · change true ≤ orRoot _ _ (Old.run.record Old.P 1 4)
    rw [Old.record (by omega)]
    unfold orRoot
    rw [ite_eq_left ⟨fun _ => Or.inr (by omega), bot_le⟩]
  · exact absurd hn.2 (by decide)

/-! ## The output lacks a block that was just confirmed

Two of five members vote. They confirm `true` in slot 1. That is less than half of the committee, so
they write no lock on it. All votes of later slots are lost. -/

namespace Less

abbrev up (v : N5) : Bool := v = 1 ∨ v = 2
/-- The votes at every node in slot 0, slot 1 and later slots. -/
def S (q : Nat) (x : N5) (X : Bool) : Bool := up x ∧ (q = 0 ∧ X = false ∨ q = 1 ∧ X = true)
abbrev Q : Proposal N5 Bool := ⟨true, false, full ∅ 0⟩

def run : Run N5 Bool where
  voters _ := {v | up v = true}
  others _ := ∅
  up _ _ := {v | up v = true}
  vote s _ := decide (s = 1 ∨ s = 2)
  seen _ s _ := set5 (S (min s 2))
  has _ t := {X | X = true → 5 ≤ t}
  root _ _ := ⊥
  early _ := ∅
  result v s := if up v = true ∧ s < 2 then some (decide (s = 1)) else none
  received s _ := {R | R = Q ∧ s = 1}
  leaders _ := ∅

/-- No votes for finality. -/
def record : Record N5 Bool := ⟨fun _ => 0, fun _ => none, fun _ => ∅, fun _ => ∅⟩
def K (_ : N5) (t : Nat) : Known Bool := ⟨{X | X = true → 5 ≤ t}, ⊥, none⟩
abbrev Φ : N5 → Nat → Limits Bool := fun v t => (K v t).limits record
abbrev com (_ : Nat) : Set N5 := Set.univ
abbrev rank (X : Bool) : Nat := X.toNat
noncomputable abbrev P : Parts N5 Bool := goldilocks 2 2 com rank Φ run.domain

theorem see (v s d x X) : ((x, X) ∈ run.seen v s d) = (S (min s 2) x X = true) := rfl

theorem look_eq (v s d t) (hd : 1 ≤ d ∨ s ≠ 1) : run.look v s d t = full (set5 (S (min s 2))) t := by
  refine congrArg (fun E => (⟨_, E, t⟩ : Look N5 Bool)) (Set.ext fun ⟨x, X⟩ => ⟨fun h => h.1, fun h => ⟨h, fun hX => ?_, bot_le⟩⟩)
  change S (min s 2) x X = true at h
  change X = true at hX
  subst hX
  have h1 : (x = 1 ∨ x = 2) ∧ min s 2 = 1 := by simpa [S] using h
  omega

theorem view_eq (v s) : run.view twoProposals v s = full (set5 (S (min s 2))) (4 * s + 5) := by
  have e : run.taken twoProposals v s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ⟨R, x⟩ ⟨h1, h2, _⟩ => by
    have h1 : run.received (s + 1) v = {R} := h1
    obtain ⟨h3, -⟩ : R ∈ run.received (s + 1) v := h1 ▸ rfl
    subst h3
    exact h2.elim
  unfold Run.view
  rw [e, look_eq v s 3 _ (by omega)]
  simp [full]

theorem maj_iff (s C) : Majority (fun _ A => A.ncard) s (set5 (S (min s 2))) (set5 (S (min s 2))) C ↔ s < 2 ∧ C ≤ decide (s = 1) := by
  refine (maj5 s).trans ?_
  have key : ∀ q ≤ 2, ∀ C, Maj5 (S q) (S q) C ↔ q < 2 ∧ C ≤ decide (q = 1) := by decide +kernel
  refine (key (min s 2) (by omega) C).trans ?_
  rw [show decide (min s 2 = 1) = decide (s = 1) by congr 1; apply propext; omega]
  exact and_congr_left fun _ => by omega

theorem locks_bot (v s) (St : Look N5 Bool) : ∀ X, X ∈ P.binds run v s St ∨ X ∈ P.holds run v s ∨ X ∈ P.vetoes run v s → X = ⊥ := by
  intro X hX
  have low : ((locks (B := Bool) (fun (_ : Nat) (A : Set N5) => A.ncard) com 2 2).within Φ).Lowers := today_lowers
  obtain ⟨L, rfl, h0, j, hj, H, M, hM, h1, h1'⟩ : ∃ L : Lock Bool, L.block = X ∧ s < L.last ∧ ∃ j < s, ∃ H, ∃ M ∈ ((locks (B := Bool) (fun (_ : Nat) (A : Set N5) => A.ncard) com 2 2).within Φ).writes j (fun i _ => run.notes v i) H,
      L.block ≤ M.block ∧ L.last = M.last :=
    hX.elim (fun ⟨L, hL, h⟩ => ⟨L, h, moved_from low L hL⟩) fun h => h.elim (fun ⟨L, hL, h⟩ => ⟨L, h, held_from low s L hL⟩) fun ⟨L, hL, h⟩ => ⟨L, h, left_from low L hL⟩
  refine le_bot_iff.1 (h1.trans ?_)
  have no : ∀ i, i ≠ 1 → (∃ R, (run.notes v i).result = some R ∧ M.block ≤ R) → M.block ≤ ⊥ := by
    rintro i hi ⟨R, hR, h⟩
    change (if up v = true ∧ i < 2 then some (decide (i = 1)) else none) = some R at hR
    split at hR
    · cases hR
      simpa [hi] using h
    · cases hR
  rcases hM with ⟨-, ⟨h2, h3⟩, -⟩ | ⟨-, -, -, ⟨⟨h2, h3⟩, -⟩, -⟩
  · rcases Nat.lt_or_ge j 2 with h | h
    · exact no 0 (by omega) (h3 0 (by omega) (by omega))
    · exact no j (by omega) (h3 j le_rfl (by omega))
  · -- less than half of the committee voted
    exfalso
    have h4 : (Set.univ : Set N5).ncard ≤ 2 * (support (run.notes v j).early (run.notes v j).all M.block).ncard := h3
    have h5 := Set.ncard_le_ncard (s := support (run.notes v j).early (run.notes v j).all M.block) (t := {v | up v = true}) (fun x ⟨⟨Y, hY, _⟩, _⟩ => by
      have h : S (min j 2) x Y = true := hY.1
      simp only [S, decide_eq_true_eq] at h
      exact decide_eq_true h.1) (Set.toFinite _)
    rw [ncard5, show card5 (fun v => up v = true) = 2 by decide] at h5
    rw [Set.ncard_univ] at h4
    simp at h4
    omega

theorem stop_iff {v t C} : C ∈ (Φ v t).stop ↔ (C = true → 5 ≤ t) :=
  ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
theorem cross_iff {v t C} : C ∈ (Φ v t).cross ↔ (C = true → 5 ≤ t) := by
  refine ⟨fun ⟨_, W, hW, hC⟩ h => stop_iff.1 hW (up_true h hC), fun h => ⟨bot_le, C, stop_iff.2 h, le_rfl⟩⟩

/-- The end of a walk from genesis. -/
theorem walk_end {v s t} {dom : Set Bool} {L : Set Bool} (hL : ∀ X ∈ L, X = ⊥) (hd : ⊥ ∈ dom) (hd' : s = 1 → true ∈ dom) (hs : s = 1 → 5 ≤ t) :
    let l := (Φ v t).inside dom
    (byScore (fun _ A => A.ncard) rank l.cross l.stop s (full (set5 (S (min s 2))) t)).IsEnd (insert l.root L) (decide (s = 1)) := by
  intro l
  have b : ⊥ ∈ l.stop := ⟨stop_iff.2 fun h => (by cases h), fun _ => hd⟩
  have g : IsGreatest (insert l.root L) (⊥ : Bool) := ⟨Or.inl rfl, fun X hX => hX.elim (fun h => h.le) fun h => (hL X h).le⟩
  have sc : ∀ C : Bool, (heard (set5 (S (min s 2)))).ncard < 2 * score (fun _ A => A.ncard) s (full (set5 (S (min s 2))) t) C ↔ s < 2 ∧ C ≤ decide (s = 1) := fun C => by
    rw [← maj_iff s C]
    have e : votedTwice (set5 (S (min s 2))) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨X, Y, hX, hY, hn⟩ => by
      have key : ∀ q ≤ 2, ∀ x X Y, S q x X = true → S q x Y = true → X = Y := by decide +kernel
      exact hn (key _ (by omega) x X Y hX hY)
    unfold Majority score full
    rw [e, Set.empty_union]
  have kids : ∀ D, D ∈ (byScore (fun _ A => A.ncard) rank l.cross l.stop s (full (set5 (S (min s 2))) t)).children ⊥ → D = true ∧ s = 1 := fun D hD => by
    have h := (sc D).1 (hD.2.2 b)
    cases D
    · exact absurd hD.1.1 (lt_irrefl _)
    · exact ⟨rfl, of_decide_eq_true (up_true rfl h.2)⟩
  by_cases h1 : s = 1
  · rw [decide_eq_true h1]
    have mem : true ∈ (byScore (fun _ A => A.ncard) rank l.cross l.stop s (full (set5 (S (min s 2))) t)).children ⊥ :=
      ⟨⟨by decide, fun c h1 h2 => by cases c; exacts [absurd h1 (lt_irrefl _), absurd h2 (lt_irrefl _)]⟩, ⟨bot_le, true, ⟨stop_iff.2 fun _ => hs h1, fun _ => hd' h1⟩, le_rfl⟩, fun _ => (sc true).2 ⟨by omega, by simp [h1]⟩⟩
    exact ⟨⊥, g, .single ⟨mem, fun D' hD' hn => absurd (kids D' hD').1 hn⟩, Set.eq_empty_iff_forall_notMem.2 fun D hD => not_top_lt hD.1.1⟩
  · rw [decide_eq_false h1]
    exact ⟨⊥, g, .refl, Set.eq_empty_iff_forall_notMem.2 fun D hD => h1 (kids D hD).2⟩

theorem follows : run.Follows P where
  tree := tree2
  start _ _ := rfl
  genuine v s d x X h := by
    rw [see] at h
    simp only [S, decide_eq_true_eq] at h
    refine ⟨Or.inl (decide_eq_true h.1), fun _ => ?_⟩
    change X = decide (s = 1 ∨ s = 2)
    rcases h.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (decide_eq_false (by omega)).symm
    · exact (decide_eq_true (by omega)).symm
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  stores _ _ _ ht _ h hX := (h hX).trans ht
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := subset_rfl
  results s v hv C := by
    change up v = true at hv
    have e : (run.look v s 2 (4 * s + 6)).resolved = set5 (S (min s 2)) := by rw [look_eq v s 2 _ (by omega)]; rfl
    rw [e]
    refine ((exists_congr fun D => and_congr Iff.rfl (and_iff_right bot_le)).trans (exists_congr fun D => and_congr Iff.rfl (maj_iff s D))).trans ?_
    change _ ↔ ∃ R, (if up v = true ∧ s < 2 then some (decide (s = 1)) else none) = some R ∧ _
    by_cases h : s < 2
    · rw [ite_eq_left ⟨hv, h⟩]
      exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => by cases h1; exact ⟨_, h2, h, le_rfl⟩⟩
    · rw [ite_eq_right fun h' => h h'.2]
      exact ⟨fun ⟨_, _, h1, _⟩ => absurd h1 h, fun ⟨_, h1, _⟩ => by cases h1⟩
  asleep s v hv := ite_eq_right fun h => hv h.1
  onParent := by
    rintro s v _ ⟨rfl, rfl⟩
    exact ⟨by decide, fun _ => le_rfl⟩
  votes s v hv := by
    refine ⟨decide (s = 1), ?_, ?_, fun h => h.elim⟩
    · rw [show P.ballot = twoProposals from rfl, view_eq]
      change (let L := forHead Φ run.domain v s (4 * s + 5); (byScore _ rank L.cross L.stop _ _).IsEnd (insert L.root _) _)
      rw [forHead_vote]
      exact walk_end (fun X hX => locks_bot v s _ X (Or.inl hX)) ⟨fun h => (by cases h), Or.inl fun h => by cases h⟩ (fun h => ⟨fun _ => by omega, Or.inl fun _ => by omega⟩) fun h => by omega
    · change (∃ R ∈ run.open P v s, R.parent = _ ∧ _) ∨ _
      by_cases h : s = 0
      · subst h
        refine Or.inl ⟨Q, ⟨⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
        change true ∈ (forHead Φ run.domain v 0 5).cross
        rw [show forHead Φ run.domain v 0 5 = _ from forHead_vote]
        exact ⟨bot_le, true, ⟨stop_iff.2 fun _ => le_rfl, fun _ =>
          ⟨fun _ => le_rfl, Or.inr ⟨Q, ⟨rfl, rfl⟩, le_rfl⟩⟩⟩, le_rfl⟩
      · refine Or.inr ⟨fun R hR => absurd hR.1.2 (by omega), ?_⟩
        change decide (s + 1 = 1 ∨ s + 1 = 2) = _
        congr 1; apply propext; omega
  proposes _ _ _ h := h.elim

theorem runs : Runs 2 2 com rank run record (fun _ => none) K Set.univ where
  ranks := by intro a b; cases a <;> cases b <;> simp
  chain := follows
  finality := ⟨tree2, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => by cases h⟩
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ _ => Set.toFinite _, fun _ _ b hb a hab ha => hb (up_true ha hab)⟩
    genesis := fun _ _ h => by cases h
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough := by simp

theorem good {s : Nat} (hs : s < 2) : run.Good P.toCount s where
  arrive x hx v _ := by
    change up x = true at hx
    change S (min s 2) x (decide (s = 1 ∨ s = 2)) = true
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [S, hx]
  blocks x _ v _ _ h := by
    have : s = 1 ∨ s = 2 := of_decide_eq_true h
    omega
  majority := by
    change (∅ : Set N5).ncard < ({x | up x = true} : Set N5).ncard
    rw [Set.ncard_empty, ncard5]; decide
  relay d _ _ v _ w _ _ := ⟨backed_of le_rfl, fun b hb _ h => (hb h).trans (by omega)⟩
  earlier i hi _ _ _ _ _ h := by
    have : i = 1 ∨ i = 2 := of_decide_eq_true h
    omega
  proposal _ h := h.elim

theorem offend : 3 * {v | record.Offends v}.ncard < Nat.card N5 := by
  have h : {v | record.Offends v} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v ⟨_, _, _, _, _, _, h1, _⟩ => h1
  rw [h, Set.ncard_empty]; simp

/-- After the count of slot 1 the head is genesis, since there are no votes of slot 2. -/
theorem head_genesis : HeadAt rank run P Φ 1 10 false := by
  refine ⟨false, ?_, Or.inl rfl⟩
  rw [show slotAt 10 = 2 from rfl, look_eq 1 2 _ _ (by omega)]
  have h := walk_end (v := 1) (s := 2) (t := 10) (dom := Set.univ) (L := (highestUpTo (Φ 1 10).Fits '' liveAt run P 1 10)) ?_ trivial (fun _ => trivial) (by omega)
  · change (let L := forHead Φ (fun _ _ => Set.univ) 1 2 10; (byScore _ rank L.cross L.stop _ _).IsEnd (insert L.root _) _)
    rw [forHead_univ]
    rw [inside_univ] at h
    exact h
  · rintro _ ⟨X, hX, rfl⟩
    refine le_bot_iff.1 ((highestUpTo_le _ _).trans (le_of_eq ?_))
    rcases hX with hX | ⟨-, hX⟩
    · exact locks_bot 1 2 (full ∅ 0) X (Or.inr (Or.inl hX))
    · obtain ⟨m, e, hX⟩ := before_cases hX
      have e : 2 = m + 1 := e
      obtain rfl : m = 1 := by omega
      exact hX.elim (fun h => locks_bot 1 _ _ X (Or.inl h)) fun h => locks_bot 1 _ (full ∅ 0) X (Or.inr (Or.inr h))

end Less

theorem showsLess : ShowsLess := by
  classical
  have there := outputThere Less.com Less.rank Less.run Less.record _ Less.K Set.univ Less.runs (fun _ => Set.toFinite _) Less.offend
  choose head hh using there
  refine ⟨N5, Bool, inferInstance, inferInstance, inferInstance, 2, 2, Less.com, Less.rank, Less.run, Less.record, _, Less.K, Set.univ, fun v t => if v = 1 ∧ t = 10 then false else head v t, le_rfl, Less.runs, fun v t _ => ?_,
    1, 1, true, fun i hi => Less.good (by omega), ⟨(rfl : Less.up 1 = true), fun _ => (rfl : Less.up 1 = true)⟩, ⟨⟨true, Or.inl rfl, le_rfl⟩, fun X hX => ?_⟩, fun h => ?_⟩
  · dsimp only
    split
    · rename_i h
      rw [h.1, h.2]
      exact Less.head_genesis
    · exact hh v t
  · exact Or.inr ((Less.locks_bot 1 1 (full ∅ 0) X (Or.inr (Or.inr hX))).le.trans bot_le)
  · have h2 : true ≤ (if (1 : N5) = 1 ∧ 4 * 1 + 6 = 10 then false else head 1 (4 * 1 + 6)) := h.2
    rw [ite_eq_left ⟨rfl, rfl⟩] at h2
    exact absurd h2 (by decide)

end Consensus.Layers.Today
end
