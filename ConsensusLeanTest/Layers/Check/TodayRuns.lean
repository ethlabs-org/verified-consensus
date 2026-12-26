module
public import ConsensusLeanTest.Layers.Check.Move
public import ConsensusLeanTest.Layers.Combined.TodayObligations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

@[expose] public section

/-! # Example runs of today's Goldilocks on paper

Not part of the design and not measured. A run with four validators is given by finite tables, and
`Tab.runs` turns checks that Lean can compute into the rules. Validator 0 is faulty, the others are
always awake. All tables are constant from slot `N` on. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.constructorNameAsVariable false

namespace Consensus.Layers.Today
open Chain Finality Framed Relation

abbrev N4 := Fin 4

/-- The tables. The first number is a slot. -/
structure Tab (B : Type) where
  N : Nat
  vote : Nat → N4 → B
  sees : Nat → N4 → N4 → B → Bool
  res : Nat → N4 → B
  /-- The highest block with half support after a slot. -/
  fast : Nat → N4 → Option B
  root : Nat → N4 → B
  chains : Nat → N4 → B → Bool
  just : Nat → N4 → Option (Nat × B)
  /-- The only proposal received: block and parent. -/
  got : Nat → N4 → Option (B × B)
  leads : Nat → Bool
  /-- With the votes of a slot: where giving up and the limits move a lock, and the walk. -/
  give : Nat → N4 → B → B
  move : Nat → N4 → B → B
  start : Nat → N4 → B
  mid : Nat → N4 → B
  head : Nat → N4 → B
  height : B → Nat
  final : B → Option (Nat × B)
  justified : B → Option (Nat × B)
  leaving : B → N4 → Nat → B → Bool
  finalizing : B → N4 → Nat → B → Bool
  /-- The slot in which a vote to leave a height was cast. -/
  cast : N4 → Nat → B → Nat
  rank : B → Nat

namespace Tab
variable {B : Type} [PartialOrder B] [OrderBot B] [Fintype B] [DecidableEq B] [DecidableRel (α := B) (· ≤ ·)] (T : Tab B)

abbrev ix (s : Nat) : Nat := min s T.N
noncomputable abbrev count (_ : Nat) (A : Set N4) : Nat := A.ncard
def V (v : N4) (s : Nat) : Votes N4 B := {x | T.sees (T.ix s) v x.1 x.2 = true}

def run : Run N4 B where
  voters _ := {v | v ≠ 0}
  others _ := {0}
  awake _ := {v | v ≠ 0}
  vote s v := T.vote (T.ix s) v
  seen v s _ := T.V v s
  result v s := if v = 0 then none else some (T.res (T.ix s) v)
  received s v := {Q | ∃ b p, T.got (T.ix s) v = some (b, p) ∧ Q = ⟨b, p, T.V 1 (s - 1)⟩}
  leaders s := {x | T.leads (T.ix s) = true ∧ ∃ b p, T.got (T.ix s) 1 = some (b, p) ∧ x = (1, ⟨b, p, T.V 1 (s - 1)⟩)}

def record : Record N4 B where
  height := T.height
  final := T.final
  leaving b := {x | T.leaving b x.1 x.2.1 x.2.2 = true}
  finalizing b := {x | T.finalizing b x.1 x.2.1 x.2.2 = true}

def K (v : N4) (s : Nat) : Known B := ⟨{b | T.chains (T.ix s) v b = true}, T.root (T.ix s) v, T.just (T.ix s) v⟩
def L (v : N4) (s : Nat) : Limits B := (T.K v s).limits T.record
abbrev com (_ : Nat) : Set N4 := Set.univ
noncomputable abbrev P : Parts N4 B := goldilocks 2 2 com T.rank fun v s => (T.K v s).limits T.record
noncomputable abbrev Λ : Locks N4 B := (locks count com 2 2).within fun v s => (T.K v s).limits T.record

/-! ### What can be computed -/

instance : DecidableRel (α := B) (· < ·) := fun a b => decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

abbrev card (p : N4 → Prop) [DecidablePred p] : Nat := (Finset.univ.filter p).card
theorem ncard_eq (p : N4 → Prop) [DecidablePred p] : ({x | p x} : Set N4).ncard = card p := by
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp

def Sup (q : Nat) (v : N4) (C : B) (x : N4) : Prop :=
  (∃ X, T.sees q v x X = true ∧ C ≤ X) ∧ ∀ X Y, T.sees q v x X = true → T.sees q v x Y = true → X = Y
instance (q v C x) : Decidable (T.Sup q v C x) := by unfold Sup; infer_instance
def Twice (q : Nat) (v : N4) (x : N4) : Prop := ∃ X Y, T.sees q v x X = true ∧ T.sees q v x Y = true ∧ X ≠ Y
instance (q v x) : Decidable (T.Twice q v x) := by unfold Twice; infer_instance
abbrev hrd (q : Nat) (v : N4) : Nat := card fun x => ∃ X, T.sees q v x X = true
def Maj (q : Nat) (v : N4) (C : B) : Prop := T.hrd q v < 2 * card (T.Sup q v C)
instance (q v C) : Decidable (T.Maj q v C) := by unfold Maj; infer_instance
abbrev sc (q : Nat) (v : N4) (C : B) : Nat := card fun x => T.Twice q v x ∨ T.Sup q v C x
def Tol (q : Nat) (v : N4) (C : B) : Prop :=
  2 * card (fun x => (∃ X, T.sees q v x X = true ∧ ¬ (X ≤ C ∨ C ≤ X)) ∨ T.Twice q v x) < 4
instance (q v C) : Decidable (T.Tol q v C) := by unfold Tol; infer_instance
def Stop (n : Nat) (v : N4) (C : B) : Prop := T.chains n v C = true ∧ T.root n v ≤ C ∧
  ((∀ c, T.chains n v c = true → T.height c ≤ T.height C) ∨
    (∀ c, T.chains n v c = true → T.height c ≤ T.height C + 1) ∧ ∀ J, T.just n v = some (T.height C, J) → J ≤ C)
instance (n v C) : Decidable (T.Stop n v C) := by unfold Stop; infer_instance
def Cross (n : Nat) (v : N4) (C : B) : Prop := T.root n v ≤ C ∧ ∃ W, T.Stop n v W ∧ C ≤ W
instance (n v C) : Decidable (T.Cross n v C) := by unfold Cross; infer_instance
def Fit (n : Nat) (v : N4) (C : B) : Prop := T.Cross n v C ∨ C ≤ T.root n v
instance (n v C) : Decidable (T.Fit n v C) := by unfold Fit; infer_instance
def Child (q n : Nat) (v : N4) (H D : B) : Prop :=
  (H < D ∧ ∀ c, H < c → ¬ c < D) ∧ T.Cross n v D ∧ (T.Stop n v H → T.hrd q v < 2 * T.sc q v D)
instance (q n v H D) : Decidable (T.Child q n v H D) := by unfold Child; infer_instance
def Step (q n : Nat) (v : N4) (H D : B) : Prop := T.Child q n v H D ∧ ∀ D', T.Child q n v H D' → D' ≠ D →
  T.sc q v D' < T.sc q v D ∨ T.sc q v D' = T.sc q v D ∧ T.rank D < T.rank D'
instance (q n v H D) : Decidable (T.Step q n v H D) := by unfold Step; infer_instance
/-- What may be locked after slot `q`, with `p` the slot before; no slow locks after slot 0. -/
def Slow (slow : Bool) (p q : Nat) (v : N4) (X : B) : Prop := slow = true ∧ X ≤ T.res q v ∧ X ≤ T.res p v
instance (a p q v X) : Decidable (T.Slow a p q v X) := by unfold Slow; infer_instance
def Cand (slow : Bool) (p q : Nat) (v : N4) (X : B) : Prop := T.Slow slow p q v X ∨ T.fast q v = some X
instance (a p q v X) : Decidable (T.Cand a p q v X) := by unfold Cand; infer_instance
def Half (q : Nat) (v : N4) (X : B) : Prop := X ≤ T.res q v ∧ 4 ≤ 2 * card (T.Sup q v X)
instance (q v X) : Decidable (T.Half q v X) := by unfold Half; infer_instance

/-! What depends on one slot `q` and the next one, `n`. -/

def SRes (q n : Nat) (v : N4) : Prop := ∀ C, (C ≤ T.root n v ∨ ∃ D, C ≤ D ∧ T.root n v ≤ D ∧ T.Maj q v D) ↔ C ≤ T.res q v
instance (q n v) : Decidable (T.SRes q n v) := by unfold SRes; infer_instance
def SFast (q : Nat) (v : N4) : Prop := (∀ X, T.fast q v = some X → T.Half q v X ∧ X ≠ ⊥) ∧ (∀ X, T.Half q v X → X = ⊥ ∨ ∃ Y, T.fast q v = some Y ∧ X ≤ Y)
instance (q v) : Decidable (T.SFast q v) := by unfold SFast; infer_instance
def SGive (q : Nat) (v : N4) : Prop := ∀ X, T.give q v X ≤ X ∧ (T.Tol q v (T.give q v X)) ∧ ∀ C, C ≤ X → T.Tol q v C → C ≤ T.give q v X
instance (q v) : Decidable (T.SGive q v) := by unfold SGive; infer_instance
def SMove (q n : Nat) (v : N4) : Prop := ∀ X, T.move q v X ≤ X ∧ (T.Cross n v (T.move q v X) ∧ T.move q v X ≤ T.give q v X ∨ T.move q v X ≤ T.root n v) ∧
  ∀ C, C ≤ X → (T.Cross n v C ∧ C ≤ T.give q v X ∨ C ≤ T.root n v) → C ≤ T.move q v X
instance (q n v) : Decidable (T.SMove q n v) := by unfold SMove; infer_instance
def SWalk (q n : Nat) (v : N4) : Prop := T.start q v = T.head q v ∨ T.Step q n v (T.start q v) (T.head q v) ∨
    T.Step q n v (T.start q v) (T.mid q v) ∧ T.Step q n v (T.mid q v) (T.head q v)
instance (q n v) : Decidable (T.SWalk q n v) := by unfold SWalk; infer_instance
def SEnd (q n : Nat) (v : N4) : Prop := ∀ D, ¬ T.Child q n v (T.head q v) D
instance (q n v) : Decidable (T.SEnd q n v) := by unfold SEnd; infer_instance
def SVote (q n : Nat) (v : N4) : Prop := (T.got n v = none → T.vote n v = T.head q v) ∧
  (∀ b p, T.got n v = some (b, p) → p = T.head q v ∧ T.vote n v = b ∨ p ≠ T.head q v ∧ T.vote n v = T.head q v)
instance (q n v) : Decidable (T.SVote q n v) := by unfold SVote; infer_instance
abbrev Slot (q n : Nat) : Prop := ∀ v : N4, v ≠ 0 →
  T.SRes q n v ∧ T.SFast q v ∧ T.SGive q v ∧ T.SMove q n v ∧ T.SWalk q n v ∧ T.SEnd q n v ∧ T.SVote q n v

/-- The start of the walk. The slots are `s - 3` to `s + 1`, and `a` says how many are real. -/
def Starts (a p3 p2 p1 q n : Nat) : Prop := ∀ v : N4, v ≠ 0 →
  T.root n v ≤ T.start q v ∧ (1 ≤ a → ∀ Y, T.Cand (decide (2 ≤ a)) p2 p1 v Y → T.move q v Y ≤ T.start q v) ∧
  (T.start q v = T.root n v ∨ 1 ≤ a ∧ ∃ Y, T.move q v Y = T.start q v ∧ (T.Slow (decide (2 ≤ a)) p2 p1 v Y ∨
    T.fast p1 v = some Y)) ∧
  (2 ≤ a → ∀ Y, T.fast p1 v = some Y → ∀ M, T.Cand (decide (3 ≤ a)) p3 p2 v M → (Y ≤ T.move p1 v M ∨ T.move p1 v M ≤ Y))
instance (a p3 p2 p1 q n) : Decidable (T.Starts a p3 p2 p1 q n) := by unfold Starts; infer_instance

/-! What does not depend on two slots. -/

def F1 : Prop := ∀ v : N4, v ≠ 0 → T.vote 0 v = ⊥
instance : Decidable T.F1 := by unfold F1; infer_instance
def F2 : Prop := ∀ q ≤ T.N, ∀ v x X, T.sees q v x X = true → x ≠ 0 → X = T.vote q x
instance : Decidable T.F2 := by unfold F2; infer_instance
def F3 : Prop := ∀ q ≤ T.N, T.leads q = true → ∀ b p, T.got q 1 = some (b, p) → 1 ≤ q ∧ q < T.N ∧ p = T.head (q - 1) 1
instance : Decidable T.F3 := by unfold F3; infer_instance
def F4 : Prop := ∀ q ≤ T.N, ∀ v b, T.got q v = some b → b.2 < b.1
instance : Decidable T.F4 := by unfold F4; infer_instance
def F5 : Prop := ∀ b h, h < T.height b → 1 ≤ h → ∃ X ≤ b, T.height X = h ∧ 8 ≤ 3 * card fun v => T.leaving b v h X = true
instance : Decidable T.F5 := by unfold F5; infer_instance
def F6 : Prop := ∀ b, ∀ p ∈ T.final b, 1 ≤ p.1 ∧ p.1 < T.height b ∧ p.2 ≤ b ∧ 8 ≤ 3 * card (fun v => T.leaving b v p.1 p.2 = true) ∧
  8 ≤ 3 * card fun v => T.finalizing b v p.1 p.2 = true
instance : Decidable T.F6 := by unfold F6; infer_instance
def F7 : Prop := ∀ a b, a ≤ b → T.height a ≤ T.height b
instance : Decidable T.F7 := by unfold F7; infer_instance
def F8 : Prop := ∀ b, ∀ p ∈ T.justified b, p.2 ≤ b ∧ T.height p.2 = p.1 ∧ 8 ≤ 3 * card fun v => T.leaving b v p.1 p.2 = true
instance : Decidable T.F8 := by unfold F8; infer_instance
def F9 : Prop := ∀ q ≤ T.N, ∀ v, T.chains q v ⊥ = true ∧ (∀ b, T.chains q v b = true → ∀ a ≤ b, T.chains q v a = true) ∧
    (T.root q v = ⊥ ∨ ∃ b, T.chains q v b = true ∧ (T.final b).map Prod.snd = some (T.root q v)) ∧
    (∀ p ∈ T.just q v, ∃ b, T.chains q v b = true ∧ T.justified b = some p)
instance : Decidable T.F9 := by unfold F9; infer_instance
abbrev Fixed : Prop := T.F1 ∧ T.F2 ∧ T.F3 ∧ T.F4 ∧ T.F5 ∧ T.F6 ∧ T.F7 ∧ T.F8 ∧ T.F9

/-- Votes to leave a height were cast in an earlier slot, for a block below a lock or the root. -/
def Sig1 (q : Nat) (u : N4) (h : Nat) (X : B) : Prop := T.cast u h X < q ∧
  (X ≤ T.root (T.cast u h X) u ∨ 1 ≤ T.cast u h X ∧ X ≤ T.start (T.cast u h X - 1) u)
instance (q u h X) : Decidable (T.Sig1 q u h X) := by unfold Sig1; infer_instance
def Sig2 (q : Nat) (b : B) : Prop := ∀ u : N4, u ≠ 0 → ∀ h, h < T.height b + 1 → ∀ X, T.leaving b u h X = true → T.Sig1 q u h X
instance (q b) : Decidable (T.Sig2 q b) := by unfold Sig2; infer_instance
def Signs : Prop := ∀ q ≤ T.N, ∀ v b, T.chains q v b = true → T.Sig2 q b
instance : Decidable T.Signs := by unfold Signs; infer_instance

/-- All checks. -/
structure Checks : Prop where
  fixed : T.Fixed
  signs : T.Signs
  high : ∀ b u h X, T.leaving b u h X = true → h ≤ T.height b
  slots : ∀ q ≤ T.N, T.Slot q (min (q + 1) T.N)
  known : ∀ q ≤ T.N, ∀ v, (∀ x X, T.sees q v x X = true → T.chains (min (q + 1) T.N) v X = true) ∧
    ∀ b, T.chains q v b = true → T.chains (min (q + 1) T.N) v b = true
  starts : ∀ s ≤ T.N + 3, T.Starts (min s 3) (T.ix (s - 3)) (T.ix (s - 2)) (T.ix (s - 1)) (T.ix s) (T.ix (s + 1))
  /-- If a node saw a validator vote twice, it saw all votes of it that node 1 lists. -/
  listed : ∀ q ≤ T.N, ∀ v x X, T.sees q 1 x X = true → T.Twice q v x → T.sees q v x X = true
  ranks : ∀ a b, T.rank a = T.rank b → a = b
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a

variable {T}

theorem Checks.slot (c : T.Checks) (s : Nat) : T.Slot (T.ix s) (T.ix (s + 1)) := by
  have h := c.slots (T.ix s) (min_le_right _ _)
  have e : min (T.ix s + 1) T.N = T.ix (s + 1) := by unfold ix; omega
  rwa [e] at h

theorem Checks.starts' (c : T.Checks) (s : Nat) : T.Starts (min s 3) (T.ix (s - 3)) (T.ix (s - 2)) (T.ix (s - 1)) (T.ix s) (T.ix (s + 1)) := by
  rcases Nat.lt_or_ge s (T.N + 4) with h | h
  · exact c.starts s (by omega)
  · have := c.starts (T.N + 3) le_rfl
    rw [show T.ix (s - 3) = T.ix (T.N + 3 - 3) by unfold ix; omega, show T.ix (s - 2) = T.ix (T.N + 3 - 2) by unfold ix; omega,
      show T.ix (s - 1) = T.ix (T.N + 3 - 1) by unfold ix; omega, show T.ix s = T.ix (T.N + 3) by unfold ix; omega,
      show T.ix (s + 1) = T.ix (T.N + 3 + 1) by unfold ix; omega, show min s 3 = min (T.N + 3) 3 by omega]
    exact this

theorem Checks.voted (c : T.Checks) (s v x X) (h : T.sees (T.ix s) v x X = true) : T.chains (T.ix (s + 1)) v X = true := by
  have h' := c.known (T.ix s) (min_le_right _ _) v
  have e : min (T.ix s + 1) T.N = T.ix (s + 1) := by unfold ix; omega
  rw [e] at h'
  exact h'.1 x X h
theorem Checks.grow (c : T.Checks) (s v b) (h : T.chains (T.ix s) v b = true) : T.chains (T.ix (s + 1)) v b = true := by
  have h' := c.known (T.ix s) (min_le_right _ _) v
  have e : min (T.ix s + 1) T.N = T.ix (s + 1) := by unfold ix; omega
  rw [e] at h'
  exact h'.2 b h

theorem maj_iff {s v C} (n : Nat) : Majority count n (T.V v s) (T.V v s) C ↔ T.Maj (T.ix s) v C := by
  unfold Majority Maj hrd count
  rw [← ncard_eq, ← ncard_eq]
  exact Iff.rfl

theorem score_eq' {s v C} (n : Nat) : score count n (T.V v s) C = T.sc (T.ix s) v C := by
  unfold sc
  rw [← ncard_eq]
  exact rfl

theorem tol_iff {s v C} (n : Nat) : Tolerated count com n (T.V v s) C ↔ T.Tol (T.ix s) v C := by
  unfold Tolerated Tol count
  rw [Set.inter_univ, Set.ncard_univ, ← ncard_eq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Iff.rfl

theorem stop_iff {n v C} : C ∈ (T.L v n).stop ↔ T.Stop (T.ix n) v C := Iff.rfl
theorem cross_iff {n v C} : C ∈ (T.L v n).cross ↔ T.Cross (T.ix n) v C := Iff.rfl
theorem fit_iff {n v C} : (T.L v n).Fits C ↔ T.Fit (T.ix n) v C := Iff.rfl

noncomputable abbrev guide (T : Tab B) (s : Nat) (v : N4) : Guide B := byScore count T.rank (T.L v (s + 1)).cross (T.L v (s + 1)).stop s (T.V v s)

theorem child_iff {s v H D} : D ∈ (T.guide s v).children H ↔ T.Child (T.ix s) (T.ix (s + 1)) v H D := by
  have e : ((T.guide s v).counts D) ↔ T.hrd (T.ix s) v < 2 * T.sc (T.ix s) v D := by
    change (heard (T.V v s)).ncard < 2 * score count s (T.V v s) D ↔ _
    rw [score_eq', hrd, ← ncard_eq]; exact Iff.rfl
  exact and_congr Iff.rfl (and_congr Iff.rfl (imp_congr Iff.rfl e))

theorem step_iff {s v H D} : (T.guide s v).Step H D ↔ T.Step (T.ix s) (T.ix (s + 1)) v H D := by
  have e : ∀ X, (T.guide s v).score X = T.sc (T.ix s) v X := fun X => score_eq' s
  unfold Guide.Step Step
  simp only [child_iff, e]
  exact Iff.rfl

theorem highestUpTo_is {p : B → Prop} {X Y : B} (h : Y ≤ X ∧ p Y ∧ ∀ C ≤ X, p C → C ≤ Y) : highestUpTo p X = Y := by
  have hY : IsGreatest {C | C ≤ X ∧ p C} Y := ⟨⟨h.1, h.2.1⟩, fun C hC => h.2.2 C hC.1 hC.2⟩
  unfold highestUpTo
  rw [dite_eq_left ⟨Y, hY⟩]
  exact IsGreatest.unique (Exists.choose_spec (⟨Y, hY⟩ : ∃ C, IsGreatest {C | C ≤ X ∧ p C} C)) hY

theorem give_eq (c : T.Checks) {s v} (hv : v ≠ 0) (L : Lock B) : givingUp count com s (T.V v s) L = { L with block := T.give (T.ix s) v L.block } := by
  obtain ⟨-, -, h, -⟩ := c.slot s v hv
  exact congrArg (fun X => ({ L with block := X } : Lock B)) (highestUpTo_is ⟨(h L.block).1, (tol_iff s).2 (h L.block).2.1, fun C hC ht => (h L.block).2.2 C hC ((tol_iff s).1 ht)⟩)

theorem move_eq (c : T.Checks) {s v} (hv : v ≠ 0) (L : Lock B) : (T.Λ.moves v s (T.V v s) L).block = T.move (T.ix s) v L.block := by
  change highestUpTo (fun C => C ∈ (T.L v (s + 1)).cross ∧ C ≤ (givingUp count com s (T.V v s) L).block ∨ C ≤ (T.L v (s + 1)).root) L.block = _
  rw [give_eq c hv]
  obtain ⟨-, -, -, h, -⟩ := c.slot s v hv
  exact highestUpTo_is (h L.block)

theorem move_last {s} {v : N4} {S} (L : Lock B) : (T.Λ.moves v s S L).last = L.last := rfl

theorem view_eq (c : T.Checks) (v s) : T.run.view oneProposal v s = T.V v s := by
  refine Set.union_eq_self_of_subset_right ?_
  rintro ⟨x, X⟩ ⟨⟨Q, hQ, hx⟩, h | h⟩
  · exact h
  · have hQ : Q ∈ T.run.received (s + 1) v := hQ ▸ rfl
    obtain ⟨b, p, -, rfl⟩ := hQ
    exact c.listed _ (min_le_right _ _) v x X hx h
theorem known_eq (c : T.Checks) (v s) : T.run.knownVotes oneProposal v s = T.V v s := by
  rw [Run.knownVotes, view_eq c]; exact Set.union_self _
theorem used_eq (c : T.Checks) {v : N4} (hv : v ≠ 0) (s) : T.run.used oneProposal v s = T.V v s := by
  ext x
  change x ∈ T.run.view oneProposal v s ∧ v ≠ 0 ↔ _
  rw [view_eq c]
  exact ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩

/-! ### Locks -/

abbrev cand (T : Tab B) (j : Nat) (v : N4) (X : B) : Prop := T.Cand (decide (1 ≤ j)) (T.ix (j - 1)) (T.ix j) v X
noncomputable abbrev held (T : Tab B) (v : N4) (s : Nat) : Set (Lock B) := T.Λ.held v (T.run.notes v) (T.run.used oneProposal v) s

theorem adds {j : Nat} {H : Set (Lock B)} (h : ∀ L ∈ H, L.last = j + 1) : addsUp 2 2 j H = j + 2 := by
  classical
  unfold addsUp
  dsimp only
  split
  · rename_i hE
    have e : {e | ∃ L ∈ H, L.kind = "fast" ∧ e = L.last} = {j + 1} := by
      obtain ⟨e, L, hL, hk, he⟩ := hE
      ext x
      constructor
      · rintro ⟨M, hM, -, rfl⟩; exact h M hM
      · rintro rfl; exact ⟨L, hL, hk, (h L hL).symm⟩
    rw [e, csSup_singleton]; omega
  · omega

theorem rests_iff {v : N4} (hv : v ≠ 0) {j X} : Past.Rests (j := j) (fun i _ => T.run.notes v i) 2 X ↔ T.Slow (decide (1 ≤ j)) (T.ix (j - 1)) (T.ix j) v X := by
  have r : ∀ i, (T.run.notes v i).result = some (T.res (T.ix i) v) := fun i => ite_eq_right hv
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨R, hR, hX⟩ := h2 j le_rfl (by omega)
    obtain ⟨R', hR', hX'⟩ := h2 (j - 1) (by omega) (by omega)
    rw [r] at hR hR'
    cases hR; cases hR'
    exact ⟨by simp; omega, hX, hX'⟩
  · rintro ⟨h1, h2, h3⟩
    have h1 : 1 ≤ j := by simpa using h1
    refine ⟨by omega, fun i hi hj => ⟨_, r i, ?_⟩⟩
    rcases (by omega : i = j ∨ i = j - 1) with rfl | rfl
    · exact h2
    · exact h3

theorem half_iff {v : N4} (hv : v ≠ 0) {j X} : X ∈ HalfSupport count com j (T.run.notes v j) ↔ T.Half (T.ix j) v X := by
  have e : count j (com j) ≤ 2 * count j (support (T.V v j) (T.V v j) X) ↔ 4 ≤ 2 * card (T.Sup (T.ix j) v X) := by
    unfold count com
    rw [Set.ncard_univ, ← ncard_eq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Iff.rfl
  refine and_congr ⟨?_, fun h => ⟨_, ite_eq_right hv, h⟩⟩ e
  rintro ⟨R, hR, h⟩
  change (if v = 0 then none else some _) = _ at hR
  rw [ite_eq_right hv] at hR
  cases hR
  exact h

theorem fast_iff (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} {H : Set (Lock B)} (hH : ∀ X, T.fast (T.ix j) v = some X → ∀ M ∈ H, OneChain X M.block) :
    X ≠ ⊥ ∧ IsGreatest {X ∈ HalfSupport count com j (T.run.notes v j) | ∀ M ∈ H, OneChain X M.block} X ↔ T.fast (T.ix j) v = some X := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := c.slot j v hv
  constructor
  · intro ⟨h0, h3, h4⟩
    obtain ⟨Y, hY, hX⟩ := (h2 X ((half_iff hv).1 h3.1)).resolve_left h0
    rw [hY, le_antisymm (h4 ⟨(half_iff hv).2 (h1 Y hY).1, hH Y hY⟩) hX]
  · intro h
    refine ⟨(h1 X h).2, ⟨(half_iff hv).2 (h1 X h).1, hH X h⟩, fun Y hY => ?_⟩
    rcases h2 Y ((half_iff hv).1 hY.1) with rfl | ⟨Z, hZ, hYZ⟩
    · exact bot_le
    · rw [h] at hZ; cases hZ
      exact hYZ

/-- The fast block of a slot is on one chain with all locks that were held, after they moved. -/
theorem compat (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.fast (T.ix (j + 1)) v = some X) {M} (hM : T.cand j v M) :
    OneChain X (T.move (T.ix (j + 1)) v M) := by
  obtain ⟨-, -, -, h4⟩ := c.starts' (j + 2) v hv
  refine h4 (by omega) X h M ?_
  rw [show decide (3 ≤ min (j + 2) 3) = decide (1 ≤ j) by congr 1; apply propext; omega]
  exact hM

theorem held_cand (c : T.Checks) {v : N4} (hv : v ≠ 0) : ∀ s, ∀ L ∈ T.held v s, ∃ j, s = j + 1 ∧ L.last = j + 2 ∧ T.cand j v L.block := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    have old : ∀ M ∈ T.Λ.moved v s (T.run.used oneProposal v s) (T.held v s), M.last = s + 1 ∧
        ∃ j Y, s = j + 1 ∧ T.cand j v Y ∧ M.block = T.move (T.ix s) v Y := by
      rintro _ ⟨M, hM, rfl⟩
      obtain ⟨j, rfl, h, h'⟩ := ih M hM
      exact ⟨h, j, _, rfl, h', by rw [used_eq c hv, move_eq c hv]⟩
    rintro L ⟨hL | hL, hs⟩
    · have := (old L hL).1
      have hs : s + 2 ≤ L.last := hs
      omega
    · refine ⟨s, rfl, ?_⟩
      rcases hL with ⟨-, hr, hl⟩ | ⟨-, h0, hl, hf⟩
      · exact ⟨hl, Or.inl ((rests_iff hv).1 hr)⟩
      · refine ⟨hl.trans (adds fun M hM => (old M hM).1), Or.inr ((fast_iff c hv (fun X hX M hM => ?_)).1 ⟨h0, hf⟩)⟩
        obtain ⟨-, j, Y, rfl, h1, h2⟩ := old M hM
        rw [h2]
        exact compat c hv hX h1

theorem moved_cand (c : T.Checks) {v : N4} (hv : v ≠ 0) {s : Nat} {M : Lock B} (hM : M ∈ T.Λ.moved v s (T.run.used oneProposal v s) (T.held v s)) :
    ∃ j Y, s = j + 1 ∧ T.cand j v Y ∧ M.block = T.move (T.ix s) v Y ∧ M.last = s + 1 := by
  obtain ⟨M', hM', rfl⟩ := hM
  obtain ⟨j, rfl, h1, h2⟩ := held_cand c hv s M' hM'
  refine ⟨j, _, rfl, h2, ?_, h1⟩
  rw [used_eq c hv, move_eq c hv]

theorem slow_held {v : N4} (hv : v ≠ 0) {j X} (h : T.Slow (decide (1 ≤ j)) (T.ix (j - 1)) (T.ix j) v X) :
    (⟨"slow", X, j + 2⟩ : Lock B) ∈ T.held v (j + 1) := ⟨Or.inr (Or.inl ⟨rfl, (rests_iff hv).2 h, rfl⟩), le_rfl⟩

theorem fast_held (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.fast (T.ix j) v = some X) :
    (⟨"fast", X, j + 2⟩ : Lock B) ∈ T.held v (j + 1) := by
  have := (fast_iff c hv (H := T.Λ.moved v j (T.run.used oneProposal v j) (T.held v j)) fun X hX M hM => ?_).2 h
  · refine ⟨Or.inr (Or.inr ⟨rfl, this.1, (adds fun M hM => ?_).symm, this.2⟩), le_rfl⟩
    obtain ⟨i, Y, rfl, -, -, h3⟩ := moved_cand c hv hM
    exact h3
  · obtain ⟨i, Y, rfl, h1, h2, -⟩ := moved_cand c hv hM
    rw [h2]
    exact compat c hv hX h1

theorem start_ok (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) :
    IsGreatest (insert (T.root (T.ix (s + 1)) v) (T.P.binds T.run v s (T.V v s))) (T.start (T.ix s) v) := by
  obtain ⟨h1, h2, h3, -⟩ := c.starts' s v hv
  have mem : ∀ X, X ∈ T.P.binds T.run v s (T.V v s) ↔ ∃ L ∈ T.held v s, T.move (T.ix s) v L.block = X := by
    intro X
    constructor
    · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
      exact ⟨L, hL, (move_eq c hv _).symm⟩
    · rintro ⟨L, hL, rfl⟩
      exact ⟨_, ⟨L, hL, rfl⟩, move_eq c hv _⟩
  constructor
  · refine h3.imp id fun ⟨ha, Y, hY, h⟩ => (mem _).2 ?_
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    rcases h with h | hf
    · refine ⟨_, slow_held hv (X := Y) ?_, hY⟩
      rw [show decide (1 ≤ j) = decide (2 ≤ min (j + 1) 3) by congr 1; apply propext; omega]
      exact h
    · exact ⟨_, fast_held c hv (X := Y) hf, hY⟩
  · rintro X (rfl | hX)
    · exact h1
    · obtain ⟨L, hL, rfl⟩ := (mem X).1 hX
      obtain ⟨j, rfl, -, h⟩ := held_cand c hv s L hL
      refine h2 (by omega) _ ?_
      rw [show decide (2 ≤ min (j + 1) 3) = decide (1 ≤ j) by congr 1; apply propext; omega]
      exact h

theorem head_ok (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) : T.run.Head T.P v s (T.V v s) (T.head (T.ix s) v) := by
  obtain ⟨-, -, -, -, h, h', -⟩ := c.slot s v hv
  refine ⟨_, start_ok c hv s, ?_, Set.eq_empty_iff_forall_notMem.2 fun D hD => h' D (child_iff.1 hD)⟩
  rcases h with h | h | ⟨h1, h2⟩
  · rw [h]
  · exact .single (step_iff.2 h)
  · exact .tail (.single (step_iff.2 h1)) (step_iff.2 h2)

/-! ### The rules -/

theorem follows (c : T.Checks) : T.run.Follows T.P where
  tree := c.tree
  start v hv := c.fixed.1 v hv
  genuine v s d x X h := by
    refine ⟨?_, fun hx => c.fixed.2.1 _ (min_le_right _ _) v x X h hx⟩
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl hx
  keeps _ _ _ _ _ _ := subset_rfl
  joined _ := subset_rfl
  results s v hv C := by
    obtain ⟨h, -⟩ := c.slot s v hv
    refine ((or_congr Iff.rfl (exists_congr fun D => and_congr Iff.rfl (and_congr Iff.rfl (maj_iff s)))).trans (h C)).trans ?_
    exact ⟨fun h => ⟨_, ite_eq_right hv, h⟩, fun ⟨R, hR, h⟩ => by
      change (if v = 0 then none else some _) = _ at hR
      rw [ite_eq_right hv] at hR; cases hR; exact h⟩
  asleep s v hv := ite_eq_left (not_not.1 hv)
  onParent := by
    rintro s v _ ⟨b, p, h, rfl⟩
    exact c.fixed.2.2.2.1 _ (min_le_right _ _) v _ h
  votes s v hv := by
    refine ⟨T.head (T.ix s) v, by rw [show T.P.ballot = oneProposal from rfl, view_eq c]; exact head_ok c hv s, ?_⟩
    obtain ⟨-, -, -, -, -, -, h, h'⟩ := c.slot s v hv
    change (∃ Q, T.run.received (s + 1) v = {Q} ∧ Q.parent = _ ∧ _) ∨ _
    rcases hg : T.got (T.ix (s + 1)) v with _ | ⟨b, p⟩
    · refine Or.inr ⟨fun Q hQ => ?_, h hg⟩
      obtain ⟨b, p, h1, -⟩ := hQ.superset (Set.mem_singleton Q)
      rw [hg] at h1; cases h1
    · replace h := h' b p hg
      have e : T.run.received (s + 1) v = {⟨b, p, T.V 1 s⟩} := by
        ext Q
        constructor
        · rintro ⟨b', p', h', rfl⟩; rw [hg] at h'; cases h'; rfl
        · rintro rfl; exact ⟨b, p, hg, rfl⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨_, e, h1, h2⟩
      · exact Or.inr ⟨fun Q hQ => by rw [← Set.singleton_injective (e.symm.trans hQ)]; exact h1, h2⟩
  proposes := by
    rintro s p Q ⟨hl, b, q, h, e⟩
    cases e
    obtain ⟨h1, h3, h2⟩ := c.fixed.2.2.1 _ (min_le_right _ _) hl b q h
    refine ⟨by change (1 : N4) ≠ 0; decide, rfl, _, head_ok c (by decide) s, ?_⟩
    change q = _
    rw [h2, show T.ix (s + 1) - 1 = T.ix s by unfold ix at *; omega]

theorem two (q : N4 → Prop) [DecidablePred q] (X : B) (h : 8 ≤ 3 * card q) : twoThirds N4 B X {x | q x} := by
  unfold twoThirds
  rw [ncard_eq]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h

theorem finality (c : T.Checks) : T.record.Rules (twoThirds N4 B) where
  tree := c.tree
  leave b h h1 h2 := by
    obtain ⟨X, hX, hh, hq⟩ := c.fixed.2.2.2.2.1 b h h2 h1
    exact ⟨X, hX, hh, two (fun v => T.leaving b v h X = true) X hq⟩
  finalize b h X hX := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := c.fixed.2.2.2.2.2.1 b (h, X) hX
    exact ⟨h1, h2, h3, two (fun v => T.leaving b v h X = true) X h4, two (fun v => T.finalizing b v h X = true) X h5⟩

theorem tied (c : T.Checks) : Tied T.record T.justified T.K T.P T.run {v | v ≠ 0} where
  grows := c.fixed.2.2.2.2.2.2.1
  justifies b h J hJ := by
    obtain ⟨h1, h2, h3⟩ := c.fixed.2.2.2.2.2.2.2.1 b (h, J) hJ
    exact ⟨h1, h2, two (fun v => T.leaving b v h J = true) J h3⟩
  knows := {
    finite := fun _ _ => Set.toFinite _
    below := fun v s b hb a ha => (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.1 b hb a ha
    voted := fun v s x X hX => c.voted s v x X (by have := hX; rw [show T.P.ballot = oneProposal from rfl, known_eq c] at this; exact this) }
  genesis v s := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).1
  keeps v s s' h := by
    induction s', h using Nat.le_induction with
    | base => exact subset_rfl
    | succ s' _ ih => exact ih.trans fun b hb => c.grow s' v b hb
  root v s := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.2.1.imp id fun ⟨b, hb, h⟩ => by
    obtain ⟨⟨e, X⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b, hb, e, h1.trans (congrArg (fun Y => some (e, Y)) h2)⟩
  pair v s p hp := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.2.2 p hp
  signed v s b hb h X u hu hX := by
    obtain ⟨h1, h2⟩ := c.signs _ (min_le_right _ _) v b hb u hu h (Nat.lt_succ_of_le (c.high b u h X hX)) X hX
    have lt : T.cast u h X < s := by omega
    have e : T.ix (T.cast u h X) = T.cast u h X := min_eq_left (by omega)
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact ⟨_, lt, Or.inr (by change X ≤ T.root (T.ix _) u; rw [e]; exact h2)⟩
    · obtain ⟨j, hj⟩ : ∃ j, T.cast u h X = j + 1 := ⟨T.cast u h X - 1, by omega⟩
      rw [hj] at h3 e
      have ej : T.ix j = j := min_eq_left (by have := e ▸ min_le_right (j + 1) T.N; omega)
      rcases (start_ok c hu j).1 with h | ⟨_, ⟨L, hL, rfl⟩, h⟩
      · refine ⟨_, lt, Or.inr (h3.trans ?_)⟩
        rw [Nat.add_sub_cancel, ← ej, h, hj]
        exact le_rfl
      · -- the lock that bound its vote in the slot of the cast was held in the slot before
        refine ⟨j, by omega, Or.inl ⟨L.block, ⟨L, hL, rfl⟩, h3.trans ?_⟩⟩
        rw [Nat.add_sub_cancel, ← ej, ← h]
        exact highestUpTo_le _ _

theorem runs (c : T.Checks) : Runs 2 2 com T.rank T.run T.record T.justified T.K {v | v ≠ 0} where
  ranks a b h := c.ranks a b h
  chain := follows c
  finality := finality c
  tied := tied c
  enough := by
    have e : ({v : N4 | v ≠ 0}ᶜ : Set N4) = {0} := by ext x; simp
    rw [e, Set.ncard_singleton]; simp

theorem few : FewOthers com T.run := fun s => by
  change 2 * ({0} : Set N4).ncard < (Set.univ : Set N4).ncard
  rw [Set.ncard_singleton, Set.ncard_univ]; simp

/-- What makes a slot good. -/
def GoodAt (q n : Nat) : Prop := (∀ v : N4, v ≠ 0 → ∀ x : N4, x ≠ 0 → T.sees q v x (T.vote q x) = true) ∧
  (∀ v : N4, v ≠ 0 → ∀ w : N4, w ≠ 0 → ∀ x X, T.sees q v x X = true → T.sees q w x X = true) ∧
  (T.leads n = true → ∀ v : N4, v ≠ 0 → T.got n v = T.got n 1)
instance (q n) : Decidable (T.GoodAt q n) := by unfold GoodAt; infer_instance

theorem good {s : Nat} (h : T.GoodAt (T.ix s) (T.ix (s + 1))) : T.run.Good T.P.size s where
  arrive x hx v hv := h.1 v hv x hx
  relay v hv w hw _ _ _ x X hx := Or.inl (h.2.1 v hv w hw x X hx)
  proposal := by
    rintro _ ⟨hl, b, p, hg, rfl⟩ v hv
    exact ⟨b, p, (h.2.2 hl v hv).trans hg, rfl⟩
  majority := by
    change ({0} : Set N4).ncard < {v : N4 | v ≠ 0}.ncard
    rw [Set.ncard_singleton, ncard_eq]; decide

theorem locks_le (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) : ∀ X ∈ T.run.locks T.P v (s + 1), X ≤ T.start (T.ix s) v := by
  intro X hX
  change X ∈ T.P.binds T.run v s (T.run.used oneProposal v s) at hX
  rw [used_eq c hv] at hX
  exact (start_ok c hv s).2 (Or.inr hX)

/-- What a node confirms: what its result extends, if its locks lie below. -/
theorem confirms (c : T.Checks) {v : N4} (hv : v ≠ 0) {s : Nat} {C : B} (h : C ≤ T.res (T.ix s) v) (h' : T.start (T.ix s) v ≤ C) :
    T.run.Confirms T.P v s C :=
  ⟨⟨_, ite_eq_right hv, h⟩, fun X hX => Or.inr ((locks_le c hv s X hX).trans h')⟩

end Tab

/-! ## The first run

An outage of slot 5 after five good slots. All vote for `a`, then for `b`, which finalizes `a`. In the
outage validators 1 and 2 vote for `d`, and 3 for `e`; validator 0 votes for both, twice. -/

namespace First

inductive Blk | g | a | b | d | e
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, b, d, e}, fun x => by cases x <;> decide⟩

abbrev le : Blk → Blk → Prop
  | g, _ => True
  | a, y => y ≠ g
  | b, y => y = b ∨ y = d ∨ y = e
  | x, y => x = y

instance : DecidableRel le := fun x y => by cases x <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y))
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

def vote (s : Nat) (v : N4) : Blk := match s with
  | 0 => g | 1 => a | 2 => a | 3 => b | 4 => b
  | 5 => if v = 3 then e else d
  | 6 => if v = 3 then e else d
  | _ => d

/-- Giving up. -/
def give (s : Nat) (v : N4) (X : Blk) : Blk := match s with
  | 0 => X | 1 => X | 2 => X | 3 => X | 4 => X
  | 5 => if v = 3 then (if X = d then b else X) else if X = e then b else X
  | 6 => if X = d ∨ X = e then b else X
  | _ => if X = e then b else X

/-- The highest block up to `X` that is known in the next slot. -/
def cap (s : Nat) (X : Blk) : Blk := match s with
  | 0 => g
  | 1 => if X = g then g else a
  | 2 => if X = g then g else a
  | 3 => if X = d ∨ X = e then b else X
  | 4 => if X = d ∨ X = e then b else X
  | _ => X

def tab : Tab Blk where
  N := 8
  vote := vote
  sees s v x X := match s with
    | 5 => if v = 1 then (x = 1 ∨ x = 2) ∧ X = d else if v = 3 then x = 3 ∧ X = e ∨ x = 0 ∧ (X = d ∨ X = e) else x ≠ 0 ∧ X = vote 5 x
    | 6 => x ≠ 0 ∧ X = vote 6 x ∨ x = 0 ∧ (X = d ∨ X = e)
    | s => x ≠ 0 ∧ X = vote s x
  res s v := match s with
    | 0 => g | 1 => a | 2 => a | 3 => b | 4 => b
    | 5 => if v = 3 then a else d
    | 6 => b
    | _ => d
  fast s v := match s with
    | 0 => none | 1 => some a | 2 => some a | 3 => some b | 4 => some b
    | 5 => if v = 3 then none else some d
    | 6 => some b
    | _ => some d
  root s v := if 4 ≤ s ∧ v ≠ 2 then a else g
  chains s _ X := match X with
    | g => true | a => 2 ≤ s | b => 4 ≤ s | _ => 6 ≤ s
  just s _ := if 4 ≤ s then some (2, a) else none
  got s v := match s with
    | 1 => some (a, g)
    | 3 => some (b, a)
    | 5 => if v = 3 then some (e, b) else some (d, b)
    | _ => none
  leads s := s = 1 ∨ s = 3
  give := give
  move s v X := cap s (give s v X)
  start s v := match s with
    | 0 => g | 1 => g | 2 => a | 3 => a | 4 => b | 5 => b
    | 6 => if v = 3 then a else b
    | 7 => b
    | _ => d
  mid _ _ := b
  head s v := match s with
    | 0 => g | 1 => a | 2 => a | 3 => b | 4 => b
    | 5 => if v = 3 then e else d
    | _ => d
  height X := match X with | g => 1 | a => 2 | _ => 3
  final X := if b ≤ X then some (2, a) else none
  justified X := match X with | g => none | a => some (1, g) | _ => some (2, a)
  leaving b' u h X := u ≠ 0 ∧ (a ≤ b' ∧ h = 1 ∧ X = g ∨ b ≤ b' ∧ h = 2 ∧ X = a)
  finalizing b' u h X := u ≠ 0 ∧ b ≤ b' ∧ h = 2 ∧ X = a
  cast _ h _ := if h = 1 then 0 else 3
  rank X := match X with | g => 0 | a => 1 | b => 2 | d => 3 | e => 4

theorem checks : tab.Checks where
  fixed := by decide +kernel
  signs := by decide +kernel
  high := by
    intro x u h X hh
    simp only [tab, decide_eq_true_eq] at hh ⊢
    revert hh; cases x <;> rintro ⟨-, ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩⟩ <;> revert h1 <;> decide
  slots := by decide +kernel
  known := by decide +kernel
  starts := by decide +kernel
  listed := by decide +kernel
  ranks := by decide
  tree := by decide

theorem offend : 3 * {v | tab.record.Offends v}.ncard < Nat.card N4 := by
  have h : {v | tab.record.Offends v} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro v ⟨x, y, h, X, X', hne, h1, h2⟩
    have h1 : tab.finalizing x v h X = true := h1
    have h2 : tab.leaving y v h X' = true := h2
    simp only [tab, decide_eq_true_eq] at h1 h2
    grind
  rw [h, Set.ncard_empty]; simp
end First

/-! ## The second run

In slots 1 to 3 the network is split. Validators 1 and 2 vote for `a`, and 3 for `b`; validator 0
votes for both, but shows each side one vote. Then a chain with block `c` arrives everywhere: it
carries the votes of 0, 1 and 2 that justify and finalize `a`. So `b` is ruled out. -/

namespace Second

inductive Blk | g | a | b | c
  deriving DecidableEq
open Blk
instance : Fintype Blk := ⟨{g, a, b, c}, fun x => by cases x <;> decide⟩

abbrev le : Blk → Blk → Prop
  | g, _ => True
  | a, y => y = a ∨ y = c
  | x, y => x = y

instance : DecidableRel le := fun x y => by cases x <;> unfold le <;> infer_instance
instance : PartialOrder Blk where
  le := le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableRel (α := Blk) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (le x y))
instance : OrderBot Blk where
  bot := g
  bot_le := by decide

/-- Slots 1 to 3. -/
abbrev split (s : Nat) : Bool := 1 ≤ s ∧ s ≤ 3
def side (v : N4) : Blk := if v = 3 then b else a

def vote (s : Nat) (v : N4) : Blk := if s = 0 then g else if split s then side v else c

def give (s : Nat) (v : N4) (X : Blk) : Blk :=
  if s = 0 then X else if split s then (if v = 3 then (if X = b then b else g) else if X = b then g else X) else if X = b then g else X

def cap (s : Nat) (v : N4) (X : Blk) : Blk := match s with
  | 0 => g
  | 1 => if v = 3 then (if X = b then b else g) else if X = c then a else if X = b then g else X
  | 2 => if v = 3 then (if X = b then b else g) else if X = c then a else if X = b then g else X
  | _ => if X = b then g else X

def tab : Tab Blk where
  N := 5
  vote := vote
  sees s v x X := if split s then (if v = 3 then (x = 0 ∨ x = 3) ∧ X = b else x ≠ 3 ∧ X = a) else x ≠ 0 ∧ X = vote s x
  res s v := vote s v
  fast s v := if s = 0 then none else some (vote s v)
  root s v := if 5 ≤ s ∨ s = 4 ∧ v ≠ 3 then a else g
  chains s v X := match s with
    | 0 => X = g | 1 => X = g
    | 2 => X = g ∨ X = side v | 3 => X = g ∨ X = side v
    | _ => true
  just s _ := match s with
    | 0 => none | 1 => none | 2 => some (1, g) | 3 => some (1, g)
    | _ => some (2, a)
  got s v := match s with
    | 1 => some (side v, g)
    | 4 => some (c, a)
    | _ => none
  leads s := s = 4
  give := give
  move s v X := cap s v (give s v X)
  start s v := match s with
    | 0 => g | 1 => g
    | 2 => side v
    | 3 => if v = 3 then g else a
    | 4 => a
    | _ => c
  mid _ _ := a
  head s v := match s with
    | 0 => g | 1 => side v | 2 => side v | 3 => a
    | _ => c
  height X := match X with | g => 1 | a => 2 | b => 2 | c => 3
  final X := if X = c then some (2, a) else none
  justified X := match X with | g => none | c => some (2, a) | _ => some (1, g)
  leaving b' u h X := u ≠ 0 ∧ b' ≠ g ∧ h = 1 ∧ X = g ∨ u ≠ 3 ∧ b' = c ∧ h = 2 ∧ X = a
  finalizing b' u h X := u ≠ 3 ∧ b' = c ∧ h = 2 ∧ X = a
  cast _ h _ := if h = 1 then 0 else 3
  rank X := match X with | g => 0 | a => 1 | b => 2 | c => 3

theorem checks : tab.Checks where
  fixed := by decide +kernel
  signs := by decide +kernel
  high := by
    intro x u h X hh
    simp only [tab, decide_eq_true_eq] at hh ⊢
    revert hh; cases x <;> rintro (⟨-, h1, rfl, -⟩ | ⟨-, h1, rfl, -⟩) <;> revert h1 <;> decide
  slots := by decide +kernel
  known := by decide +kernel
  starts := by decide +kernel
  listed := by decide +kernel
  ranks := by decide
  tree := by decide

theorem offend : 3 * {v | tab.record.Offends v}.ncard < Nat.card N4 := by
  have h : {v | tab.record.Offends v} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro v ⟨x, y, h, X, X', hne, h1, h2⟩
    have h1 : tab.finalizing x v h X = true := h1
    have h2 : tab.leaving y v h X' = true := h2
    simp only [tab, decide_eq_true_eq] at h1 h2
    grind
  rw [h, Set.ncard_empty]; simp
end Second
open Tab

theorem allAct : AllAct := by
  let T := First.tab
  have c : T.Checks := First.checks
  have good : ∀ s, s ≠ 5 → T.run.Good T.P.size s := by
    intro s hs
    refine Tab.good ?_
    have h : ∀ q ≤ T.N, q ≠ 5 → T.GoodAt q (min (q + 1) T.N) := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change min s 8 ≠ 5; omega)
    rwa [show min (T.ix s + 1) T.N = T.ix (s + 1) by change min (min s 8 + 1) 8 = min (s + 1) 8; omega] at this
  refine ⟨N4, First.Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, T.rank, T.run, T.record, T.justified, T.K, {v | v ≠ 0},
    runs c, fun _ => Set.toFinite _, few, First.offend, ?_, ⟨1, 4, .b, (by decide +kernel : T.chains 4 1 .b = true), 2, .a, by decide, by decide +kernel⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨4, 6, 0, ⟨fun i hi => good i (by omega), (good 4 (by omega)).toOnTime, by omega, le_rfl, fun _ _ _ v hv _ _ _ => hv⟩, fun i hi => good i (by omega), by omega,
      1, ⟨.a, .g, T.V 1 0⟩, ⟨?_, ?_⟩, 1, (by decide : (1 : N4) ≠ 0), by decide, ?_⟩
    · ext x
      constructor
      · rintro ⟨-, b, p, h, rfl⟩
        have h : some (First.Blk.a, First.Blk.g) = some (b, p) := h
        cases h; rfl
      · rintro rfl; exact ⟨by decide +kernel, .a, .g, rfl, rfl⟩
    · rintro v - Q ⟨b, p, h, rfl⟩
      have h : some (First.Blk.a, First.Blk.g) = some (b, p) := h
      cases h; rfl
    · exact Tab.confirms c (by decide) (by decide +kernel) (by decide +kernel)
  · refine ⟨4, 1, (by decide : (1 : N4) ≠ 0), 2, (by decide : (2 : N4) ≠ 0), fun h => ?_⟩
    have h : T.root 4 1 = T.root 4 2 := congrArg Limits.root h
    exact absurd h (by decide +kernel)
  · refine ⟨5, 3, (by decide : (3 : N4) ≠ 0), rfl, by decide +kernel, fun h => ?_⟩
    exact absurd ((maj_iff 5).1 h) (by decide +kernel)
  · refine ⟨6, 1, (by decide : (1 : N4) ≠ 0), _, fast_held c (j := 5) (X := .d) (by decide) (by decide +kernel), rfl, ?_⟩
    change (givingUp count com 6 (T.run.used oneProposal 1 6) ⟨"fast", First.Blk.d, 7⟩).block ≠ .d
    rw [used_eq c (by decide), give_eq c (by decide)]
    decide +kernel
  · refine ⟨5, 3, (by decide : (3 : N4) ≠ 0), .e, ?_, by decide +kernel, fun h => ?_, fun h => ?_, by decide +kernel⟩
    · rw [show T.P.ballot = oneProposal from rfl, view_eq c]
      exact head_ok c (by decide) 5
    · rw [show T.P.ballot = oneProposal from rfl, view_eq c] at h
      exact absurd ((maj_iff 5).1 h) (by decide +kernel)
    · exact absurd (locks_le c (by decide) 5 _ h) (by decide +kernel)

theorem limitsAct : LimitsAct := by
  let T := Second.tab
  have c : T.Checks := Second.checks
  refine ⟨N4, Second.Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, T.rank, T.run, T.record, T.justified, T.K, {v | v ≠ 0},
    runs c, few, Second.offend, 3, 3, (by decide : (3 : N4) ≠ 0), ⟨.c, (by decide +kernel : T.chains 4 3 .c = true), 2, .a, by decide, by decide +kernel⟩,
    ⟨1, (by decide : (1 : N4) ≠ 0), fun h => ?_⟩, ⟨_, fast_held c (j := 2) (X := .b) (by decide) (by decide +kernel), ?_, ?_⟩,
    ⟨.a, ?_, by decide +kernel, fun h => ?_, fun h => ?_, by decide +kernel⟩, .c, by decide, fun s hs => ⟨Tab.good ?_, fun w hw => ?_⟩⟩
  · have h : T.root 4 3 = T.root 4 1 := congrArg Limits.root h
    exact absurd h (by decide +kernel)
  · change givingUp count com 3 (T.run.used oneProposal 3 3) (⟨"fast", Second.Blk.b, 4⟩ : Lock Second.Blk) = _
    rw [used_eq c (by decide), give_eq c (by decide)]
    exact congrArg (fun X => (⟨"fast", X, 4⟩ : Lock Second.Blk)) (by decide +kernel : T.give (T.ix 3) 3 .b = .b)
  · change (T.Λ.moves 3 3 (T.run.used oneProposal 3 3) ⟨"fast", Second.Blk.b, 4⟩).block ≠ .b
    rw [used_eq c (by decide), move_eq c (by decide)]
    decide +kernel
  · rw [show T.P.ballot = oneProposal from rfl, view_eq c]
    exact head_ok c (by decide) 3
  · rw [show T.P.ballot = oneProposal from rfl, view_eq c] at h
    exact absurd ((maj_iff 3).1 h) (by decide +kernel)
  · exact absurd (locks_le c (by decide) 3 _ h) (by decide +kernel)
  · have h : ∀ q ≤ T.N, 4 ≤ q → T.GoodAt q (min (q + 1) T.N) := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change 4 ≤ min s 5; omega)
    rwa [show min (T.ix s + 1) T.N = T.ix (s + 1) by change min (min s 5 + 1) 5 = min (s + 1) 5; omega] at this
  · have h : ∀ q ≤ T.N, 4 ≤ q → ∀ v : N4, Second.Blk.c ≤ T.res q v ∧ T.start q v ≤ .c := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change 4 ≤ min s 5; omega) w
    exact Tab.confirms c hw this.1 this.2

end Consensus.Layers.Today
end
