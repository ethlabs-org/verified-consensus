module
public import ConsensusLeanTest.Layers.Check.Move
public import ConsensusLeanTest.Layers.Combined.TodayObligations
public import ConsensusLeanTest.Layers.Check.Framed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

@[expose] public section

/-! # Example runs of today's Goldilocks on paper

Not part of the design and not measured. A run with four validators is given by finite tables, and
`Tab.runs` turns checks that Lean can compute into the rules. Validator 0 is faulty, the others are
always awake. All tables are constant from slot `N` on.

What a node knows changes twice in a slot, so there are two rows for it: row `2 * s` is for the
first two delays of slot `s`, and row `2 * s + 1` for the last two. A node uses the votes of slot
`q` with the blocks of row `2 * q + 1`, votes in row `2 * q + 2` and counts in row `2 * q + 3`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.constructorNameAsVariable false

namespace Consensus.Layers.Today
open Chain Finality Framed Relation

abbrev N4 := Fin 4

/-- The tables. The first number is a slot, or a row in `root`, `chains` and `just`. -/
structure Tab (B : Type) where
  N : Nat
  vote : Nat → N4 → B
  sees : Nat → N4 → N4 → B → Bool
  res : Nat → N4 → Option B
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
  /-- Where the limits move a lock when the node counts the slot. -/
  trim : Nat → N4 → B → B
  start : Nat → N4 → B
  mid : Nat → N4 → B
  head : Nat → N4 → B
  height : B → Nat
  final : B → Option (Nat × B)
  justified : B → Option (Nat × B)
  leaving : B → N4 → Nat → B → Bool
  finalizing : B → N4 → Nat → B → Bool
  /-- The slot, 2 delays into which a vote to leave a height was cast. -/
  cast : N4 → Nat → B → Nat
  rank : B → Nat

namespace Tab
variable {B : Type} [PartialOrder B] [OrderBot B] [Fintype B] [DecidableEq B] [DecidableRel (α := B) (· ≤ ·)] (T : Tab B)

abbrev ix (s : Nat) : Nat := min s T.N
/-- The row, capped. -/
abbrev jx (h : Nat) : Nat := min h (2 * T.N + 1)
noncomputable abbrev count (_ : Nat) (A : Set N4) : Nat := A.ncard
def V (v : N4) (s : Nat) : Votes N4 B := {x | T.sees (T.ix s) v x.1 x.2 = true}

def run : Run N4 B where
  voters _ := {v | v ≠ 0}
  others _ := {0}
  up _ _ := {v | v ≠ 0}
  vote s v := T.vote (T.ix s) v
  seen v s _ := T.V v s
  has v t := {b | T.chains (T.jx (t / 2)) v b = true}
  root v t := T.root (T.jx (t / 2)) v
  early _ := ∅
  result v s := if v = 0 then none else T.res (T.ix s) v
  received s v := {Q | ∃ b p, T.got (T.ix s) v = some (b, p) ∧ Q = ⟨b, p, full (T.V 1 (s - 1)) (4 * (s - 1) + 4)⟩}
  leaders s := {x | T.leads (T.ix s) = true ∧ ∃ b p, T.got (T.ix s) 1 = some (b, p) ∧ x = (1, ⟨b, p, full (T.V 1 (s - 1)) (4 * (s - 1) + 4)⟩)}

def record : Record N4 B where
  height := T.height
  final := T.final
  leaving b := {x | T.leaving b x.1 x.2.1 x.2.2 = true}
  finalizing b := {x | T.finalizing b x.1 x.2.1 x.2.2 = true}

def K (v : N4) (t : Nat) : Known B := ⟨{b | T.chains (T.jx (t / 2)) v b = true}, T.root (T.jx (t / 2)) v, T.just (T.jx (t / 2)) v⟩
def L (v : N4) (t : Nat) : Limits B := (T.K v t).limits T.record
abbrev com (_ : Nat) : Set N4 := Set.univ
noncomputable abbrev P : Parts N4 B := goldilocks 2 2 com T.rank (fun v t => (T.K v t).limits T.record) T.run.domain
noncomputable abbrev Λ : Locks N4 B := (locks count com 2 2).within fun v t => (T.K v t).limits T.record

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
/-- What a voter looks at: `n` is the row of the vote. -/
def Dom (q n : Nat) (v : N4) (C : B) : Prop := T.chains n v C = true ∧ (T.chains (2 * q + 1) v C = true ∨
  ∃ b p, T.got (min (q + 1) T.N) v = some (b, p) ∧ C ≤ b)
instance (q n v C) : Decidable (T.Dom q n v C) := by unfold Dom; infer_instance
def VStop (q n : Nat) (v : N4) (C : B) : Prop := T.Stop n v C ∧ ((∃ W, T.Stop n v W ∧ T.Dom q n v W) → T.Dom q n v C)
instance (q n v C) : Decidable (T.VStop q n v C) := by unfold VStop; infer_instance
def VCross (q n : Nat) (v : N4) (C : B) : Prop := T.root n v ≤ C ∧ ∃ W, T.VStop q n v W ∧ C ≤ W
instance (q n v C) : Decidable (T.VCross q n v C) := by unfold VCross; infer_instance
/-- With `d`, a voter's children. Without, a proposer's. -/
def Child (d : Bool) (q n : Nat) (v : N4) (H D : B) : Prop :=
  (H < D ∧ ∀ c, H < c → ¬ c < D) ∧ (if d then T.VCross q n v D else T.Cross n v D) ∧ ((if d then T.VStop q n v H else T.Stop n v H) → T.hrd q v < 2 * T.sc q v D)
instance (d q n v H D) : Decidable (T.Child d q n v H D) := by unfold Child; cases d <;> infer_instance
def Step (d : Bool) (q n : Nat) (v : N4) (H D : B) : Prop := T.Child d q n v H D ∧ ∀ D', T.Child d q n v H D' → D' ≠ D →
  T.sc q v D' < T.sc q v D ∨ T.sc q v D' = T.sc q v D ∧ T.rank D < T.rank D'
instance (d q n v H D) : Decidable (T.Step d q n v H D) := by unfold Step; infer_instance
/-- The slot has a result, and it extends `X`. -/
def Res (q : Nat) (v : N4) (X : B) : Prop := ∃ R, T.res q v = some R ∧ X ≤ R
instance (q v X) : Decidable (T.Res q v X) := by unfold Res; infer_instance
/-- What may be locked after slot `q`, with `p` the slot before; no slow locks after slot 0. -/
def Slow (slow : Bool) (p q : Nat) (v : N4) (X : B) : Prop := slow = true ∧ T.Res q v X ∧ T.Res p v X
instance (a p q v X) : Decidable (T.Slow a p q v X) := by unfold Slow; infer_instance
def Cand (slow : Bool) (p q : Nat) (v : N4) (X : B) : Prop := T.Slow slow p q v X ∨ T.fast q v = some X
instance (a p q v X) : Decidable (T.Cand a p q v X) := by unfold Cand; infer_instance
def Half (q : Nat) (v : N4) (X : B) : Prop := T.Res q v X ∧ 4 ≤ 2 * card (T.Sup q v X)
instance (q v X) : Decidable (T.Half q v X) := by unfold Half; infer_instance

/-! What depends on one slot `q` and the next one, `n`. The limits are those of a row. -/

def SRes (q n : Nat) (v : N4) : Prop := ∀ C, (∃ D, C ≤ D ∧ T.root n v ≤ D ∧ T.Maj q v D) ↔ T.Res q v C
instance (q n v) : Decidable (T.SRes q n v) := by unfold SRes; infer_instance
def SFast (q : Nat) (v : N4) : Prop := (∀ X, T.fast q v = some X → T.Half q v X ∧ X ≠ ⊥) ∧ (∀ X, T.Half q v X → X = ⊥ ∨ ∃ Y, T.fast q v = some Y ∧ X ≤ Y)
instance (q v) : Decidable (T.SFast q v) := by unfold SFast; infer_instance
def SGive (q : Nat) (v : N4) : Prop := ∀ X, T.give q v X ≤ X ∧ (T.Tol q v (T.give q v X)) ∧ ∀ C, C ≤ X → T.Tol q v C → C ≤ T.give q v X
instance (q v) : Decidable (T.SGive q v) := by unfold SGive; infer_instance
def SMove (q n : Nat) (v : N4) : Prop := ∀ X, T.move q v X ≤ X ∧ (T.Cross n v (T.move q v X) ∧ T.move q v X ≤ T.give q v X ∨ T.move q v X ≤ T.root n v) ∧
  ∀ C, C ≤ X → (T.Cross n v C ∧ C ≤ T.give q v X ∨ C ≤ T.root n v) → C ≤ T.move q v X
instance (q n v) : Decidable (T.SMove q n v) := by unfold SMove; infer_instance
def STrim (q n : Nat) (v : N4) : Prop := ∀ X, T.trim q v X ≤ X ∧ (T.Cross n v (T.trim q v X) ∧ T.trim q v X ≤ X ∨ T.trim q v X ≤ T.root n v) ∧
  ∀ C, C ≤ X → (T.Cross n v C ∧ C ≤ X ∨ C ≤ T.root n v) → C ≤ T.trim q v X
instance (q n v) : Decidable (T.STrim q n v) := by unfold STrim; infer_instance
def SWalk (q n : Nat) (v : N4) : Prop := ∀ d, T.start q v = T.head q v ∨ T.Step d q n v (T.start q v) (T.head q v) ∨
    T.Step d q n v (T.start q v) (T.mid q v) ∧ T.Step d q n v (T.mid q v) (T.head q v)
instance (q n v) : Decidable (T.SWalk q n v) := by unfold SWalk; infer_instance
def SEnd (q n : Nat) (v : N4) : Prop := ∀ d, ∀ D, ¬ T.Child d q n v (T.head q v) D
instance (q n v) : Decidable (T.SEnd q n v) := by unfold SEnd; infer_instance
def SVote (q n m : Nat) (v : N4) : Prop := (T.got n v = none → T.vote n v = T.head q v) ∧
  (∀ b p, T.got n v = some (b, p) → p = T.head q v ∧ T.VCross q m v b ∧ T.vote n v = b ∨ p ≠ T.head q v ∧ T.vote n v = T.head q v)
instance (q n m v) : Decidable (T.SVote q n m v) := by unfold SVote; infer_instance
/-- With `m` the row of the vote and `c` that of the count. -/
abbrev Slot (q n m c : Nat) : Prop := ∀ v : N4, v ≠ 0 →
  T.SRes q c v ∧ T.SFast q v ∧ T.SGive q v ∧ T.SMove q m v ∧ T.SWalk q m v ∧ T.SEnd q m v ∧ T.SVote q n m v ∧ T.STrim q c v

/-- The start of the walk. A lock of slot `p1` is trimmed when it is written. The slots are `s - 3`
to `s`, `a` says how many are real, and `n` is the row of the vote. -/
def Starts (a p3 p2 p1 q n : Nat) : Prop := ∀ v : N4, v ≠ 0 →
  T.root n v ≤ T.start q v ∧ (1 ≤ a → ∀ Y, T.Cand (decide (2 ≤ a)) p2 p1 v Y → T.move q v (T.trim p1 v Y) ≤ T.start q v) ∧
  (T.start q v = T.root n v ∨ 1 ≤ a ∧ ∃ Y, T.move q v (T.trim p1 v Y) = T.start q v ∧ (T.Slow (decide (2 ≤ a)) p2 p1 v Y ∨
    T.fast p1 v = some Y)) ∧
  (2 ≤ a → ∀ Y, T.fast p1 v = some Y → ∀ M, T.Cand (decide (3 ≤ a)) p3 p2 v M → (Y ≤ T.trim p1 v (T.move p1 v (T.trim p2 v M)) ∨ T.trim p1 v (T.move p1 v (T.trim p2 v M)) ≤ Y))
instance (a p3 p2 p1 q n) : Decidable (T.Starts a p3 p2 p1 q n) := by unfold Starts; infer_instance

/-! What does not depend on two slots. -/

def F1 : Prop := ∀ v : N4, v ≠ 0 → T.vote 0 v = ⊥
instance : Decidable T.F1 := by unfold F1; infer_instance
def F2 : Prop := ∀ q ≤ T.N, ∀ v x X, T.sees q v x X = true → x ≠ 0 → X = T.vote q x
instance : Decidable T.F2 := by unfold F2; infer_instance
def F3 : Prop := ∀ q ≤ T.N, T.leads q = true → ∀ b p, T.got q 1 = some (b, p) → 1 ≤ q ∧ q < T.N ∧ p = T.head (q - 1) 1
instance : Decidable T.F3 := by unfold F3; infer_instance
def F4 : Prop := ∀ q ≤ T.N, ∀ v b, T.got q v = some b → b.2 < b.1 ∧ T.chains (2 * q) v b.1 = true ∧ q < T.N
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
def F9 : Prop := ∀ q ≤ 2 * T.N + 1, ∀ v, T.chains q v ⊥ = true ∧ (∀ b, T.chains q v b = true → ∀ a ≤ b, T.chains q v a = true) ∧
    (T.root q v = ⊥ ∨ ∃ b, T.chains q v b = true ∧ (T.final b).map Prod.snd = some (T.root q v)) ∧
    (∀ p ∈ T.just q v, ∃ b, T.chains q v b = true ∧ T.justified b = some p)
instance : Decidable T.F9 := by unfold F9; infer_instance
abbrev Fixed : Prop := T.F1 ∧ T.F2 ∧ T.F3 ∧ T.F4 ∧ T.F5 ∧ T.F6 ∧ T.F7 ∧ T.F8 ∧ T.F9

/-- Votes to leave a height were cast before row `q`, for a block below a fast lock or the root. -/
def Sig1 (q : Nat) (u : N4) (h : Nat) (X : B) : Prop := 2 * T.cast u h X + 1 < q ∧
  (X ≤ T.root (2 * T.cast u h X + 1) u ∨ 1 ≤ T.cast u h X ∧ ∃ Y, T.fast (T.cast u h X - 1) u = some Y ∧ T.trim (T.cast u h X - 1) u Y = Y ∧ X ≤ Y)
instance (q u h X) : Decidable (T.Sig1 q u h X) := by unfold Sig1; infer_instance
def Sig2 (q : Nat) (b : B) : Prop := ∀ u : N4, u ≠ 0 → ∀ h, h < T.height b + 1 → ∀ X, T.leaving b u h X = true → T.Sig1 q u h X
instance (q b) : Decidable (T.Sig2 q b) := by unfold Sig2; infer_instance
def Signs : Prop := ∀ q ≤ 2 * T.N + 1, ∀ v b, T.chains q v b = true → T.Sig2 q b
instance : Decidable T.Signs := by unfold Signs; infer_instance

/-- All checks. -/
structure Checks : Prop where
  fixed : T.Fixed
  signs : T.Signs
  high : ∀ b u h X, T.leaving b u h X = true → h ≤ T.height b
  slots : ∀ q ≤ T.N, T.Slot q (min (q + 1) T.N) (T.jx (2 * q + 2)) (T.jx (2 * q + 3))
  /-- A node has the blocks of all votes that it sees, and its root allows them until it counts
  them. -/
  voted : ∀ q ≤ T.N, ∀ v x X, T.sees q v x X = true → T.chains (2 * q + 1) v X = true ∧ T.root (T.jx (2 * q + 3)) v ≤ X
  known : ∀ q ≤ 2 * T.N + 1, ∀ v, T.root q v ≤ T.root (T.jx (q + 1)) v ∧
    ∀ b, T.chains q v b = true → T.chains (T.jx (q + 1)) v b = true
  starts : ∀ s ≤ T.N + 3, T.Starts (min s 3) (T.ix (s - 3)) (T.ix (s - 2)) (T.ix (s - 1)) (T.ix s) (T.jx (2 * s + 2))
  /-- If a node saw a validator vote twice, it saw all votes of it that node 1 lists. -/
  listed : ∀ q ≤ T.N, ∀ v x X, T.sees q 1 x X = true → T.Twice q v x → T.sees q v x X = true
  ranks : ∀ a b, T.rank a = T.rank b → a = b
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a

variable {T}

theorem Checks.slot (c : T.Checks) (s : Nat) : T.Slot (T.ix s) (T.ix (s + 1)) (T.jx (2 * s + 2)) (T.jx (2 * s + 3)) := by
  have h := c.slots (T.ix s) (min_le_right _ _)
  have e : min (T.ix s + 1) T.N = T.ix (s + 1) := by unfold ix; omega
  have e' : T.jx (2 * T.ix s + 2) = T.jx (2 * s + 2) := by unfold ix jx; omega
  have e'' : T.jx (2 * T.ix s + 3) = T.jx (2 * s + 3) := by unfold ix jx; omega
  rwa [e, e', e''] at h

theorem Checks.starts' (c : T.Checks) (s : Nat) : T.Starts (min s 3) (T.ix (s - 3)) (T.ix (s - 2)) (T.ix (s - 1)) (T.ix s) (T.jx (2 * s + 2)) := by
  rcases Nat.lt_or_ge s (T.N + 4) with h | h
  · exact c.starts s (by omega)
  · have := c.starts (T.N + 3) le_rfl
    rw [show T.ix (s - 3) = T.ix (T.N + 3 - 3) by unfold ix; omega, show T.ix (s - 2) = T.ix (T.N + 3 - 2) by unfold ix; omega,
      show T.ix (s - 1) = T.ix (T.N + 3 - 1) by unfold ix; omega, show T.ix s = T.ix (T.N + 3) by unfold ix; omega,
      show T.jx (2 * s + 2) = T.jx (2 * (T.N + 3) + 2) by unfold jx; omega, show min s 3 = min (T.N + 3) 3 by omega]
    exact this

theorem Checks.grow (c : T.Checks) (v) {h h' : Nat} (hh : h ≤ h') : T.root (T.jx h) v ≤ T.root (T.jx h') v ∧
    ∀ b, T.chains (T.jx h) v b = true → T.chains (T.jx h') v b = true := by
  induction h', hh using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ h => h⟩
  | succ h' _ ih =>
    have h1 := c.known (T.jx h') (min_le_right _ _) v
    rw [show T.jx (T.jx h' + 1) = T.jx (h' + 1) by unfold jx; omega] at h1
    exact ⟨ih.1.trans h1.1, fun b hb => h1.2 b (ih.2 b hb)⟩
theorem Checks.has (c : T.Checks) {s v x X t} (h : T.sees (T.ix s) v x X = true) (ht : 4 * s + 2 ≤ t) : X ∈ T.run.has v t := by
  have h1 := (c.voted _ (min_le_right _ _) v x X h).1
  rw [show 2 * T.ix s + 1 = T.jx (2 * s + 1) by unfold ix jx; omega] at h1
  exact (c.grow v (show 2 * s + 1 ≤ t / 2 by omega)).2 X h1
theorem Checks.under (c : T.Checks) {s v x X t} (h : T.sees (T.ix s) v x X = true) (ht : t ≤ 4 * s + 6) : T.run.root v t ≤ X := by
  have h1 := (c.voted _ (min_le_right _ _) v x X h).2
  rw [show T.jx (2 * T.ix s + 3) = T.jx (2 * s + 3) by unfold ix jx; omega] at h1
  exact (c.grow v (show t / 2 ≤ 2 * s + 3 by omega)).1.trans h1
/-- All votes are resolved. -/
theorem look_eq (c : T.Checks) (v s) {d t} (hd : 2 ≤ d) (ht : t ≤ 4 * s + 6) : T.run.look v s d t = full (T.V v s) t :=
  congrArg (fun S => (⟨T.V v s, S, t⟩ : Look N4 B)) (Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, c.has h (by omega), c.under h ht⟩⟩)

theorem maj_iff {s v C} (n : Nat) : Majority count n (T.V v s) (T.V v s) C ↔ T.Maj (T.ix s) v C := by
  unfold Majority Maj hrd count
  rw [← ncard_eq, ← ncard_eq]
  exact Iff.rfl

theorem score_eq' {s v C t} (n : Nat) : score count n (full (T.V v s) t) C = T.sc (T.ix s) v C := by
  unfold sc
  rw [← ncard_eq]
  exact rfl

theorem tol_iff {s v C t} (n : Nat) : Tolerated count com n (full (T.V v s) t) C ↔ T.Tol (T.ix s) v C := by
  unfold Tolerated Tol count
  rw [Set.inter_univ, Set.ncard_univ, ← ncard_eq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Iff.rfl

/-- The limits of a proposer (`s`, 4 delays) and a voter (5 delays). -/
abbrev isVote (s t : Nat) : Bool := decide (t = 4 * s + 5)
noncomputable abbrev LH (T : Tab B) (s t : Nat) (v : N4) : Limits B := forHead (fun v t => (T.K v t).limits T.record) T.run.domain v s t
noncomputable abbrev guide (T : Tab B) (s t : Nat) (v : N4) : Guide B := byScore count T.rank (T.LH s t v).cross (T.LH s t v).stop s (full (T.V v s) t)

theorem dom_iff {s v C} : C ∈ T.run.domain v s ↔ T.Dom (T.ix s) (T.jx ((4 * s + 5) / 2)) v C := by
  have e1 : T.jx ((4 * s + 3) / 2) = 2 * T.ix s + 1 := by unfold ix jx; omega
  have e2 : min (T.ix s + 1) T.N = T.ix (s + 1) := by unfold ix; omega
  unfold Dom
  rw [e2]
  refine and_congr Iff.rfl (or_congr (by rw [← e1]; exact Iff.rfl) ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨b, p, h, rfl⟩, hC⟩; exact ⟨b, p, h, hC⟩
  · rintro ⟨b, p, h, hC⟩; exact ⟨_, ⟨b, p, h, rfl⟩, hC⟩

theorem lstop_iff {s t v C} :
    C ∈ (T.LH s t v).stop ↔ if isVote s t then T.VStop (T.ix s) (T.jx (t / 2)) v C else T.Stop (T.jx (t / 2)) v C := by
  unfold LH forHead isVote
  by_cases ht : t = 4 * s + 5
  · subst ht
    simp only [ite_true, decide_true]
    exact and_congr Iff.rfl (imp_congr (exists_congr fun W => and_congr Iff.rfl dom_iff) dom_iff)
  · simp only [ht, ite_false, decide_false]; exact Iff.rfl
theorem lcross_iff {s t v C} :
    C ∈ (T.LH s t v).cross ↔ if isVote s t then T.VCross (T.ix s) (T.jx (t / 2)) v C else T.Cross (T.jx (t / 2)) v C := by
  have e : C ∈ (T.LH s t v).cross ↔ T.root (T.jx (t / 2)) v ≤ C ∧ ∃ W ∈ (T.LH s t v).stop, C ≤ W := by
    change _ ≤ C ∧ _ ↔ _; rw [show (T.LH s t v).root = _ from forHead_root]; exact Iff.rfl
  rw [e]
  simp only [lstop_iff]
  cases isVote s t <;> exact Iff.rfl

theorem child_iff {s t v H D} : D ∈ (T.guide s t v).children H ↔ T.Child (isVote s t) (T.ix s) (T.jx (t / 2)) v H D := by
  have e : ((T.guide s t v).counts D) ↔ T.hrd (T.ix s) v < 2 * T.sc (T.ix s) v D := by
    change (heard (T.V v s)).ncard < 2 * score count s (full (T.V v s) t) D ↔ _
    rw [score_eq', hrd, ← ncard_eq]; exact Iff.rfl
  exact and_congr Iff.rfl (and_congr lcross_iff (imp_congr lstop_iff e))

theorem step_iff {s t v H D} : (T.guide s t v).Step H D ↔ T.Step (isVote s t) (T.ix s) (T.jx (t / 2)) v H D := by
  have e : ∀ X, (T.guide s t v).score X = T.sc (T.ix s) v X := fun X => score_eq' s
  unfold Guide.Step Step
  simp only [child_iff, e]
  exact Iff.rfl

theorem highestUpTo_is {p : B → Prop} {X Y : B} (h : Y ≤ X ∧ p Y ∧ ∀ C ≤ X, p C → C ≤ Y) : highestUpTo p X = Y := by
  have hY : IsGreatest {C | C ≤ X ∧ p C} Y := ⟨⟨h.1, h.2.1⟩, fun C hC => h.2.2 C hC.1 hC.2⟩
  unfold highestUpTo
  rw [dite_eq_left ⟨Y, hY⟩]
  exact IsGreatest.unique (Exists.choose_spec (⟨Y, hY⟩ : ∃ C, IsGreatest {C | C ≤ X ∧ p C} C)) hY

theorem give_eq (c : T.Checks) {s v t} (hv : v ≠ 0) (L : Lock B) : givingUp count com s (full (T.V v s) t) L = { L with block := T.give (T.ix s) v L.block } := by
  obtain ⟨-, -, h, -⟩ := c.slot s v hv
  exact congrArg (fun X => ({ L with block := X } : Lock B)) (highestUpTo_is ⟨(h L.block).1, (tol_iff s).2 (h L.block).2.1, fun C hC ht => (h L.block).2.2 C hC ((tol_iff s).1 ht)⟩)

theorem move_eq (c : T.Checks) {s v t} (hv : v ≠ 0) (ht : t / 2 = 2 * s + 2) (L : Lock B) : (T.Λ.moves v s (full (T.V v s) t) L).block = T.move (T.ix s) v L.block := by
  change highestUpTo (fun C => C ∈ (T.L v t).cross ∧ C ≤ (givingUp count com s (full (T.V v s) t) L).block ∨ C ≤ (T.L v t).root) L.block = _
  rw [give_eq c hv]
  obtain ⟨-, -, -, h, -⟩ := c.slot s v hv
  rw [← ht] at h
  exact highestUpTo_is (h L.block)

theorem trim_eq (c : T.Checks) {s v} (hv : v ≠ 0) (L : Lock B) : (T.Λ.trims v s L).block = T.trim (T.ix s) v L.block := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := c.slot s v hv
  rw [show 2 * s + 3 = (4 * s + 6) / 2 by omega] at h
  exact highestUpTo_is (h L.block)

theorem view_eq (c : T.Checks) (v s) : T.run.view twoProposals v s = full (T.V v s) (4 * s + 5) := by
  have sub : Prod.snd '' T.run.taken twoProposals v s ⊆ T.V v s := by
    rintro _ ⟨⟨Q, x, X⟩, ⟨hQ, hx, h⟩, rfl⟩
    rcases h with h | h
    · exact h
    · have hQ : T.run.received (s + 1) v = {Q} := hQ
      have hQ : Q ∈ T.run.received (s + 1) v := by rw [hQ]; rfl
      obtain ⟨b, p, -, rfl⟩ := hQ
      exact c.listed _ (min_le_right _ _) v x X hx h
  unfold Run.view
  rw [look_eq c v s (by omega) (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N4 B)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))
theorem used_eq (c : T.Checks) {v : N4} (hv : v ≠ 0) (s) : T.run.used twoProposals v s = full (T.V v s) (4 * s + 5) :=
  (used_view (P := T.P) (show v ∈ T.run.up s 5 from hv)).trans (view_eq c v s)
theorem notes_eq (c : T.Checks) (v s) : T.run.notes v s = ⟨T.V v s, T.V v s, T.run.result v s⟩ := by
  unfold Run.notes; rw [look_eq c v s le_rfl le_rfl]; rfl

/-! ### Locks -/

abbrev cand (T : Tab B) (j : Nat) (v : N4) (X : B) : Prop := T.Cand (decide (1 ≤ j)) (T.ix (j - 1)) (T.ix j) v X
noncomputable abbrev held (T : Tab B) (v : N4) (s : Nat) : Set (Lock B) := T.Λ.held v (T.run.diary twoProposals v) s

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
  have r : ∀ i, (T.run.notes v i).result = T.res (T.ix i) v := fun i => ite_eq_right hv
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨R, hR, hX⟩ := h2 j le_rfl (by omega)
    obtain ⟨R', hR', hX'⟩ := h2 (j - 1) (by omega) (by omega)
    rw [r] at hR hR'
    exact ⟨by simp; omega, ⟨R, hR, hX⟩, R', hR', hX'⟩
  · rintro ⟨h1, h2, h3⟩
    have h1 : 1 ≤ j := by simpa using h1
    refine ⟨by omega, fun i hi hj => ?_⟩
    change ∃ R, (T.run.notes v i).result = _ ∧ _
    rw [r]
    rcases (by omega : i = j ∨ i = j - 1) with rfl | rfl
    · exact h2
    · exact h3

theorem half_iff (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} : X ∈ HalfSupport count com j (T.run.notes v j) ↔ T.Half (T.ix j) v X := by
  have e : count j (com j) ≤ 2 * count j (support (T.V v j) (T.V v j) X) ↔ 4 ≤ 2 * card (T.Sup (T.ix j) v X) := by
    unfold count com
    rw [Set.ncard_univ, ← ncard_eq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Iff.rfl
  rw [notes_eq c]
  exact and_congr (exists_congr fun R => and_congr_left fun _ => by rw [show T.run.result v j = _ from ite_eq_right hv]) e

theorem fast_iff (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} {H : Set (Lock B)} (hH : ∀ X, T.fast (T.ix j) v = some X → ∀ M ∈ H, OneChain X M.block) :
    X ≠ ⊥ ∧ IsGreatest {X ∈ HalfSupport count com j (T.run.notes v j) | ∀ M ∈ H, OneChain X M.block} X ↔ T.fast (T.ix j) v = some X := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := c.slot j v hv
  constructor
  · intro ⟨h0, h3, h4⟩
    obtain ⟨Y, hY, hX⟩ := (h2 X ((half_iff c hv).1 h3.1)).resolve_left h0
    rw [hY, le_antisymm (h4 ⟨(half_iff c hv).2 (h1 Y hY).1, hH Y hY⟩) hX]
  · intro h
    refine ⟨(h1 X h).2, ⟨(half_iff c hv).2 (h1 X h).1, hH X h⟩, fun Y hY => ?_⟩
    rcases h2 Y ((half_iff c hv).1 hY.1) with rfl | ⟨Z, hZ, hYZ⟩
    · exact bot_le
    · rw [h] at hZ; cases hZ
      exact hYZ

/-- The fast block of a slot is on one chain with all locks that were held, after they moved. -/
theorem compat (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.fast (T.ix (j + 1)) v = some X) {M} (hM : T.cand j v M) :
    OneChain X (T.trim (T.ix (j + 1)) v (T.move (T.ix (j + 1)) v (T.trim (T.ix j) v M))) := by
  obtain ⟨-, -, -, h4⟩ := c.starts' (j + 2) v hv
  refine h4 (by omega) X h M ?_
  rw [show decide (3 ≤ min (j + 2) 3) = decide (1 ≤ j) by congr 1; apply propext; omega]
  exact hM

theorem next_left {v : N4} (hv : v ≠ 0) {s} {H : Set (Lock B)} : T.Λ.trims v s '' T.Λ.next v (T.run.diary twoProposals v) s H = T.Λ.left v s (T.run.used twoProposals v s) H := by
  unfold Locks.next
  rw [ite_eq_left (show (T.run.diary twoProposals v).settles s from hv)]
  rfl
theorem has_result {v : N4} (hv : v ≠ 0) {j X} (h : T.Res (T.ix j) v X) : ((T.run.diary twoProposals v).notes j).result ≠ none := by
  obtain ⟨R, hR, _⟩ := h
  rw [show ((T.run.diary twoProposals v).notes j).result = _ from ite_eq_right hv, hR]
  exact Option.some_ne_none R
theorem cand_res (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.cand j v X) : T.Res (T.ix j) v X := by
  obtain ⟨-, ⟨h1, -⟩, -⟩ := c.slot j v hv
  exact h.elim (fun h => h.2.1) fun h => (h1 X h).1.1
/-- A lock is trimmed when it is written. -/
theorem put (c : T.Checks) {v : N4} (hv : v ≠ 0) {j N} {L : Lock B} (hL : L ∈ N) (h : T.cand j v L.block) :
    ∃ κ, (⟨κ, T.trim (T.ix j) v L.block, L.last⟩ : Lock B) ∈ T.Λ.stored v (T.run.diary twoProposals v) j N ∧ (T.root (T.jx (2 * j + 3)) v ≤ L.block → κ = L.kind) := by
  classical
  unfold Locks.stored
  split
  · next h0 => exact absurd h0 (has_result hv (cand_res c hv h))
  · have hb := trim_eq c hv (s := j) L
    refine ⟨(T.Λ.trims v j L).kind, ⟨L, hL, ?_⟩, fun hr => ?_⟩
    · have hl : (T.Λ.trims v j L).last = L.last := rfl
      rw [← hb, ← hl]
    · refine ite_eq_left ?_
      change T.root (T.jx ((4 * j + 6) / 2)) v ≤ L.block
      rwa [show (4 * j + 6) / 2 = 2 * j + 3 by omega]

theorem held_cand (c : T.Checks) {v : N4} (hv : v ≠ 0) : ∀ s, ∀ L ∈ T.held v s, ∃ j, s = j + 1 ∧ L.last = j + 2 ∧ ∃ X, T.cand j v X ∧ L.block = T.trim (T.ix j) v X := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    have old : ∀ M ∈ T.Λ.trims v s '' T.Λ.next v (T.run.diary twoProposals v) s (T.held v s), M.last = s + 1 ∧
        ∃ j Y, s = j + 1 ∧ T.cand j v Y ∧ M.block = T.trim (T.ix s) v (T.move (T.ix s) v (T.trim (T.ix j) v Y)) := by
      rw [next_left hv]
      rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      obtain ⟨j, rfl, h, Y, h', e⟩ := ih M hM
      exact ⟨h, j, Y, rfl, h', by rw [used_eq c hv, trim_eq c hv, move_eq c hv (by omega), e]⟩
    -- those from before expire
    suffices h : ∀ L ∈ T.Λ.next v (T.run.diary twoProposals v) s (T.held v s) ∪ T.Λ.writes s (fun i _ => T.run.notes v i) (T.Λ.trims v s '' T.Λ.next v (T.run.diary twoProposals v) s (T.held v s)),
        s + 2 ≤ L.last → ∃ j, s + 1 = j + 1 ∧ L.last = j + 2 ∧ T.cand j v L.block by
      rintro L ⟨hL, hs⟩
      unfold Locks.stored at hL
      split at hL
      · next h0 =>
        obtain ⟨j, e, h1, h2⟩ := h L hL hs
        obtain rfl : s = j := by omega
        exact absurd h0 (has_result hv (cand_res c hv h2))
      · obtain ⟨M, hM, rfl⟩ := hL
        obtain ⟨j, e, h1, h2⟩ := h M hM hs
        obtain rfl : s = j := by omega
        exact ⟨s, rfl, h1, _, h2, trim_eq c hv M⟩
    rintro L (hL | hL) hs
    · have h1 : L.last = s + 1 := (old _ ⟨L, hL, rfl⟩).1
      omega
    · refine ⟨s, rfl, ?_⟩
      rcases hL with ⟨-, hr, hl⟩ | ⟨-, h0, hl, hf⟩
      · exact ⟨hl, Or.inl ((rests_iff hv).1 hr)⟩
      · refine ⟨hl.trans (adds fun M hM => (old M hM).1), Or.inr ((fast_iff c hv (fun X hX M hM => ?_)).1 ⟨h0, hf⟩)⟩
        obtain ⟨-, j, Y, rfl, h1, h2⟩ := old M hM
        rw [h2]
        exact compat c hv hX h1

theorem left_cand (c : T.Checks) {v : N4} (hv : v ≠ 0) {s : Nat} {M : Lock B} (hM : M ∈ T.Λ.left v s (T.run.used twoProposals v s) (T.held v s)) :
    ∃ j Y, s = j + 1 ∧ T.cand j v Y ∧ M.block = T.trim (T.ix s) v (T.move (T.ix s) v (T.trim (T.ix j) v Y)) ∧ M.last = s + 1 := by
  obtain ⟨_, ⟨M', hM', rfl⟩, rfl⟩ := hM
  obtain ⟨j, rfl, h1, Y, h2, e⟩ := held_cand c hv s M' hM'
  refine ⟨j, Y, rfl, h2, ?_, h1⟩
  rw [used_eq c hv, trim_eq c hv, move_eq c hv (by omega), e]

theorem slow_held (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.Slow (decide (1 ≤ j)) (T.ix (j - 1)) (T.ix j) v X) :
    ∃ κ, (⟨κ, T.trim (T.ix j) v X, j + 2⟩ : Lock B) ∈ T.held v (j + 1) := by
  have hw : (⟨"slow", X, j + 2⟩ : Lock B) ∈ T.Λ.next v (T.run.diary twoProposals v) j (T.held v j) ∪
      T.Λ.writes j (fun i _ => T.run.notes v i) (T.Λ.trims v j '' T.Λ.next v (T.run.diary twoProposals v) j (T.held v j)) :=
    Or.inr (Or.inl ⟨rfl, (rests_iff hv).2 h, rfl⟩)
  obtain ⟨κ, h1, -⟩ := put c hv hw (Or.inl h)
  exact ⟨κ, h1, le_rfl⟩

theorem fast_held (c : T.Checks) {v : N4} (hv : v ≠ 0) {j X} (h : T.fast (T.ix j) v = some X) :
    ∃ κ, (⟨κ, T.trim (T.ix j) v X, j + 2⟩ : Lock B) ∈ T.held v (j + 1) ∧ (T.root (T.jx (2 * j + 3)) v ≤ X → κ = "fast") := by
  have := (fast_iff c hv (H := T.Λ.trims v j '' T.Λ.next v (T.run.diary twoProposals v) j (T.held v j)) fun X hX M hM => ?_).2 h
  · suffices h' : j + 2 = addsUp 2 2 j (T.Λ.trims v j '' T.Λ.next v (T.run.diary twoProposals v) j (T.held v j)) by
      have hw : (⟨"fast", X, j + 2⟩ : Lock B) ∈ T.Λ.next v (T.run.diary twoProposals v) j (T.held v j) ∪
          T.Λ.writes j (fun i _ => T.run.notes v i) (T.Λ.trims v j '' T.Λ.next v (T.run.diary twoProposals v) j (T.held v j)) :=
        Or.inr (Or.inr ⟨rfl, this.1, h', this.2⟩)
      obtain ⟨κ, h1, h2⟩ := put c hv hw (Or.inr h)
      exact ⟨κ, ⟨h1, le_rfl⟩, h2⟩
    refine (adds fun M hM => ?_).symm
    rw [next_left hv] at hM
    obtain ⟨i, Y, rfl, -, -, h3⟩ := left_cand c hv hM
    exact h3
  · rw [next_left hv] at hM
    obtain ⟨i, Y, rfl, h1, h2, -⟩ := left_cand c hv hM
    rw [h2]
    exact compat c hv hX h1

theorem start_ok (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) {t : Nat} (ht : t / 2 = 2 * s + 2) :
    IsGreatest (insert (T.root (T.jx (t / 2)) v) (T.P.binds T.run v s (full (T.V v s) t))) (T.start (T.ix s) v) := by
  obtain ⟨h1, h2, h3, -⟩ := c.starts' s v hv
  rw [← ht] at h1 h3
  have mem : ∀ X, X ∈ T.P.binds T.run v s (full (T.V v s) t) ↔ ∃ L ∈ T.held v s, T.move (T.ix s) v L.block = X := by
    intro X
    constructor
    · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
      exact ⟨L, hL, (move_eq c hv ht _).symm⟩
    · rintro ⟨L, hL, rfl⟩
      exact ⟨_, ⟨L, hL, rfl⟩, move_eq c hv ht _⟩
  constructor
  · refine h3.imp id fun ⟨ha, Y, hY, h⟩ => (mem _).2 ?_
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    rcases h with h | hf
    · obtain ⟨κ, h'⟩ := slow_held c hv (X := Y) (j := j) (by
        rw [show decide (1 ≤ j) = decide (2 ≤ min (j + 1) 3) by congr 1; apply propext; omega]
        exact h)
      exact ⟨_, h', hY⟩
    · obtain ⟨κ, h', -⟩ := fast_held c hv (X := Y) (j := j) hf
      exact ⟨_, h', hY⟩
  · rintro X (rfl | hX)
    · exact h1
    · obtain ⟨L, hL, rfl⟩ := (mem X).1 hX
      obtain ⟨j, rfl, -, X, h, e⟩ := held_cand c hv s L hL
      rw [e]
      refine h2 (by omega) _ ?_
      rw [show decide (2 ≤ min (j + 1) 3) = decide (1 ≤ j) by congr 1; apply propext; omega]
      exact h

theorem head_ok (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) {t : Nat} (ht : t / 2 = 2 * s + 2) : T.run.Head T.P v s (full (T.V v s) t) (T.head (T.ix s) v) := by
  obtain ⟨-, -, -, -, h, h', -⟩ := c.slot s v hv
  rw [← ht] at h h'
  refine ⟨_, by rw [forHead_root]; exact start_ok c hv s ht, ?_, Set.eq_empty_iff_forall_notMem.2 fun D hD => h' _ D (child_iff.1 hD)⟩
  rcases h (isVote s t) with h | h | ⟨h1, h2⟩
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
  before _ _ _ _ := subset_rfl
  keeps _ _ _ _ _ _ _ := subset_rfl
  roots _ _ := rfl
  stores v t t' ht := (c.grow v (by omega)).2
  climbs v t t' ht := (c.grow v (by omega)).1
  joined _ := subset_rfl
  results s v hv C := by
    obtain ⟨h, -⟩ := c.slot s v hv
    rw [show 2 * s + 3 = (4 * s + 6) / 2 by omega] at h
    rw [look_eq c v s le_rfl le_rfl]
    refine ((exists_congr fun D => and_congr Iff.rfl (and_congr Iff.rfl (maj_iff s))).trans (h C)).trans ?_
    exact exists_congr fun R => and_congr_left fun _ => by rw [show T.run.result v s = _ from ite_eq_right hv]
  asleep s v hv := ite_eq_left (not_not.1 hv)
  onParent := by
    rintro s v _ ⟨b, p, h, rfl⟩
    obtain ⟨h1, h2, h3⟩ := c.fixed.2.2.2.1 _ (min_le_right _ _) v _ h
    refine ⟨h1, ?_⟩
    change T.chains (T.jx ((4 * s + 1) / 2)) v b = true
    rwa [show T.jx ((4 * s + 1) / 2) = 2 * T.ix s by unfold ix jx at *; omega]
  votes s v hv := by
    refine ⟨T.head (T.ix s) v, by rw [show T.P.ballot = twoProposals from rfl, view_eq c]; exact head_ok c hv s (by omega), ?_, fun h => h.elim⟩
    obtain ⟨-, -, -, -, -, -, ⟨h, h'⟩, -⟩ := c.slot s v hv
    change (∃ Q ∈ T.run.open T.P v s, Q.parent = _ ∧ _) ∨ _
    rcases hg : T.got (T.ix (s + 1)) v with _ | ⟨b, p⟩
    · refine Or.inr ⟨fun Q hQ => ?_, h hg⟩
      obtain ⟨⟨b, p, h1, -⟩, -⟩ := hQ
      rw [hg] at h1; cases h1
    · replace h := h' b p hg
      have e : T.run.received (s + 1) v = {⟨b, p, full (T.V 1 s) (4 * s + 4)⟩} := by
        ext Q
        constructor
        · rintro ⟨b', p', h', rfl⟩; rw [hg] at h'; cases h'; rfl
        · rintro rfl; exact ⟨b, p, hg, rfl⟩
      rcases h with ⟨h1, h3, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨⟨b, p, full (T.V 1 s) (4 * s + 4)⟩, ⟨by rw [e]; rfl, ?_⟩, h1, h2⟩
        change b ∈ (T.LH s (4 * s + 5) v).cross
        rw [lcross_iff, ite_eq_left (by simp [isVote]), show (4 * s + 5) / 2 = 2 * s + 2 by omega]
        exact h3
      · exact Or.inr ⟨fun Q hQ => by replace hQ := hQ.1; rw [e] at hQ; rw [Set.mem_singleton_iff.1 hQ]; exact h1, h2⟩
  proposes := by
    rintro s p Q ⟨hl, b, q, h, e⟩
    cases e
    obtain ⟨h1, h3, h2⟩ := c.fixed.2.2.1 _ (min_le_right _ _) hl b q h
    refine ⟨by change (1 : N4) ≠ 0; decide, (c.fixed.2.2.2.1 _ (min_le_right _ _) 1 _ h).1, (look_eq c 1 s (by omega) (by omega)).symm, _, head_ok c (by decide) s (by omega), ?_⟩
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

theorem tied (c : T.Checks) : Tied T.record T.justified T.K (T.P.locked T.run) T.run {v | v ≠ 0} where
  grows := c.fixed.2.2.2.2.2.2.1
  justifies b h J hJ := by
    obtain ⟨h1, h2, h3⟩ := c.fixed.2.2.2.2.2.2.2.1 b (h, J) hJ
    exact ⟨h1, h2, two (fun v => T.leaving b v h J = true) J h3⟩
  same _ _ := rfl
  knows := {
    finite := fun _ _ => Set.toFinite _
    below := fun v s b hb a ha => (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.1 b hb a ha }
  genesis v s := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).1
  root v s := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.2.1.imp id fun ⟨b, hb, h⟩ => by
    obtain ⟨⟨e, X⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b, hb, e, h1.trans (congrArg (fun Y => some (e, Y)) h2)⟩
  pair v s p hp := (c.fixed.2.2.2.2.2.2.2.2 _ (min_le_right _ _) v).2.2.2 p hp
  signed v s b hb h X u hu hX := by
    classical
    obtain ⟨h1, h2⟩ := c.signs _ (min_le_right _ _) v b hb u hu h (Nat.lt_succ_of_le (c.high b u h X hX)) X hX
    have lt : 4 * T.cast u h X + 2 < s := by omega
    refine ⟨_, lt, u, ?_⟩
    rcases h2 with h2 | ⟨h2, Y, h3, h6, h4⟩
    · refine Or.inr ?_
      change X ≤ T.root (T.jx ((4 * T.cast u h X + 2) / 2)) u
      rw [show T.jx ((4 * T.cast u h X + 2) / 2) = 2 * T.cast u h X + 1 by unfold jx; omega]
      exact h2
    · obtain ⟨j, hj⟩ : ∃ j, T.cast u h X = j + 1 := ⟨T.cast u h X - 1, by omega⟩
      rw [hj] at h3 h1 h6 ⊢
      rw [Nat.add_sub_cancel, show j = T.ix j by unfold ix; omega] at h3 h6
      obtain ⟨κ, h5, -⟩ := fast_held c hu h3
      rw [h6] at h5
      refine Or.inl ⟨by omega, Y, ⟨⟨κ, Y, j + 2⟩, ?_, rfl⟩, h4⟩
      rw [show (4 * (j + 1) + 2 - 2) / 4 = j + 1 by omega]
      exact h5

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

/-- In a row, all nodes have the same blocks. -/
def Shared (h : Nat) : Prop := ∀ v : N4, v ≠ 0 → ∀ w : N4, w ≠ 0 → ∀ b, T.chains h v b = true → T.chains h w b = true
instance (h) : Decidable (T.Shared h) := by unfold Shared; infer_instance
/-- All votes up to slot `q` are for blocks that the nodes have in row `2 * q + 1`. -/
def Earlier (q : Nat) : Prop := ∀ i ≤ q, ∀ v : N4, v ≠ 0 → ∀ x : N4, x ≠ 0 → T.chains (2 * q + 1) v (T.vote i x) = true
instance (q) : Decidable (T.Earlier q) := by unfold Earlier; infer_instance
/-- What makes a slot good. -/
def GoodAt (q n : Nat) : Prop := (∀ v : N4, v ≠ 0 → ∀ x : N4, x ≠ 0 → T.sees q v x (T.vote q x) = true) ∧
  (∀ v : N4, v ≠ 0 → ∀ w : N4, w ≠ 0 → ∀ x X, T.sees q v x X = true → T.sees q w x X = true) ∧
  (T.leads n = true → ∀ v : N4, v ≠ 0 → T.got n v = T.got n 1) ∧
  (∀ h ≤ 2 * T.N + 1, 2 * q + 1 ≤ h → T.Shared h) ∧
  T.Earlier q
instance (q n) : Decidable (T.GoodAt q n) := by unfold GoodAt; infer_instance

theorem good (c : T.Checks) {s : Nat} (h : T.GoodAt (T.ix s) (T.ix (s + 1))) : T.run.Good T.P.toCount s where
  arrive x hx v hv := h.1 v hv x hx
  blocks x hx v hv _ := c.has (h.1 v hv x hx) le_rfl
  relay d hd _ v hv w hw _ := ⟨fun x X hx => Or.inl (h.2.1 v hv w hw x X hx), fun b hb _ =>
    (c.grow w (show (4 * s + d) / 2 ≤ (4 * s + (d + 1)) / 2 by omega)).2 b (h.2.2.2.1 _ (min_le_right _ _) (by change 2 * min s T.N + 1 ≤ min ((4 * s + d) / 2) (2 * T.N + 1); omega) v hv w hw b hb)⟩
  earlier i hi x hx v hv _ := by
    change T.chains (T.jx ((4 * s + 3) / 2)) v (T.vote (T.ix i) x) = true
    rw [show T.jx ((4 * s + 3) / 2) = 2 * T.ix s + 1 by unfold ix jx; omega]
    exact h.2.2.2.2 _ (by unfold ix; omega) v hv x hx
  proposal := by
    rintro _ ⟨hl, b, p, hg, rfl⟩ v hv - -
    exact ⟨b, p, (h.2.2.1 hl v hv).trans hg, rfl⟩
  majority := by
    change ({0} : Set N4).ncard < {v : N4 | v ≠ 0}.ncard
    rw [Set.ncard_singleton, ncard_eq]; decide

theorem locks_le (c : T.Checks) {v : N4} (hv : v ≠ 0) (s : Nat) : ∀ X ∈ T.run.locks T.P v (s + 1), X ≤ T.start (T.ix s) v := by
  intro X hX
  change X ∈ T.P.binds T.run v s (T.run.used twoProposals v s) at hX
  rw [used_eq c hv] at hX
  exact (start_ok c hv s (by omega)).2 (Or.inr hX)

/-- What a node confirms: what its output extends, if this is on one chain with its highest lock. -/
theorem confirms (c : T.Checks) {v : N4} (hv : v ≠ 0) {s : Nat} {C : B} (h : ∃ R, T.run.Outputs T.P v s R ∧ C ≤ R) (h' : OneChain C (T.start (T.ix s) v)) :
    T.run.Confirms T.P v s C := by
  refine ⟨h, fun X hX => ?_⟩
  obtain ⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩ := hX
  have hl : ((T.Λ.trims v s (T.Λ.moves v s (T.run.used twoProposals v s) L)).block) ≤ T.start (T.ix s) v :=
    (highestUpTo_le _ _).trans (locks_le c hv s _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩)
  exact h'.elim (fun h' => c.tree _ _ _ h' hl) fun h' => Or.inr (hl.trans h')
theorem outputs {v : N4} (hv : v ≠ 0) {s : Nat} {C : B} (h : T.Res (T.ix s) v C) : ∃ R, T.run.Outputs T.P v s R ∧ C ≤ R :=
  h.imp fun _ h => ⟨Or.inl ((ite_eq_right hv).trans h.1), h.2⟩


end Tab

/-! ## The first run

An outage of slot 5 after five good slots. All vote for `a`, then for `b`, which finalizes `a`. In
the outage validators 1 and 2 vote for `d`, and 3 for `e`; validator 0 votes for both, twice. -/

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
  | 0 => if X = g then g else a
  | 1 => if X = g then g else a
  | 2 => if X = d ∨ X = e then b else X
  | 3 => if X = d ∨ X = e then b else X
  | _ => X

def tab : Tab Blk where
  N := 8
  vote := vote
  sees s v x X := match s with
    | 5 => if v = 1 then (x = 1 ∨ x = 2) ∧ X = d else if v = 3 then x = 3 ∧ X = e ∨ x = 0 ∧ (X = d ∨ X = e) else x ≠ 0 ∧ X = vote 5 x
    | 6 => x ≠ 0 ∧ X = vote 6 x ∨ x = 0 ∧ (X = d ∨ X = e)
    | s => x ≠ 0 ∧ X = vote s x
  res s v := match s with
    | 0 => some g | 1 => some a | 2 => some a | 3 => some b | 4 => some b
    | 5 => if v = 3 then none else some d
    | 6 => some b
    | _ => some d
  fast s v := match s with
    | 0 => none | 1 => some a | 2 => some a | 3 => some b | 4 => some b
    | 5 => if v = 3 then none else some d
    | 6 => some b
    | _ => some d
  root h v := if 7 ≤ h ∧ v ≠ 2 then a else g
  chains h _ X := match X with
    | g => true | a => 2 ≤ h | b => 6 ≤ h | _ => 10 ≤ h
  just h _ := if 7 ≤ h then some (2, a) else none
  got s v := match s with
    | 1 => some (a, g)
    | 3 => some (b, a)
    | 5 => if v = 3 then some (e, b) else some (d, b)
    | _ => none
  leads s := s = 1 ∨ s = 3
  give := give
  move s v X := cap s (give s v X)
  trim s _ X := cap s X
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
  cast _ h _ := if h = 1 then 0 else 2
  rank X := match X with | g => 0 | a => 1 | b => 2 | d => 3 | e => 4

theorem checks : tab.Checks where
  fixed := by decide +kernel
  signs := by decide +kernel
  high := by
    intro x u h X hh
    simp only [tab, decide_eq_true_eq] at hh ⊢
    revert hh; cases x <;> rintro ⟨-, ⟨h1, rfl, -⟩ | ⟨h1, rfl, -⟩⟩ <;> revert h1 <;> decide
  slots := by decide +kernel
  voted := by decide +kernel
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

def cap (s : Nat) (v : N4) (X : Blk) : Blk :=
  if s < 3 then if v = 3 then (if X = b then b else g) else if X = c then a else if X = b then g else X
  else if X = b then g else X

def tab : Tab Blk where
  N := 5
  vote := vote
  sees s v x X := if split s then (if v = 3 then (x = 0 ∨ x = 3) ∧ X = b else x ≠ 3 ∧ X = a) else x ≠ 0 ∧ X = vote s x
  res s v := some (vote s v)
  fast s v := if s = 0 then none else some (vote s v)
  root h v := if 10 ≤ h ∨ 8 ≤ h ∧ v ≠ 3 then a else g
  chains h v X := X = g ∨ 2 ≤ h ∧ X = side v ∨ 8 ≤ h
  just h _ := if h < 3 then none else if h < 8 then some (1, g) else some (2, a)
  got s v := match s with
    | 1 => some (side v, g)
    | 4 => some (c, a)
    | _ => none
  leads s := s = 4
  give := give
  move s v X := cap s v (give s v X)
  trim s v X := cap s v X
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
  voted := by decide +kernel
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
  have good : ∀ s, s ≠ 5 → T.run.Good T.P.toCount s := by
    intro s hs
    refine Tab.good c ?_
    have h : ∀ q ≤ T.N, q ≠ 5 → T.GoodAt q (min (q + 1) T.N) := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change min s 8 ≠ 5; omega)
    rwa [show min (T.ix s + 1) T.N = T.ix (s + 1) by change min (min s 8 + 1) 8 = min (s + 1) 8; omega] at this
  refine ⟨N4, First.Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, T.rank, T.run, T.record, T.justified, T.K, {v | v ≠ 0},
    runs c, fun _ => Set.toFinite _, few, First.offend, ?_, ⟨1, 16, .b, (by decide +kernel : T.chains 8 1 .b = true), 2, .a, by decide, by decide +kernel⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨4, 6, 0, ⟨fun i hi => good i (by omega), (good 4 (by omega)).toOnTime, by omega, le_rfl, fun _ _ _ v hv _ _ _ _ => hv⟩, fun i hi => good i (by omega), by omega,
      1, ⟨.a, .g, full (T.V 1 0) 4⟩, ⟨?_, ?_⟩, 1, (by decide : (1 : N4) ≠ 0), by decide, ?_⟩
    · ext x
      constructor
      · rintro ⟨-, b, p, h, rfl⟩
        have h : some (First.Blk.a, First.Blk.g) = some (b, p) := h
        cases h; rfl
      · rintro rfl; exact ⟨by decide +kernel, .a, .g, rfl, rfl⟩
    · rintro v - Q ⟨b, p, h, rfl⟩
      have h : some (First.Blk.a, First.Blk.g) = some (b, p) := h
      cases h; rfl
    · exact Tab.confirms c (by decide) (outputs (by decide) (by decide +kernel)) (by unfold OneChain; decide +kernel)
  · refine ⟨3, 1, (by decide : (1 : N4) ≠ 0), 2, (by decide : (2 : N4) ≠ 0), fun h => ?_⟩
    have h : T.root 8 1 = T.root 8 2 := congrArg Limits.root h
    exact absurd h (by decide +kernel)
  · refine ⟨5, 3, (by decide : (3 : N4) ≠ 0), by decide +kernel, by decide +kernel, ?_⟩
    exact Tab.confirms c (by decide) ⟨_, Or.inr ⟨by decide +kernel, (by decide : (3 : N4) ≠ 0), rfl⟩, le_rfl⟩ (Or.inl (by decide +kernel : T.root 13 3 ≤ T.start 5 3))
  · obtain ⟨κ, h1, h2⟩ := fast_held c (v := 1) (j := 5) (X := .d) (by decide) (by decide +kernel)
    rw [show T.trim (T.ix 5) 1 .d = .d by decide +kernel] at h1
    obtain rfl := h2 (by decide +kernel)
    refine ⟨6, 1, (by decide : (1 : N4) ≠ 0), _, h1, rfl, ?_⟩
    change (givingUp count com 6 (T.run.used twoProposals 1 6) ⟨"fast", First.Blk.d, 7⟩).block ≠ .d
    rw [used_eq c (by decide), give_eq c (by decide)]
    decide +kernel
  · refine ⟨5, 3, (by decide : (3 : N4) ≠ 0), .e, ?_, by decide +kernel, ⟨0, ?_⟩, ?_, fun h => ?_, fun h => ?_, by decide +kernel⟩
    · rw [show T.P.ballot = twoProposals from rfl, view_eq c]
      exact head_ok c (by decide) 5 (by omega)
    · rw [show T.P.ballot = twoProposals from rfl, view_eq c]
      have h : ∀ x, T.Twice 5 3 x ↔ x = 0 := by decide +kernel
      exact Set.ext h
    · rw [show T.P.ballot = twoProposals from rfl, view_eq c]
      change count 5 (heard (T.V 3 5)) < 2 * score count 5 (full (T.V 3 5) _) _
      rw [score_eq']
      change ({x | ∃ X, T.sees 5 3 x X = true} : Set N4).ncard < _
      rw [ncard_eq]
      decide +kernel
    · rw [show T.P.ballot = twoProposals from rfl, view_eq c] at h
      exact absurd ((maj_iff 5).1 h) (by decide +kernel)
    · exact absurd (locks_le c (by decide) 5 _ h) (by decide +kernel)

theorem limitsAct : LimitsAct := by
  let T := Second.tab
  have c : T.Checks := Second.checks
  obtain ⟨κ, h1, -⟩ := fast_held c (v := 3) (j := 2) (X := .b) (by decide) (by decide +kernel)
  rw [show T.trim (T.ix 2) 3 .b = .b by decide +kernel] at h1
  refine ⟨N4, Second.Blk, inferInstance, inferInstance, inferInstance, 2, 2, com, T.rank, T.run, T.record, T.justified, T.K, {v | v ≠ 0},
    runs c, few, Second.offend, 3, 3, (by decide : (3 : N4) ≠ 0), ⟨.c, (by decide +kernel : T.chains 8 3 .c = true), 2, .a, by decide, by decide +kernel⟩,
    ⟨1, (by decide : (1 : N4) ≠ 0), fun h => ?_⟩, ⟨_, h1, ?_, ?_⟩,
    ⟨.a, ?_, by decide +kernel, fun h => ?_, fun h => ?_, by decide +kernel⟩, .c, by decide, fun s hs => ⟨Tab.good c ?_, fun w hw => ?_⟩⟩
  · have h : T.root 8 3 = T.root 8 1 := congrArg Limits.root h
    exact absurd h (by decide +kernel)
  · change givingUp count com 3 (T.run.used twoProposals 3 3) (⟨κ, Second.Blk.b, 4⟩ : Lock Second.Blk) = _
    rw [used_eq c (by decide), give_eq c (by decide)]
    exact congrArg (fun X => (⟨κ, X, 4⟩ : Lock Second.Blk)) (by decide +kernel : T.give (T.ix 3) 3 .b = .b)
  · change (T.Λ.moves 3 3 (T.run.used twoProposals 3 3) ⟨κ, Second.Blk.b, 4⟩).block ≠ .b
    rw [used_eq c (by decide), move_eq c (by decide) (by omega)]
    exact (by decide +kernel : T.move (T.ix 3) 3 .b ≠ .b)
  · rw [show T.P.ballot = twoProposals from rfl, view_eq c]
    exact head_ok c (by decide) 3 (by omega)
  · rw [show T.P.ballot = twoProposals from rfl, view_eq c] at h
    exact absurd ((maj_iff 3).1 h) (by decide +kernel)
  · exact absurd (locks_le c (by decide) 3 _ h) (by decide +kernel)
  · have h : ∀ q ≤ T.N, 4 ≤ q → T.GoodAt q (min (q + 1) T.N) := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change 4 ≤ min s 5; omega)
    rwa [show min (T.ix s + 1) T.N = T.ix (s + 1) by change min (min s 5 + 1) 5 = min (s + 1) 5; omega] at this
  · have h : ∀ q ≤ T.N, 4 ≤ q → ∀ v : N4, T.Res q v Second.Blk.c ∧ T.start q v ≤ .c := by decide +kernel
    have := h (T.ix s) (min_le_right _ _) (by change 4 ≤ min s 5; omega) w
    exact Tab.confirms c hw (outputs hw this.1) (Or.inr this.2)

end Consensus.Layers.Today
end
